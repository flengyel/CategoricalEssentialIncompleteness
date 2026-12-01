"""Independent finite comparison for CEI Proposition 6.7. Run with python3 examples.py."""
from collections import Counter
from functools import cache
from itertools import product

V = (0, 1, 2)
# Kind -> output sort, ordered input sorts, supported labels (None = unlabelled).
SIG = {
    "v": ("T", "", V), "c": ("T", "", (0,)), "f": ("T", "T", (0,)),
    "g": ("T", "TT", (0,)), "p": ("F", "", (0,)), "P": ("F", "T", (0, 1)),
    "R": ("F", "TT", (0,)), "=": ("F", "TT", (None,)), "~": ("F", "F", (None,)),
    ">": ("F", "FF", (None,)), "A": ("F", "F", V),
}


def node(kind, label=None, *children):
    return ((kind, label), children)


def trees(limit):
    levels = {s: [[] for _ in range(limit + 1)] for s in "TF"}
    for n in range(1, limit + 1):
        for k, (s, args, labels) in SIG.items():
            for sizes in product(range(1, n), repeat=len(args)):
                if sum(sizes) != n - 1:
                    continue
                pools = [levels[a][m] for a, m in zip(args, sizes)]
                for children in product(*pools):
                    levels[s][n].extend(node(k, l, *children) for l in labels)
    return levels


# The manuscript's bottom-up fold. An inner failure is available at the
# parent even when an equal binder causes the parent to discard it.
@cache
def fv(tree):
    (kind, label), children = tree
    if kind == "v":
        return (label,)
    entries = tuple(v for c in children for v in fv(c))
    return tuple(v for v in entries if v != label) if kind == "A" else entries


@cache
def fold(tree, x, t):
    (kind, label), children = tree
    if kind == "v":
        return t if label == x else tree
    results = tuple(fold(c, x, t) for c in children)
    if kind == "A":
        if label == x:
            return tree
        if x in fv(children[0]) and label in fv(t):
            return None
    if None in results:
        return None
    return ((kind, label), results)


# Reference procedure. Traverse from the root, recording every leaf's
# lexical environment. Splice whole words at the eligible positions.
def scoped_records(tree, binders=()):
    (kind, label), children = tree
    inside = binders + (label,) if kind == "A" else binders
    for c in children:
        yield from scoped_records(c, inside)
    yield (kind, label), binders


@cache
def marked_word(tree):
    return tuple(scoped_records(tree))


@cache
def word(tree):
    return tuple(rec for rec, _ in marked_word(tree))


@cache
def holes(tree, x):
    return tuple((pos, binders) for pos, (rec, binders) in enumerate(marked_word(tree))
                 if rec == ("v", x) and x not in binders)


def reference(tree, x, t):
    sites = holes(tree, x)
    variables = {label for kind, label in word(t) if kind == "v"}
    if any(variables.intersection(binders) for _, binders in sites):
        return None
    # Work backwards so substitutions preserve the indices of earlier leaves.
    result = list(word(tree))
    for pos, _ in reversed(sites):
        result[pos:pos + 1] = word(t)
    return tuple(result)


@cache
def read(records, sort, require_carrier):
    stack = []
    for k, label in records:
        if k not in SIG:
            return None
        out, args, labels = SIG[k]
        if ((labels == (None,)) != (label is None)
                or (label is not None and (type(label) is not int or label < 0))
                or (require_carrier and label not in labels)):
            return None
        cut = len(stack) - len(args)
        if cut < 0 or tuple(a for a, _ in stack[cut:]) != tuple(args):
            return None
        children = tuple(c for _, c in stack[cut:])
        stack[cut:] = [(out, node(k, label, *children))]
    if len(stack) == 1 and stack[0][0] == sort:
        return stack[0][1]
    return None


def compare():
    levels = trees(5)
    terms = sum(levels["T"][1:4], [])
    formulas = sum(levels["F"], [])
    # Include siblings with incompatible capture environments and repeated
    # occurrences in binary terms (beyond the exhaustive node bound).
    var = [node("v", v) for v in V]
    px = node("P", 0, var[0])
    bound_x = node("A", 0, node("A", 1, px))
    danger = node("A", 1, px)
    duplicate = node("R", 0, node("g", 0, var[0], var[0]), var[0])
    extras = [node(">", None, px, danger), node(">", None, bound_x, px),
              node(">", None, danger, bound_x), node("A", 2, duplicate)]
    assert not set(formulas).intersection(extras) and len(set(extras)) == len(extras)
    formulas += extras
    print("terms by size 1..3", list(map(len, levels["T"][1:4])))
    print("formulas by size 1..5", list(map(len, levels["F"][1:])), "+", len(extras))
    counts = Counter()
    for kind, corpus in [("term", terms), ("formula", formulas)]:
        sort = "T" if kind == "term" else "F"
        for e in corpus:
            assert read(word(e), sort, True) == e
            oracle_fv = tuple(v for (k, v), env in marked_word(e) if k == "v" and v not in env)
            assert fv(e) == oracle_fv
            for x, t in product(V, terms):
                actual = fold(e, x, t)
                expected = reference(e, x, t)
                assert (None if actual is None else word(actual)) == expected, (e, x, t, actual, expected)
                if actual is not None:
                    assert read(word(actual), sort, True) == actual
                if t == var[x] or not holes(e, x):
                    assert actual == e
                counts[kind, "failure" if actual is None else "success"] += 1
                if kind == "formula":
                    if not holes(e, x):
                        counts[kind, "absent x"] += 1
                    if t == var[x]:
                        counts[kind, "identity"] += 1
                    if e[0][0] == "A":
                        y, body = e[0][1], e[1][0]
                        if y == x and fold(body, x, t) is None:
                            counts[kind, "equal binder overrides failed body"] += 1
                        if y != x and x not in fv(body) and y in fv(t):
                            counts[kind, "distinct binder in t but x absent in body"] += 1
                        if y != x and y not in fv(t) and fold(body, x, t) is None:
                            counts[kind, "safe outer binder propagates failed body"] += 1
        fold.cache_clear()
    for key, n in sorted(counts.items()):
        print(*key, n)


def source_trials():
    vx, vy = (("v", 0),), (("v", 1),)
    p = vx + (("P", 0),)
    blocked = p + (("A", 1),)
    raw_p = vx + (("P", 2),)
    trials = [
        ("supported success", p, 0, vy, True, 1),
        ("supported capture", blocked, 0, vy, True, 0),
        ("unsupported relation", raw_p, 0, vy, False, 1),
        ("unsupported relation with capture", raw_p + (("A", 1),), 0, vy, False, 0),
        ("unsupported binder", p + (("A", 8),), 0, vy, False, 1),
        ("unsupported input variable", p, 8, vy, False, 1),
        ("unsupported term function", p, 0, vy + (("f", 8),), False, 1),
        ("unsupported variable leaf", p, 0, (("v", 8),), False, 1),
        ("wrong formula sort", vx, 0, vy, False, 0),
        ("formula stack underflow", (("=", None),), 0, vy, False, 0),
        ("formula extra stack entry", p + p, 0, vy, False, 0),
        ("term wrong operand sort", p, 0, p + (("f", 0),), False, 0),
    ]
    for name, a, x, b, expected_d, expected_tag in trials:
        f, t = read(a, "F", False), read(b, "T", False)
        d = x in V and read(a, "F", True) is not None and read(b, "T", True) is not None
        tag = int(f is not None and t is not None and fold(f, x, t) is not None)
        assert (d, tag) == (expected_d, expected_tag), name
        print(name, int(d), tag, int(d and tag == 1), int(d and tag == 0))


if __name__ == "__main__":
    compare()
    source_trials()
