"""Check the restriction calculations in §2 on partial maps of a two-element set."""
from itertools import product

X = range(2)
maps = list(product((None, *X), repeat=2))
zero = (None, None)
identity = tuple(X)


def compose(g, f):
    return tuple(None if x is None else g[x] for x in f)


def restrict(f):
    return tuple(x if f[x] is not None else None for x in X)


def is_section(p, s):
    return compose(p, s) == restrict(s) and compose(compose(p, s), p) == p


domains = [f for f in maps if restrict(f) == f]
idempotents = [f for f in maps if compose(f, f) == f]


def inverse_image(f, a):
    return restrict(compose(a, f))


for f, g, a, b in product(maps, maps, domains, domains):
    assert inverse_image(f, compose(a, b)) == compose(inverse_image(f, a), inverse_image(f, b))
    assert inverse_image(compose(g, f), a) == inverse_image(f, inverse_image(g, a))
    assert inverse_image(f, identity) == restrict(f) and inverse_image(f, zero) == zero

for a, b in product(domains, repeat=2):
    # The image of the copairing is the union of the two images.
    image = (set(a) | set(b)) - {None}
    join = tuple(x if x in image else None for x in X)
    for g, h in product(maps, repeat=2):
        if compose(g, a) == compose(h, a) and compose(g, b) == compose(h, b):
            assert compose(g, join) == compose(h, join)

for p in maps:
    sections = [s for s in maps if is_section(p, s)]
    assert sections
    defined = [v for v in p if v is not None]
    partial_mono = all(compose(p, a) != compose(p, b) or
                       compose(restrict(p), a) == compose(restrict(p), b)
                       for a, b in product(maps, repeat=2))
    assert partial_mono == (len(defined) == len(set(defined)))
    if partial_mono:
        assert len(sections) == 1
    for s in sections:
        assert {i for i in X if s[i] is not None} == set(defined)

# All restriction laws in the full Karoubi envelope of this one-object category.
def hom(e, d):
    return [f for f in maps if compose(d, compose(f, e)) == f]


def kar_restriction(e, f):
    return compose(restrict(f), e)


hom_count = 0
for e, d in product(idempotents, repeat=2):
    for f in hom(e, d):
        hom_count += 1
        rf = kar_restriction(e, f)
        assert rf in hom(e, e) and compose(f, rf) == f
        for t in idempotents:
            for g in hom(e, t):
                rg = kar_restriction(e, g)
                assert compose(rf, rg) == compose(rg, rf)
                assert kar_restriction(e, compose(g, rf)) == compose(rg, rf)
            for h in hom(d, t):
                assert compose(kar_restriction(d, h), f) == compose(f, kar_restriction(e, compose(h, f)))

print(f"{len(maps)} partial endomaps, {len(domains)} restriction idempotents, "
      f"{len(idempotents)} idempotents, {hom_count} typed Karoubi morphisms: all checks passed.")
