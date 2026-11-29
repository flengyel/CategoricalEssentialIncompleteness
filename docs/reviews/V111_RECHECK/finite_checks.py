"""Finite checks for Proposition 8.7 and the cylinder calculation in Lemma 9.1."""
from fractions import Fraction
from itertools import product


def coded_composition():
    # Nonidentity codings and reversed enumerations of both span domains.
    source, middle, target = (19, 13, 17), (43, 41), (97, 89, 83)
    cases = 0
    for f in product((None, 0, 1), repeat=len(source)):
        for h in product((None, 0, 1, 2), repeat=len(middle)):
            expected = {source[x]: target[h[y]] for x, y in enumerate(f)
                        if y is not None and h[y] is not None}
            left = [(source[x], middle[y]) for x, y in reversed(list(enumerate(f)))
                    if y is not None]
            right = [(middle[y], target[z]) for y, z in reversed(list(enumerate(h)))
                     if z is not None]
            graph = {(x, z) for x, y in left for w, z in right if y == w}
            assert graph == set(expected.items())
            cases += 1
    return cases


def cylinder_cells(bits):
    positions = range(max(bits) + 1)
    for word in product(*( (bits[j],) if j in bits else (0, 1) for j in positions)):
        width = Fraction(1, 2 ** len(word))
        left = sum(value * Fraction(1, 2 ** (j + 1)) for j, value in enumerate(word))
        yield left, left + width


def dyadic_names(numerator, precision, length):
    # Binary expansions with trailing zeros and trailing ones, including 0 and 1.
    for value, tail in ((numerator, 0), (numerator - 1, 1)):
        if 0 <= value < 2 ** precision:
            prefix = tuple(int(x) for x in format(value, f'0{precision}b'))
            yield (prefix + (tail,) * length)[:length]


def cylinder_comparison():
    # Cantor pairing after interchanging digit positions 0 and 2 in each coordinate.
    pairs = sorted(((n + j) * (n + j + 1) // 2 + j, n, {0: 2, 2: 0}.get(j, j))
                   for n in range(9) for j in range(9))
    cases = gapped = 0
    for length in range(1, 9):
        for prefix in product((0, 1), repeat=length):
            coordinates = {}
            for (_, n, j), bit in zip(pairs, prefix):
                coordinates.setdefault(n, {})[j] = bit
            for fixed in coordinates.values():
                depth = max(fixed) + 1
                if len(fixed) < depth:
                    gapped += 1
                intervals = list(cylinder_cells(fixed))
                for numerator in range(17):
                    point = Fraction(numerator, 16)
                    by_intervals = any(left <= point <= right for left, right in intervals)
                    by_names = any(all(word[j] == bit for j, bit in fixed.items())
                                   for word in dyadic_names(numerator, 4, depth))
                    assert by_intervals == by_names
                    cases += 1
    assert gapped
    return cases, gapped


if __name__ == "__main__":
    print("Coded partial-function compositions:", coded_composition())
    print("Dyadic point tests and coordinate constraints with gaps:", cylinder_comparison())
