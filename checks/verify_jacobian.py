"""Check the determinant identity in Appendix B as a polynomial in u and the vertices.

Both sides are expanded over the integers, without numerical sampling.
Each target-minor coefficient is represented by a sparse power-basis
polynomial. Only the Python standard library is required.
"""
from itertools import combinations, permutations, product
from collections import Counter
from math import comb, prod

CUBE = list(product(range(2), repeat=3))
AXES = range(3)
ORDER = list(permutations(AXES))


def sign(order):
    return (-1)**sum(order[i] > order[j] for i,j in combinations(AXES,2))


def det(rows):
    return sum(sign(s)*prod(rows[i][s[i]] for i in AXES) for s in ORDER)


def powers(a,b):
    # Monomial coefficients of x^a (1-x)^b, including the shift.
    return [(a+j, (-1)**j * comb(b,j)) for j in range(b+1)]


def add_terms(poly, scale, factors):
    for term in product(*factors):
        poly[tuple(e for e,_ in term)] += scale*prod(c for _,c in term)


def left(triple):
    # Coefficient of det(v_i,v_j,v_k) in the direct trilinear derivative.
    r = Counter()
    for s in ORDER:
        factor = sign(s)
        factors = []
        for a in AXES:
            row = s.index(a)
            factor *= 2*CUBE[triple[row]][a] - 1
            others = sum(CUBE[triple[i]][a] for i in AXES if i != row)
            factors.append(powers(others, 2-others))
        add_terms(r, factor, factors)
    return r


def right():
    result = {t:Counter() for t in combinations(range(8),3)}
    groups = Counter()
    for four in combinations(range(8),4):
        vertices = [CUBE[i] for i in four]
        d = det([[v[k]-vertices[0][k] for k in AXES] for v in vertices[1:]])
        if d == 0:
            continue
        key = tuple(sum(v[k] for v in vertices)-1 for k in AXES)
        groups[key] += 1
        factors = [powers(k,2-k) for k in key]
        for j in range(4):
            triple = four[:j]+four[j+1:]
            add_terms(result[triple], (-1)**j*d, factors)
    if len(groups) != 27 or sum(groups.values()) != 58:
        raise ValueError('Unexpected four-set grouping')
    return result


def main():
    n = 0
    for triple, rhs in right().items():
        lhs = left(triple)
        for exp in product(range(3),repeat=3):
            if lhs[exp] != rhs[exp]:
                raise ArithmeticError((triple,exp,lhs[exp],rhs[exp]))
            n += 1
    print('Appendix B: 58 nonzero reference minors, 27 groups,', n,
          'exact power-basis coefficients agree.')


if __name__ == '__main__':
    main()
