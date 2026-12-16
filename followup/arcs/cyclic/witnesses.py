"""Count all triples in a short list of permutation graphs."""
from itertools import combinations

cases = [
    (16, [2,16,11,13,10,17,7,0,1,3,6,4,9,8,15,5,14,12]),
    (12, [7,5,18,9,14,13,11,10,3,2,0,19,4,15,8,6,17,12,1,16]),
    (16, [0,1,3,2,19,17,6,12,16,11,18,9,7,14,13,20,8,5,10,4,15]),
    (33, [18,16,15,2,0,5,1,13,7,6,21,19,9,11,17,3,12,10,4,8,20,14]),
    (28, [9,14,10,22,19,8,2,21,13,18,20,0,6,5,23,15,16,11,17,4,12,7,3,1]),
    (37, [0,4,2,9,13,1,18,24,16,10,14,7,3,8,19,23,5,20,12,6,22,21,11,15,17])
]


def check(expected, f):
    n = len(f)
    if sorted(f) != list(range(n)):
        raise ValueError('not a permutation')
    triples = [(x, y, z) for x, y, z in combinations(range(n), 3)
               if (x*(f[y]-f[z])+y*(f[z]-f[x])+z*(f[x]-f[y])) % n == 0]
    if len(triples) != expected:
        raise ValueError((n, expected, len(triples)))
    print(n, len(triples), f)


if __name__ == '__main__':
    for count, values in cases:
        check(count, values)
