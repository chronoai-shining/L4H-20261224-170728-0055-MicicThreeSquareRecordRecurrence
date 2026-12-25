from collections import Counter
from math import isqrt


def prime_one_mod_four_factor(k):
    if k < 1:
        return None
    for p in range(2, isqrt(k) + 1):
        if k % p:
            continue
        if p % 4 == 1:
            return p
        while k % p == 0:
            k //= p
    return k if k % 4 == 1 and k > 1 else None


def split_root(k, p):
    a, b = next((a, isqrt(p-a*a)) for a in range(1, isqrt(p)) if a*a + isqrt(p-a*a)**2 == p)
    m = k // p
    return abs(a*a-b*b)*m, 2*a*b*m

limit = 50000
squarefree = bytearray([1]) * (limit + 1)
for p in range(2, isqrt(limit) + 1):
    for n in range(p * p, limit + 1, p * p):
        squarefree[n] = 0

counts = Counter()
best = {}
remaining = {}
for x in range(1, isqrt(limit) + 1):
    for y in range(0, min(x, isqrt(limit - x * x)) + 1):
        for z in range(0, min(y, isqrt(limit - x * x - y * y)) + 1):
            n = x * x + y * y + z * z
            if n <= 1258 or not squarefree[n]:
                continue
            triple = (x, y, z)
            best[n] = min(best.get(n, (x - z, triple)), (x - z, triple))
            if n % 3 == 2 or x <= y + 2 * z or 148 * (x - z) ** 2 <= 81 * n:
                continue
            if n % 3 == 0 and x % 3 != y % 3:
                continue
            category = f'n mod 3 = {n % 3}'
            counts[category, 'wide'] += 1
            methods = set()
            for v in {-z, z}:
                if (x + y + v) % 3 == 0 and 4 * y + v + 3 * z < 2 * x:
                    t = (x + y + v) // 3
                    candidate = (2 * t - v, 2 * t - y, x - 2 * t)
                    assert min(candidate) >= 0 and sum(u * u for u in candidate) == n
                    assert max(candidate) - min(candidate) < x - z
                    methods.add('reflection by 3')
                for name, u, w in [('rotation by 5 of extremes', x, y), ('rotation by 5 of smaller pair', y, x)]:
                    if (3 * u + 4 * v) % 5 or (u == y and w == x and y <= 3 * z):
                        continue
                    candidate = ((3 * u + 4 * v) // 5, (4 * u - 3 * v) // 5, w)
                    assert min(candidate) >= 0 and sum(u * u for u in candidate) == n
                    assert max(candidate) - min(candidate) < x - z
                    methods.add(name)
            counts[category, 'prior union'] += bool(methods)
            if z == 0:
                for k, keep in ((x, y), (y, x)):
                    p = prime_one_mod_four_factor(k)
                    if not p:
                        continue
                    candidate = (*split_root(k, p), keep)
                    assert sum(u*u for u in candidate) == n
                    assert max(candidate) - min(candidate) < x - z
                    methods.add('split zero root')
            for method in methods:
                counts[category, method] += 1
            counts[category, 'union'] += bool(methods)
            if not methods:
                remaining.setdefault(category, (n, triple))
for key in sorted(counts):
    print(*key, counts[key])
for category, (n, triple) in sorted(remaining.items()):
    print(category, 'remaining example', n, triple, 'least spread and witness', best[n])
