"""Second enumeration by multiplying multiset factors directly.

Computes the same 14,336 endpoint counts as finite.py with a different
algorithm. Does not read the Lean files or the Lean-generated tables.
"""
from math import comb
from time import perf_counter
from finite import counts


def product_counts(m, N):
    f = [1] + [0] * N
    h = [1] + [0] * N
    groups = [[0] * (N + 1) for _ in range(m + 1)]
    groups[0][0] = 1

    def unlimited(a, types, d):
        # Multiply by (1 - x^d)^(-types). Process the target in descending
        # order to use each old coefficient before that entry is updated.
        mult = [1] + [comb(types + j - 1, j) for j in range(1, N//d + 1)]
        for n in range(N, d - 1, -1):
            for j in range(1, n//d + 1):
                a[n] += mult[j] * a[n-j*d]

    for d in range(1, N + 1):
        unlimited(f, h[d-1], d)
        if m == 0:
            unlimited(h, f[d], d)
        else:
            # Multiply by (1 - u*x^d)^(-f[d]) up to u^m. The marker u
            # counts nonempty colour classes. Only rows up to m contribute.
            mult = [1] + [comb(f[d] + j - 1, j) for j in range(1, min(m, N//d) + 1)]
            for k in range(m, 0, -1):
                for j in range(1, min(k, N//d) + 1):
                    src, dst = groups[k-j], groups[k]
                    shift = j*d
                    end = min(N - shift, (d - 1)*(k - j))
                    for i in range(end + 1):
                        dst[i+shift] += mult[j] * src[i]
            h[d] = sum(row[d] for row in groups)
    return f, h


if __name__ == "__main__":
    start = perf_counter()
    compared = 0
    for cap in (3, 4, 5, 6, 7, 8, 0):
        N = 1023
        lhs, rhs = counts(cap, N), product_counts(cap, N)
        for kind, row1, row2 in zip(("forests", "trees"), lhs, rhs):
            if len(row1) != N + 1 or len(row2) != N + 1:
                raise ArithmeticError("table length mismatch")
            for k, (a, b) in enumerate(zip(row1, row2)):
                if a != b:
                    raise ArithmeticError(("enumeration mismatch", cap, kind, k, a, b))
                compared += 1
        print("MATCH", cap or "unlimited", "through", N, "in",
              round(perf_counter() - start, 1), "s cumulative")
    print("PASS", compared, "entries agree")
