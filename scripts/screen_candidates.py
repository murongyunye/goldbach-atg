#!/usr/bin/env python3
"""Candidate bridge screening for the ATG forward reduction (T-04 gate 3: numerical check).

The screening is deliberately cheap and falsification-oriented: it looks for concrete
numbers that *refute* a candidate bridge, not for evidence that a conjecture is true.

Candidates
----------
C1  entrywise main-term / error separation (binary, Milestone 1 "almost all even"):
    a pair (i, n-i) is certified when the Hardy-Littlewood main term
        M_n(i) = S(n) / (ln i * ln(n-i)),   S(n) = 2 C2 prod_{p|n, p>2} (p-1)/(p-2)
    exceeds 1/2 (then an error < 1/2 would force the 0/1 entry to be 1).
    Test: does max_i M_n(i) stay above 1/2?  If it drops below 1/2 for all large n,
    the entrywise route cannot certify a single pair.

C2  ternary 3-site tensor (Milestone 2, weak Goldbach):
    r_3(n) = #{(p,q,r) primes : p+q+r = n} for odd n.  Test: r_3(n) > 0 on a range.

C3  Chen-type 1+2 (Milestone 3):
    c_12(n) = #{(p, m) : p prime, m prime or semiprime, p+m = n} for even n.
    Test: c_12(n) > 0 on a range.

Usage:  python scripts/screen_candidates.py [--limit 200000]
"""
import argparse
import math


def sieve(n: int) -> bytearray:
    bs = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        bs[0] = 0
    if n >= 1:
        bs[1] = 0
    i = 2
    while i * i <= n:
        if bs[i]:
            start = i * i
            bs[start:n + 1:i] = b"\x00" * (((n - start) // i) + 1)
        i += 1
    return bs


C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423


def singular_series(n: int, small_primes) -> float:
    """2 C2 prod_{p|n, p>2} (p-1)/(p-2)."""
    s = 2.0 * C2
    m = n
    for p in small_primes:
        if p * p > m:
            break
        if m % p == 0:
            if p > 2:
                s *= (p - 1) / (p - 2)
            while m % p == 0:
                m //= p
    if m > 2:
        s *= (m - 1) / (m - 2)
    return s


def candidate_c1(limit: int) -> None:
    """Entrywise main-term test: largest n with max_i M_n(i) >= 1/2, plus samples."""
    bs = sieve(limit)
    primes = [i for i in range(2, limit + 1) if bs[i]]
    small = [p for p in primes if p * p <= limit]
    best_overall = 0.0
    best_n = 0
    last_pass = 0
    samples = {}
    for n in range(4, limit + 1, 2):
        s = singular_series(n, small)
        # The pair with i = 2 is a boundary artifact (ln 2 is tiny and "n-2 prime" is a
        # single special pair); the bulk of the criterion lives on odd i >= 3.  The
        # denominator ln i * ln(n-i) is smallest at the extreme i = 3, so checking i = 3
        # and i = n-3 suffices to bound max_i over odd i in [3, n-3].
        mx = 0.0
        for i in (3, n - 3):
            if 3 <= i <= n - 3:
                v = s / (math.log(i) * math.log(n - i))
                if v > mx:
                    mx = v
        if mx > best_overall:
            best_overall, best_n = mx, n
        if mx >= 0.5:
            last_pass = n
        if n in (10, 100, 1000, 10000, 100000) and n <= limit:
            samples[n] = (s, mx)
    print("== C1: entrywise main-term threshold (max over odd i>=3 of S(n)/(ln i ln(n-i)) >= 1/2) ==")
    print(f"range even n in [4, {limit}]")
    print(f"max over range: {best_overall:.4f} at n = {best_n}")
    print(f"largest n with some entry >= 1/2: {last_pass if last_pass else 'none'}")
    for n in sorted(samples):
        s, mx = samples[n]
        print(f"  n={n:>7}: S(n)={s:.4f}  max entry main term={mx:.5f}")
    print("verdict: after n =", last_pass, "no pair can be certified by an entrywise error < 1/2 bound;"
          " the main term decays like S(n)/(ln 3 ln n) -> 0.")
    print()


def candidate_c2(limit: int) -> None:
    """Ternary: r_3(n) for odd n in [7, limit]."""
    bs = sieve(limit)
    primes = [i for i in range(2, limit + 1) if bs[i]]
    r2 = [0] * (limit + 1)  # ordered binary count on [0, limit]
    for p in primes:
        if p > limit:
            break
        for q in primes:
            if p + q > limit:
                break
            r2[p + q] += 1
    worst = None
    cnt = 0
    for n in range(7, limit + 1, 2):
        # r3(n) = sum_{p prime <= n} r2(n - p)
        tot = 0
        for p in primes:
            if p > n:
                break
            tot += r2[n - p]
        cnt += 1
        if worst is None or tot < worst[1]:
            worst = (n, tot)
    print("== C2: ternary representation count r_3(n) on odd n in [7, %d] ==" % limit)
    print(f"checked {cnt} odd n; minimum r_3(n) = {worst[1]} at n = {worst[0]}; all positive: {worst[1] > 0}")
    print("note: positivity on a finite range is a consistency check only (not a proof of weak Goldbach).")
    print()


def candidate_c3(limit: int) -> None:
    """Chen-type: c_12(n) for even n in [4, limit]."""
    bs = sieve(limit)
    primes = [i for i in range(2, limit + 1) if bs[i]]
    is_semiprime = bytearray(limit + 1)
    for a in primes:
        if a * a > limit:
            break
        for b in primes:
            if a * b > limit:
                break
            is_semiprime[a * b] = 1
    worst = None
    for n in range(4, limit + 1, 2):
        tot = 0
        for p in primes:
            if p > n:
                break
            m = n - p
            if bs[m] or is_semiprime[m]:
                tot += 1
        if worst is None or tot < worst[1]:
            worst = (n, tot)
    print("== C3: Chen-type 1+2 representation count c_12(n) on even n in [4, %d] ==" % limit)
    print(f"minimum c_12(n) = {worst[1]} at n = {worst[0]}; all positive: {worst[1] > 0}")
    print("note: finite-range positivity only; Chen's theorem is a deep analytic result.")
    print()


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=200000)
    ap.add_argument("--ternary-limit", type=int, default=20001)
    args = ap.parse_args()
    candidate_c1(args.limit)
    candidate_c2(args.ternary_limit)
    candidate_c3(args.ternary_limit)


if __name__ == "__main__":
    main()
