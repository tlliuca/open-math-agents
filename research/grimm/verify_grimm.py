"""Verify Grimm's conjecture for all starting integers and run lengths up to K.

Run with Python 3.8 or later: python3 verify_grimm.py 64

Put L = lcm(1,...,K-1). If no member of a run divides L, each contains
some prime power p^a >= K. Two members cannot select the same base p:
the lesser of their selected powers would divide their positive difference,
which is less than K. The selected bases therefore give a matching.

Otherwise take a composite divisor m of L in the run. The program checks
every such m. The run lies within K-1 places of m, and cannot cross a
known prime. In this neighborhood, the program finds and checks distinct
prime divisors below K for every number having only prime factors below K.
In the actual run, every remaining number has a prime factor >= K. Such
a prime divides at most one member of the run and is disjoint from all
small-prime assignments. Restriction and extension give the full matching.

A failed search merely rejects this sufficient neighborhood test. It does
not produce a counterexample to the conjecture.
"""

import argparse
from math import isqrt


def primes_below(limit):
    sieve = bytearray([1]) * limit
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit - 1) + 1):
        if sieve[p]:
            for multiple in range(p * p, limit, p):
                sieve[multiple] = 0
    return [n for n in range(2, limit) if sieve[n]]


def divisors_of_lcm(k, primes):
    divisors = [1]
    for p in primes:
        powers = [1]
        while powers[-1] * p < k:
            powers.append(powers[-1] * p)
        divisors = [d * power for d in divisors for power in powers]
    return divisors


def smooth_numbers(left, right, primes):
    # The right endpoint is excluded. Strip all powers of every prime below K.
    residual = list(range(left, right))
    for p in primes:
        for i in range((-left) % p, len(residual), p):
            value = residual[i]
            while value % p == 0:
                value //= p
            residual[i] = value
    return [left + i for i, value in enumerate(residual) if value == 1]


def verify_matching(numbers, primes):
    factors = {n: [p for p in primes if n % p == 0] for n in numbers}
    owner = {}

    def assign(n, seen):
        for p in factors[n]:
            if p in seen:
                continue
            seen.add(p)
            if p not in owner or assign(owner[p], seen):
                owner[p] = n
                return True
        return False

    for n in sorted(numbers, key=lambda x: len(factors[x])):
        if not assign(n, set()):
            raise ValueError(f'No matching found for {numbers}')
    # Check the produced witness independently of the augmenting-path logic.
    if sorted(owner.values()) != sorted(numbers) or any(n % p for p, n in owner.items()):
        raise ValueError(f'Invalid matching {owner} for {numbers}')


def verify(k):
    primes = primes_below(k)
    barriers = set(primes_below(max(k, 100_000)))
    divisors = divisors_of_lcm(k, primes)
    checked = largest = 0
    for pivot in divisors:
        if pivot == 1 or pivot in barriers:
            continue
        left, right = max(2, pivot - k + 1), pivot + k
        # A run containing pivot cannot go past a known prime on either side.
        # Disregarding other primes enlarges the candidate neighborhood.
        for n in range(pivot - 1, left - 1, -1):
            if n in barriers:
                left = n + 1
                break
        for n in range(pivot + 1, right):
            if n in barriers:
                right = n
                break
        members = smooth_numbers(left, right, primes)
        verify_matching(members, primes)
        checked += 1
        largest = max(largest, len(members))
    print(f'K={k}  L={max(divisors)}  divisors={len(divisors)}')
    print(f'composite pivots checked={checked}  largest small-prime matching={largest}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('K', nargs='?', type=int, default=64)
    args = parser.parse_args()
    if args.K < 2:
        parser.error('K must be at least 2')
    verify(args.K)
