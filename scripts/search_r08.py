#!/usr/bin/env python3
"""Deterministic exact-arithmetic search for R08's outside-mod-4 baseline.

Searches moduli 2^3..2^8, residues 3 mod 4, and words of length 2..6.
Every step requires the current period to contain the extra valuation bit.
The first candidate is discovery evidence only; Lean checks the theorem.
"""


def first_candidate():
    for exponent in range(3, 9):
        modulus = 2**exponent
        for residue in range(3, modulus, 4):
            value, period = residue, modulus
            word, chain = [], []
            for depth in range(1, 7):
                numerator = 3 * value + 1
                valuation = 0
                while numerator % 2 == 0:
                    numerator //= 2
                    valuation += 1
                if period % (2 ** (valuation + 1)):
                    break
                period //= 2**valuation
                value = numerator % period
                word.append(valuation)
                chain.append((period, value))
                if depth < 2:
                    continue
                a, b, d = 1, 0, 1
                for k in word:
                    a, b, d = 3 * a, 3 * b + d, d * 2**k
                if d > a:
                    return modulus, residue, word, chain, b // (d - a) + 1
    raise RuntimeError("no candidate within the declared search bounds")


if __name__ == "__main__":
    print(first_candidate())
