"""Rational verification of constants and all four tail losses for the finite lattice, r>=240."""
from fractions import Fraction as Q
from tail_bounds import tails


def main():
    tails(Q(73), lattice=True, wider=True)


if __name__ == "__main__":
    main()
