"""Rational verification of constants and all four tail losses for the finite lattice, r>=240."""
from fractions import Fraction as Q
from tail_bounds import tails


def main():
    tails(Q(70151,1000), lattice=True)


if __name__ == "__main__":
    main()
