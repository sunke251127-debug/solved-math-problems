"""Rational verification of constants and all four tail losses for r>=240."""
from fractions import Fraction as Q
from tail_bounds import tails


def main():
    tails(Q(729,10), wider=True)


if __name__ == "__main__":
    main()
