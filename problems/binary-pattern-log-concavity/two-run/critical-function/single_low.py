"""Tensor Bernstein verification of the first four columns including support knots."""
from bernstein_low import verify as verify_columns


def main():
    verify_columns(381288, 200, 4, lambda r: 3*r+4)


if __name__ == "__main__":
    main()
