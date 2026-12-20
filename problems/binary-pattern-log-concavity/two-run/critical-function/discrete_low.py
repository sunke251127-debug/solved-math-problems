"""Tensor Bernstein proof in the low columns, p>=381288, lambda<=71."""
from bernstein_low import verify as verify_columns


def verify():
    verify_columns(381288, 71, 4, lambda r: (5*r+9)//2)


if __name__ == "__main__":
    verify()
