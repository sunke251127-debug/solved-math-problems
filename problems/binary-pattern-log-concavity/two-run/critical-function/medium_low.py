"""Tensor Bernstein proof in the low columns, p>=2623, lambda<=73."""
from bernstein_low import verify as verify_columns


def verify():
    verify_columns(2623, 73, 11, lambda r: (5*r+9)//2)


if __name__ == "__main__":
    verify()
