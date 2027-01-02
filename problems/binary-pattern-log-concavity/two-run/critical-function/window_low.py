"""Tensor Bernstein proof in the low columns, p>=251, lambda<=97."""
from bernstein_low import verify as verify_columns


def verify():
    verify_columns(251, 97, 11, lambda r: 3*r+4)


if __name__ == "__main__":
    verify()
