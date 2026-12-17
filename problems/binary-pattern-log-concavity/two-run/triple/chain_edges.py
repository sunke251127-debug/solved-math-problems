"""Newton certificates and direct finite checks for chains-finite.md."""

from edges import require, differences


def table(q, length, width, reverse):
    # In ascending order, truncated to 'width'. Reverse uses the
    # recurrence for y^(qm) T_m(1/y), including zeros at either end.
    rows = [[1]+[0]*(width-1)]
    for m in range(1, length+1):
        u = rows[m-1]
        v = rows[m-2] if m >= 2 else [0]*width
        delta = q if reverse else 0
        shift = q+1 if reverse else 0
        values = []
        s = 0
        for k in range(width):
            s += u[k]
            if k > q:
                s -= u[k-q-1]
            if k >= shift:
                s -= v[k-shift]
            if k >= shift+q:
                s += v[k-shift-q]
            values.append(s+(u[k-delta] if k >= delta else 0))
        rows.append(values)
    return rows


def read(rows, q, j, reverse):
    def t(m, k):
        if m < 0 or k < 0 or k > q*m:
            return 0
        return rows[m][q*m-k if reverse else k]

    def b(m, k):
        if j == 0:
            return (t(m, k)-t(m-1, k)+t(m-1, k-q+1)
                    + sum(t(m-1, k-i)-t(m-2, k-i) for i in range(q-1)))
        if j == 1:
            return t(m, k)+t(m, k-1)-t(m-1, k)
        if j == 2:
            return t(m, k)-t(m-1, k)
        return t(m, k)
    return b


def delta(b, e, m, k):
    y = b(m, k)
    require(y > 0, m, k)
    return (k+e)*y**2-(k+e+1)*b(m+1, k-1)*b(m-1, k+1)


def verify(q, low=304, high=192, mid=256):
    # Directly check the entire strip 0 <= m < mid.
    rows = table(q, mid, q*mid+1, False)
    count = left = right = 0
    for j in range(4):
        shift, e = int(j == 1), int(j == 3)
        b = read(rows, q, j, False)
        for m in range(mid):
            for k in range(1, q*m+shift+1):
                require(delta(b, e, m, k) > 0, q, j, m, k)
                count += 1

    # Fixed k and all m >= mid. The neighbors use k-1, k+1.
    lowrows = table(q, mid+2*low+1, low+1, False)
    for j in range(4):
        e = int(j == 3)
        b = read(lowrows, q, j, False)
        for k in range(1, low):
            start = max(mid, (k-int(j == 1)+q-1)//q)
            values = [delta(b, e, m, k) for m in range(start, start+2*(k+e)+1)]
            left += differences(values, (q, j, k, "low"))

    # Fixed deficit d = qm+shift-k. For d<=q the right neighbor vanishes.
    hr = table(q, mid+2*high+3, high+q+3, True)
    for j in range(4):
        shift, e = int(j == 1), int(j == 3)
        b = read(hr, q, j, True)
        for d in range(q+1, high+shift):
            start = max(mid, (low+d-shift+q-1)//q)
            values = [delta(b, e, m, q*m+shift-d) for m in range(start, start+2*d+2)]
            right += differences(values, (q, j, d, "high"))
    print(f"q={q}: {count:,} positions, {left:,} low and {right:,} high coefficients.",
          flush=True)
    return count, left, right


if __name__ == "__main__":
    for q in range(4, 9):
        verify(q)
