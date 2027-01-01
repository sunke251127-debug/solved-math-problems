"""Generate Lean certificates for a 189-cell base with nine independent rays."""
from pathlib import Path
import argparse
import sys
HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent/'radial'), str(HERE.parent/'code')]
import lean_radial as lr
from five_arms import A, G

TIPS = [((-7, -3), 4, False), ((6, -13), 5, False),
        ((16, 0), 1, False), ((4, 9), 2, False)]


def main(write=False):
    lr.sample('Fan', 22, A, G+TIPS)
    lr.record('Fan', 22, A, G+TIPS)
    base = HERE.parent/'formal' if HERE.name == 'code' else HERE/'formal'
    for name, s in lr.OUTPUT.items():
        assert name.startswith('RookFan')
        s = s.replace('by code/lean_radial.py', 'by radial/lean_fans.py')
        s = s.replace('by radial/lean_radial.py', 'by radial/lean_fans.py')
        s = s.replace('private theorem traceRows_complete','theorem traceRows_complete')
        p = base/(name+'.lean')
        if write:
            p.write_text(s, encoding='utf8', newline='\n')
        assert p.read_text('utf8') == s, name
    print('Nine-ray certificates checked', len(lr.OUTPUT))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    main(parser.parse_args().write)
