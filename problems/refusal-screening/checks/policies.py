"""Constructive protocols. Policies see ONLY pay() and offer() replies.
Indices internal to the code start at zero. Before each batch all vertex names are fixed.
"""
from itertools import combinations
from math import comb

def one_value(r,d,nominal=False):
    if r<=0: return 0,0
    m=r+2
    return min((r+(d-1)*comb(m-q,2)+d*comb(q,2)+int(nominal and q>1),q)
               for q in range(1,m//2+1))

def one_set(cores,d,X,nominal=False):
    m=len(cores)
    if m==2: return set()
    cost,q=one_value(m-2,d,nominal)
    early,late=cores[:m-q],cores[m-q:]
    paid=set(early[1:]+late[1:])
    for e in combinations(early,2): paid.update(X[e][1:])
    for e in combinations(late,2): paid.update(X[e])
    if nominal and q>1:
        paid.add(X[early[0],early[1]][0])
    assert len(paid)==cost
    return paid

def classify(Q,X):
    # Label 0, 1, 2 for every ordered core pair, representing no certificate,
    # certificate except for the first private vertex, or full certificate.
    return {e:(1+(path[0] in Q) if e[1] in Q and all(a in Q for a in path[1:]) else 0)
            for e,path in X.items()}

def triples(C,X,Q,nominal=False):
    h=classify(Q,X)
    if not all(h[i,j] or h[i,k] or h[j,k]==2 for i,j,k in combinations(C,3)):
        return False
    if nominal:
        S=[h[C[0],j] for j in C[1:]]
        return bool(S[0] and (2 in S or sum(v>0 for v in S)>=len(C)-2))
    return True

class Replies:
    def __init__(self,mod,F):
        self.g=mod.graph
        self.n=mod.n
        self.__F=F
        self.asked=set()
        self.refused=set()
        self.moves=[]
        self.score=0
        self.batches=[]
        self.started=False
    def pay(self,Q):
        assert not self.started
        assert not self.asked & Q
        if not Q: return
        self.batches.append(tuple(sorted(Q)))
        self.asked.update(Q)
        self.refused.update(Q & self.__F)
    def offer(self,i):
        self.started=True
        v=self.moves[-1] if self.moves else self.n
        assert i in self.g[v],(v,i,self.moves)
        if i in self.__F:
            self.refused.add(i)
            return False
        self.moves.append(i)
        self.score+=self.g[v][i]
        return True

def finish(tx,X,i,j):
    for x in (*X[i,j][1:],j):
        if not tx.offer(x): raise AssertionError((i,j,x,tx.refused,tx.moves))

def fallback(C,X,tx,r,nominal=False):
    """No further probes. Works for every list satisfying the triple condition."""
    while True:
        R=tx.refused
        live=[i for i in C if i not in R]
        safe={}; full=[]
        spare=r-len(R)
        for i,j in combinations(live,2):
            path=X[i,j]
            if any(x in R for x in path): continue
            if (j in tx.asked and all(x in tx.asked for x in path[1:])) or not spare:
                safe.setdefault(i,[]).append(j)
                if path[0] in tx.asked or not spare: full.append((i,j))
        forced=nominal and not R
        if forced: i=live[0]
        elif full: i=full[0][0]
        else: i=live[0]
        if tx.offer(i): break
    options=[b for a,b in full if a==i]
    options+=[j for j in safe.get(i,[]) if j not in options]
    if forced:
        assert i==C[0] and C[1] in options
        options.remove(C[1])
        options.insert(0,C[1])
    for j in options:
        if tx.offer(X[i,j][0]):
            finish(tx,X,i,j)
            if forced and not tx.refused:
                for e in zip(C[1:],C[2:]):
                    for x in (*X[e],e[1]):
                        if not tx.offer(x): return
            return
    assert len(tx.refused)==r
    j=next(j for j in live if j>i and not any(x in tx.refused for x in X[i,j]))
    if not tx.offer(X[i,j][0]): raise AssertionError
    finish(tx,X,i,j)

def one(C,d,X,tx,r,nominal=False):
    tx.pay(one_set(C,d,X,nominal))
    fallback(C,X,tx,r,nominal)

def two_simple(C,d,X,tx,r):
    # Two batches before any offer. Last core held as an unqueried alternative.
    tx.pay(set(C[:-1]))
    good=[i for i in C[:-1] if i not in tx.refused]
    i=good[0]
    tx.pay({x for j in good[1:] for x in X[i,j][1:]})
    fallback(C,X,tx,r)

def front(C,d,X,tx,r):
    # Last core is queried first. A positive answer allows a star of options.
    a=len(C)-2
    if a<=1:
        one(C,d,X,tx,r)
        return
    j=C[-1]
    tx.pay({j})
    if j in tx.refused:
        if a<=3: one(C[:-1],d,X,tx,r)
        else: two_simple(C[:-1],d,X,tx,r)
        return
    Q={x for i in C[:a-1] for x in X[i,j]}
    Q.update(X[C[a-1],j][1:])
    tx.pay(Q)
    # Only the star arms, whose sources may have refused, are tried.
    for i in C[:a]:
        if any(x in tx.refused for x in X[i,j]): continue
        if not tx.offer(i): continue
        if tx.offer(X[i,j][0]):
            finish(tx,X,i,j)
            return
        assert len(tx.refused)==r
        if not tx.offer(X[i,C[-2]][0]): raise AssertionError
        finish(tx,X,i,C[-2])
        return
    assert len(tx.refused)==r
    i=C[-2]
    if not tx.offer(i) or not tx.offer(X[i,j][0]): raise AssertionError
    finish(tx,X,i,j)
