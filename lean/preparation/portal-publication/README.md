# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Botteron et al. Conjecture 15 on CHSH maximization by right multiplication in a nonlocal-box orbit

## Original statement

    A bipartite binary non-signalling box $B$ gives probabilities $B(a,b\mid x,y)$ for output bits $a,b$ given input bits $x,y$, with each party's output marginal independent of the other party's input. The Popescu–Rohrlich box $\mathrm{PR}$ assigns probability $1/2$ to each output pair satisfying $a\oplus b=xy$ and $0$ to the others. The shared-randomness box $\mathrm{SR}$ outputs $(0,0)$ or $(1,1)$ with equal probability, and the fully mixed box $\mathrm{I}$ assigns probability $1/4$ to each output pair.
    
    For the product $A\boxtimes B$ induced by the Brunner–Skrzypczyk wiring, send $(x,y)$ into $A$ to obtain $(a_1,b_1)$. Send $(xa_1,yb_1)$ into $B$ to obtain $(a_2,b_2)$, and output $(a_1\oplus a_2,b_1\oplus b_2)$. Here $\oplus$ denotes addition modulo $2$ and juxtaposition of bits denotes multiplication. The CHSH winning probability for uniform inputs is
    
    $$
    \operatorname{CHSH}(B)=\frac14\sum_{\substack{a,b,x,y\in\{0,1\}\\ a\oplus b=xy}}B(a,b\mid x,y).
    $$
    
    For every $P\in\operatorname{conv}\{\mathrm{PR},\mathrm{SR},\mathrm{I}\}$ with $\operatorname{CHSH}(P)\ge 3/4$ and every integer $k\ge 2$, let $\operatorname{Orbit}^{(k)}(P)$ consist of all products given by full binary parenthesizations of $k$ copies of $P$. Define $P^{\boxtimes 1}=P$ and $P^{\boxtimes(j+1)}=P^{\boxtimes j}\boxtimes P$ for $j\ge1$. This left-nested product belongs to the orbit by construction. Does it achieve the maximum CHSH value in that orbit? Equivalently, does the following inequality always hold?
    
    $$
    \operatorname{CHSH}(Q)\le \operatorname{CHSH}(P^{\boxtimes k})
    \qquad\text{for every }Q\in\operatorname{Orbit}^{(k)}(P).
    $$

## Source or original work

    Pierre Botteron, Anne Broadbent, Reda Chhaibi, Ion Nechita, and Clément Pellegrini, Algebra of Nonlocal Boxes and the Collapse of Communication Complexity, arXiv:2312.00725v3 (14 June 2024). Conjecture 15 (Dyck paths), §2.3, printed and PDF p. 16, immediately after Remark 14.

## Definitions and assumptions

    Take $P\in\widetilde{\mathcal A}=\{B\in\operatorname{conv}\{\mathrm{PR},\mathrm{SR},\mathrm{I}\}:\operatorname{CHSH}(B)\ge 3/4\}$ and an integer $k\ge 2$. Use the Brunner–Skrzypczyk wiring $W_{\mathrm{BS}}$ at every product.
