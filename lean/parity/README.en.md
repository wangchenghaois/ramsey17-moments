# Six pairs of groups give six finite differences

**Wang Chenghao (汪成浩)** · [中文推导](README.md) · [Theorems](PureMoment.lean) · [Build record](check.log)

The proof starts at the existing weighted raw moment [definition](../full/Bridge.lean). No enumeration of the new edge colours is required. It uses a symmetry of these particular graphs, so the diagram reduction and Fourier classification in the [earlier proof](../../proof.en.md) are not prerequisites.

## 1. Moving one twist

Within each group order the coordinates as $00,01,10,11$. The three nontrivial characters are $U=(+,-,+,-)$, $V=(+,-,-,+)$ and $W=(+,+,-,-)$. Let $z$ count hits inside groups. For each pair of groups let $a_e$ denote the hit count under the original rule, $b_e$ the count with its two output colours interchanged. A hit means both endpoint labels agree with the edge colour.

|Index|Groups|Character|Original colours for equal / opposite signs|Translation from preceding row|
|---|---|---|---|---|
|0|03|W|B / G|This is the twist distinguishing the two graphs|
|1|01|U|R / G|XOR 11 in group 0|
|2|02|V|R / B|XOR 01 in group 0|
|3|12|W|B / G|XOR 10 in group 2|
|4|13|V|R / B|XOR 10 in group 1|
|5|23|U|R / G|XOR 01 in group 3|

Every indicated translation permutes four iid labels, hence preserves their joint law. It fixes internal differences and toggles the two adjacent rows of the table, fixing all others. Use $D_e f(t)=f(t+a_e)-f(t+b_e)$ for fixed labels and put

$$
F_j=(D_j\cdots D_0 f)\left(z+\sum_{e>j}a_e\right).
$$

Then $E F_0=E_A f(N)-E_B f(N)$. In $F_{j-1}$ the indicated change of variables negates $D_{j-1}$ and replaces the shift $a_j$ by $b_j$. Adding the original and transformed expressions gives $F_j$. Thus $E F_j=2 E F_{j-1}$. Five steps give

$$
32(E_A f(N)-E_B f(N))=E[(D_5\cdots D_0 f)(z)].
$$

Finite differences kill powers below six. For the sixth power the right side is $720 E\prod_e(a_e-b_e)$. See [Differences](Differences.lean) and [Twists](Twists.lean).

## 2. Only the local third moment survives

Write $U_q(i)$ for the signed sum of colour-$i$ indicators in group $q$, with signs $U$, and similarly for $V,W$. For a pair of groups using $U$ the difference is $U_q(R)U_{q'}(R)-U_q(G)U_{q'}(G)$. Use the other two ordered colour pairs for $V$ and $W$.

Each group contributes one of each character. In $E[U_q(i)V_q(j)W_q(k)]$, centre each indicator first, since each sign vector sums to zero. Three positions that are not identical include a singleton, whose centred factor averages to zero by independence. At each of the four coincident positions the sign product is one. The local expectation is therefore $4T_{ijk}$ where $T$ is the third central product of three colour indicators of a single draw. [LocalTriple](LocalTriple.lean) proves this identity by splitting the group into two iid pairs.

Let $i,j,k,l,m,n$ be the colour slots for $01,02,03,23,13,12$. Apply the difference of evaluations at each slot's two colours, in the table's order, to $T_{ijk}T_{imn}T_{ljn}T_{lmk}$. Call the result $C$. Independence of the groups gives $E\prod_e(a_e-b_e)=4^4 C$.

## 3. Contracting opposite edges

Fix the first slot at red or green and order the last two slots as $RB,RG,BB,BG$. The two rows are

$$
x=(rb(2r-1),rg(2r-1),rb(2b-1),2rgb),
$$

$$
y=(2rgb,rg(2g-1),gb(2b-1),gb(2g-1)).
$$

Put $P_{ab}=x_ax_b-y_ay_b$. Contracting the two opposite $U$ edges and collecting terms gives

$$
C=\sum_{a=1}^4 P_{aa}^2-2(P_{12}^2+P_{13}^2+P_{24}^2+P_{34}^2)+4P_{14}P_{23}.
$$

[CloseForm](CloseForm.lean) proves the contraction for a general tensor and checks the polynomial identity after substituting $b=1-r-g$. With $Q_r=(1-2r)^2+2gb$ and cyclic variants, the result is $C=-2(rgb)^2 Q_rQ_gQ_b$. Switching to $B-A$ gives coefficient $720\cdot4^4\cdot 2/32=11520$.

## Rebuild

From the repository root with Lean 4.26.0 in PATH and Python 3.10+ run

```sh
python lean/parity/check.py
```

The runner uses a temporary directory and checks seven axiom reports. The scaled identities hold over commutative rings. The unscaled statements use a linearly ordered commutative ring to cancel 32. A rational instance is included. The probability interpretation is a normalized, nonnegative finite weighted sum. The proof checks the fixed graph rows against their coordinate definition, performs finite colour case splits and normalizes polynomials. It does not traverse assignments, four-sets or four-vertex colour words. It does not import the native counting certificate.
