# Why do two three-colour Ramsey graphs first differ at the sixth moment?

**汪成浩 (Wang Chenghao)** · [中文](README.md) · [Direct proof](lean/parity/README.en.md) · [Diagram proof](proof.en.md) · [Data](experiment/results/direct)

Start from either of two fixed triangle-free three-colourings of the complete graph on 16 vertices. Add one vertex and colour the 16 new edges independently using a common probability vector $(r,g,b)$. Let $N$ count the new monochromatic triangles.

The first five raw moments coincide. For these two labelled graphs,

$$
E_B[N^6]-E_A[N^6]=11520(rgb)^2 Q_rQ_gQ_b,
$$

where $Q_r=(1-2r)^2+2gb$ and the other two factors follow by cycling the colours. All three factors are positive in the interior. The sixth difference vanishes when any colour has probability zero.

With probabilities $(1/2,1/3,1/6)$ the two distributions differ at 21 values of $N$. Their sixth moment difference is exactly $1400/6561$. With equal probabilities it is $1280/2187$.

![Probability differences in percentage points for the unequal probabilities](difference.png)

## Reproduce

Use Python 3.10+ with the standard library. From the repository root run

```sh
python verify.py
python audit.py
```

The first command recomputes moments from the saved distributions. The second checks the independent run against the archive, replays three injected faults on a two-vertex fixture and verifies the four-vertex polynomial using integer arithmetic. To rerun the recursive enumeration into a fresh directory, use `python crosscheck.py scratch-full`. The subset-based program in [experiment](experiment/source/recompute.py) is a separate implementation.

The original experiment was performed in Open-Science. The later local replication checked 43,046,721 assignments per graph. All 484 bin entries agree across methods. Both use the same edge list. See [raw results](evidence/raw.json), [comparison](evidence/review.json), [test details](evidence/tests.json) and the [validation report in Chinese](validation.md).

## Proof status and attribution

The [full Lean project](lean/full) uses Lean 4.26.0 and a native counting certificate. Run `lake build Ramsey` inside that directory. The separate [analytic project](lean/analytic) covers selected steps of the paper argument. The original diagram route is still partially formalized.

Version 1.1 adds an [end-to-end finite-difference proof](lean/parity/README.en.md) of the same raw-moment statement. It uses the same graph and moment definitions without the native certificate. Group translations turn the difference of expectations into a sixth finite difference. Run `python lean/parity/check.py` with Lean 4.26.0 to rebuild the [theorems](lean/parity/PureMoment.lean) in a clean directory and check seven [axiom reports](lean/parity/check.log).

The base graphs are classical. See [related work](literature.md) and the references in the [Chinese proof](proof.md). This is an AI-assisted research manuscript, without external peer review or a claim of priority. Code is licensed under MIT. Original writing, figures and data are under CC BY 4.0. See [license scope](LICENSE.md).
