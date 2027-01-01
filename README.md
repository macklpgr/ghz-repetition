# Crossing at maximum entropy in classical GHZ repetition

Mack Grenfell · 1 January 2027 · Preprint

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [v1.0.1](https://github.com/macklpgr/ghz-repetition/releases/tag/v1.0.1)

In $n$ parallel copies of the classical GHZ game, the probability of winning every round is at most $2^{-99564n/551569}$. The argument optimizes the entropy of a pair of samples that agree on two differences. Exchanging one component between the samples and reversing the other two components then gives an exact symmetry between two maximizing laws. This supplies an extra constraint in a finite certificate of Shannon inequalities. Proposition 5 retains two information losses for exchangeable zero-sum triples supported on a common section, where parity determines each letter.

## Changes since [v1.0.0](https://github.com/macklpgr/ghz-repetition/releases/tag/v1.0.0)

Specified the common-section hypothesis and clarified the entropy symmetry at the two maximizers. Stated the information-loss inequality separately and added certificate counts and references. The repetition bound is unchanged.

## Scope and verification

The sharp rate remains open. The upper bound on the success root is 0.882390702, rounded upwards. For the probabilistic step, see Lemma 2 and the use of the orientation coin in Lemma 4.

The paper includes all 160 certificate rows. From the repository root, run `python3 -B check/text.py` to compare the printed rows, then `python3 -B check/check.py` and `python3 -B check/kernel.py`. The two verifiers use spans and kernels respectively and require only the Python standard library. Compare with [the replay output](check/output.txt).

For the formal checks, run `cd lean`, then `lean Crossing.lean` and `lean Linear.lean` with Lean 4.37.1. The first file proves selected coordinate identities. The second proves the three linear implications from explicit entropy-row hypotheses. To regenerate the second file run `python3 -B generate.py` in that directory. These two files assume the row identifications.

Rebuild from the repository root with `cd paper && tectonic main.tex`.

## Additional Lean checks

Lean proves the crossing lemma for finite abelian groups, the orientation symmetry and the six copy identities. This first supplement leaves 41 stationary and 87 game inequalities as hypotheses. The extension below proves them and completes the rate proof. [Statements and replay](lean/supplement/README.md) · [Axiom report](lean/supplement/audit.txt)

## Further Lean results

Lean proves Theorem 1 in full, from the classical game on bit strings to the finite win bound and the limiting rate below 0.882390702. The entry point is [`TaggedGame.repetition`](lean/extension/MainRate.lean). The extension also proves both losses in Proposition 5 and their normalized convergence to zero at the entropy bound. The game proof uses finite groups. The exact rate is open.

[Proof guide and replay](lean/extension/README.md) · [Axiom report](lean/extension/audit.txt)

## Provenance

OpenAI Codex developed the argument and wrote the manuscript and verification code under Mack Grenfell’s direction. The manuscript has received AI checks. No human mathematical verification or peer review is claimed. Corrections and references to prior work are welcome in [Issues](https://github.com/macklpgr/ghz-repetition/issues).

The [paper](paper/LICENSE) is licensed under CC BY 4.0. The [code](LICENSE) is available under MIT.
