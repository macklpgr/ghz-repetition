# Classical GHZ repetition

[MainRate.lean](MainRate.lean) proves Theorem 1 of [the paper](../../paper/main.pdf). The entry point is **`TaggedGame.repetition`**. It has no premises. For every block length $n$, including zero, the maximum number of winning question pairs satisfies

$$W_n^{551569}\le 2^{1003574n}.$$

The same declaration proves that the success roots converge to their supremum over positive block lengths and that

$$\rho\le 2^{-99564/551569}<0.882390702.$$

## Which game is checked?

In [TaggedGame.lean](TaggedGame.lean), a strategy is three functions from $n$ bits to $n$ bits. The inputs are $u,v,u\oplus v$. The outputs must XOR to $u\lor v$ in every coordinate. Each player can use the entire local input. The definition of `value` maximizes over all such strategies. [Operational.lean](Operational.lean) checks the uniform weighting of the $4^n$ ordered question pairs. `TaggedGame.with_shared_randomness` gives the same probability bound for every question-independent distribution over strategies.

## How the proof fits together

1. The [first supplement](../supplement/GHZCrossing.lean) constructs the maximizing laws, proves crossing, builds the conditional copies and combines the certificate rows. Its two sets of missing witnesses are supplied here.
2. [FiberEntropy.lean](FiberEntropy.lean) and [LinearForms.lean](LinearForms.lean) give the finite entropy and observation rules. [BaseRows.lean](BaseRows.lean), [StationaryRows.lean](StationaryRows.lean) and [GameRows.lean](GameRows.lean) supply the missing inequalities. Counting the copy equalities and imported inequalities as in the paper gives 24 base, 43 stationary and 93 game rows. The first supplement handles the copy equations and combines the rows. The extension supplies the three-letter inequality used in the stationary calculation. They use the certificate data from this repository. No external computation of an orbit, entropy equality or linear inequality is taken as an assumption.
3. [ThreeLetter.lean](ThreeLetter.lean) proves `GHZCross.Cert.threeLetter`. [Stationary.lean](Stationary.lean) gives `GHZCross.stationaryWitness` and `GHZCross.auxiliaryLoss`. [GameCompletion.lean](GameCompletion.lean) proves `GHZCross.gameWitness`, `GHZCross.twoLosses` and `GHZCross.sectionEntropy`. These results use finite abelian groups annihilated by four. A letter on a section is determined by its double. For the game inequality the probability law on pairs is invariant under swapping the pair and exchanging the last two entries of the zero-sum triple. The three marginal supports must be sections.
4. [LossLimit.lean](LossLimit.lean) proves that the two losses divided by the positive marginal entropy both vanish along any sequence that approaches the entropy bound.
5. The last counting step uses a variant of the paper's argument. Give each player a distinct tag, concatenate $k$ winning pairs, and inject those sequences into the set of zero-sum triples on the tagged alphabet. Use the uniform law on **all** such triples. Permuting the entries preserves this law. The alphabet has size $3(2^n)^k$, so its logarithmic tag cost is independent of $k$. Letting $k$ grow removes that cost.
6. [RepetitionRate.lean](RepetitionRate.lean) proves supermultiplicativity by concatenation and bounds the exponential with a finite Taylor sum. [Operational.lean](Operational.lean) proves the supremum formula. [MainRate.lean](MainRate.lean) supplies the entropy inequality at every block length and every product length, and proves the finite probability bound `TaggedGame.success_bound`.

The code uses natural logarithms for entropy. The inequalities are homogeneous. The decimal comparison is strict and uses exact rationals. The proof gives an upper bound. The exact asymptotic rate remains open.

The replay also exports the principal declarations with `leanexport` and runs `leanchecker --from-export` using Lean’s default kernel. This includes the loss limit. The export is temporary. Use a built Git checkout of the pinned mathlib revision. The supplied dependency builds are trusted.

## Reproducing these checks

Use Lean 4.37.1 and compiled mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` with its dependencies. From this directory run

```sh
python3 -B replay.py /absolute/path/to/.lake/packages
```

The checker builds the additional modules and their local dependencies from [the first supplement](../supplement/README.md) in a temporary directory. It treats warnings as errors. See the [recorded output](audit.txt) for the axiom checks.

OpenAI Codex developed this formalization under Mack Grenfell’s direction. No human mathematical verification or peer review is claimed.
