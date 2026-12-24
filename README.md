# Erdős 306 · Unit fractions with two or three primes

**Yes.** A positive rational $q$ is a finite sum of distinct unit fractions with each denominator a product of two distinct primes if and only if its reduced denominator is squarefree.

The additional result in [Review306.lean](Review306.lean) gives a three-prime representation for the **same class of rationals**. Choose any odd prime $w$ outside the reduced denominator and any lower cutoff $M$. One can require **every** denominator in the sum to exceed $M$ and be a product of three distinct primes including $w$.

## Proof, code and earlier review

* **Yuren Tang** gave the earlier [Lean argument](https://doi.org/10.5281/zenodo.20767390) for two primes, conditional on two stated Rosser–Schoenfeld bounds. [Shisheng Li's paper](https://arxiv.org/html/2609.32140v1) explicitly credits Tang for priority and for the circle-method framework. Li gave a shorter elementary construction and [companion Lean code](https://github.com/daizisheng/erdos-306/tree/1314c9a8bcedaaf986f61fb6cd7129a834116abb). Li's introduction already observes the necessity of the squarefree condition.
* **Steve Butler, Paul Erdős and Ronald L. Graham** proved the [three-prime result for integers](https://math.colgate.edu/~integers/p51/p51.pdf) in 2015. The formal proof in the source used here derives that case by a different route through Li's construction.
* **Linmiao Xu** authored the [Lean project cited by Formal Conjectures](https://github.com/linrock/math-proofs/tree/e1a5e2a3317007f0e31b98bf2e80383187b31238/erdos-306). It ports Li's code to Lean 4.35.0-rc2 and supplies the catalogue bridges and additional finite results. The [project record](https://github.com/linrock/math-proofs/blob/e1a5e2a3317007f0e31b98bf2e80383187b31238/erdos-306/formalization.yaml#L224-L236) describes AI assistance and earlier statement, axiom and comparator checks. This replay requires standard axioms only.
* [Colby J's 15 December 2026 exposition](https://erdosproblemaday.com/submission/3kcpne), in *Kelbo Research*, volume 2, Section 5, reviews Li's paper and acknowledges Tang's priority. EPAD classified it as **EXPOSITION**. Its reviewer checked the references and reported no independent Lean rebuild. EPAD's [July entry](https://erdosproblemaday.com/report/306) recorded a skip.

The present work compares the exact catalogue statements, replays the cited proof and derives the consequences below. It makes no priority claim.

## Matching both catalogue statements

[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/306.lean) uses $\omega(n)$ for the number of distinct prime factors and $\Omega(n)$ for their number with multiplicity. Equality of both counts to $r=2$ or $3$ means that the $r$ prime factors are distinct.

The first catalogue target uses a strictly increasing sequence, a dummy initial value $n_0=1$, and the sum over indices $1,\ldots,k$. The [source](https://github.com/linrock/math-proofs/blob/e1a5e2a3317007f0e31b98bf2e80383187b31238/erdos-306/Solution.lean#L34-L53) supplies both a `True ↔ …` theorem and the direct statement. We use the latter. The variant for integers keeps the catalogue's particular nesting of the consecutive inequalities and the sum. The two index bounds in the source have explicit proofs where the catalogue uses `by omega`. Lean accepts the same theorem at both types by proof irrelevance.

## Additional deductions

**Necessity.** The denominator of a sum of two rationals divides the least common multiple of the two reduced denominators. Taking the maximum of two prime exponents at most one again gives at most one. Induction proves `squarefree_sum`. Applying this to the reciprocals proves `necessary` and yields `two_iff` at the original indexed type, including positivity.

**Prescribing a common prime.** The proof of `three_above` follows Li's method of splitting a target into many equal small parts. It uses [Xu's lemma for avoiding one prime](https://github.com/linrock/math-proofs/blob/e1a5e2a3317007f0e31b98bf2e80383187b31238/erdos-306/Proofs/Blueprint306.lean#L1263-L1296). Write $q=a/b$ in lowest terms, with $b$ squarefree. Fix an odd prime $w\nmid b$.

1. Choose a prime $p>\max(b,w,400wq)$ and set $t=wq/p$. Then $0<t\le1/400$. Its reduced denominator divides $bp$, so is squarefree and avoids $w$.
2. The avoidance lemma represents $t$ by terms $1/(vu)$ with $v,u$ primes different from $w$ and $v\le2y^2<y^8<u$ for any sufficiently large scale $y$. Dividing by $w$ gives a representation of $q/p$ using $wvu$. Ordering $v<u$ ensures distinct products. Choosing $y>M$ puts all denominators above $M$.
3. Repeat $p$ times, always moving the cutoff above the previous maximum. Taking disjoint unions preserves distinctness and the unit fractions sum to $q$.

In particular the common prime itself may be chosen above any prescribed threshold. The converse in `three_iff` follows from the same squarefree-denominator argument as for two primes.

## Reproduce

Use Git, Python 3.11 or later and Lean 4.35.0-rc2. The [workflow](.github/workflows/check.yml) includes the Linux release checksum.

1. `python3 -B -u verify.py --sources-only` checks the [pinned revisions](project.json), [19 file digests](sources.sha256), [all 20 upstream statement pairs](comparison.py), both catalogue targets and six source mutations. The upstream `Challenge.lean` is read only as text. It contains statement holes, and the verifier rejects its import or compiled presence in the proof build.
2. `python3 -B -u verify.py` also retrieves locked dependencies and the mathlib cache, builds `Solution` and its imports, and compiles the review with warnings as errors. Three controls allow zero as the target, change the total prime count from three to four, or admit $w=2$. Each changed type must fail with the original proof and pass upon restoration. These tests check types only.
3. The full command audits the 20 published endpoints, three upstream lemmas and nine review results. It rejects an isolated proof hole and runs `leanchecker --fresh -v Review306`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The catalogue statements are credited to the Formal Conjectures Authors and used under [Apache-2.0](LICENSE-Apache-2.0). The original project is fetched at verification time. Its [provenance and license notices](https://github.com/linrock/math-proofs/blob/e1a5e2a3317007f0e31b98bf2e80383187b31238/erdos-306/THIRD_PARTY.md) cover Xu's Apache-2.0 work and Li's CC BY 4.0 code.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
