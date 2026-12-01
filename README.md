# r(4,t) = Ω(t³ / log⁴ t) in Lean 4

A Lean 4 / Mathlib formalization of the lower bound of

> S. Mattheus and J. Verstraëte, *The asymptotics of r(4,t)*, Annals of Mathematics 199 (2024),
> arXiv:2306.04007.

## Statements (`MVR4tChallenge.lean`)

* `MattheusVerstraete.r4t_lower_bound`: there are `c > 0` and `t₀` such that for all `t ≥ t₀` and
  `n ≤ c t³ / log⁴ t` some graph on `Fin n` is `K₄`-free and has no independent set of size `t`.
* `MattheusVerstraete.r4t_explicit`: the same with `t ≥ 2^64` and `c = 2^-50`.
* `MattheusVerstraete.theorem3`: for every prime `q ≥ 2^40`, a `K₄`-free graph on `q³(q-1)`
  vertices with `|X|(|X|-1) ≤ 128 q · #{(u,v) ∈ X² : u ~ v}` for all `|X| ≥ 256 q²`.
* `MattheusVerstraete.hermitian_no_onan`: no O'Nan configuration among the affine secants of the
  Hermitian curve `y^q + y = x^(q+1)` over `𝔽_{q²}`.

## Proof map (`MVR4t/`)

| File | Content |
|---|---|
| `Field.lean` | norm/trace fibres of `𝔽_{q²}/𝔽_q` by root counting |
| `ONan.lean` | Proposition 1: Gram-determinant argument |
| `Unital.lean` | affine Hermitian unital: `q³` points, `q³(q-1)` secants of size `q+1` |
| `Graph.lean` | random block graph, `K₄`-freeness, edges vs clique contributions |
| `MGF.lean` | `E exp(μS²) ≤ exp(μs + 2μ²s²)` for sums of signs (replaces Hoeffding–Azuma) |
| `Chernoff.lean` | lower tail of the clique contributions over all colourings |
| `CliqueLemma.lean` | Lemmas 1 and 2 (small, medium, large cliques) |
| `Pseudo.lean` | Lemma 3 and the union bound |
| `Extend.lean` | averaging from `m`-sets to larger sets |
| `Containers.lean` | Proposition 4 (Kleitman–Winston) |
| `Sampling.lean` | averaging over `k`-subsets |
| `Numeric.lean`, `Construction.lean`, `Final.lean` | parameters, Bertrand, asymptotics |
| `Statements.lean` | Mathlib-only forms |

## Build

`lake build` (Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`).
