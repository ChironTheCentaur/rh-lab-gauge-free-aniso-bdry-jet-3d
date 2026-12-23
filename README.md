# Gauge-Free Lee–Uhlmann Arbitrary-Order Boundary Jet Determination & Real-Analytic Nonlinear Weak `H¹(Q_L)` 3D Anisotropic DtN Map (Lean 4)

Standalone Lean 4 (`v4.36.0`) + Mathlib formalization in the non-vacuous Hilbert Sobolev space `H¹(Q_L)` on the 3D cube `Q_L = (-L/2, L/2]³`.

## Main Results (`Palomar/Challenge.lean` & `Palomar/Solution.lean`)

1. **`analyticAt_and_concavity_weakDtN`**: For any bounded measurable uniformly elliptic background `A₀`, bounded measurable symmetric perturbation `H`, and `G, K ∈ H¹(Q_L)`, the nonlinear weak `H¹` Dirichlet-to-Neumann pairing `t ↦ ⟨Λ_{A₀ + t H} G, K⟩` is real-analytic at `t = 0` (via a geometrically convergent Lax–Milgram Born–Neumann series), universally concave on the diagonal (`d²/dt² |_{t=0} ⟨Λ_{A₀ + t H} G, G⟩ ≤ 0`), and has vanishing second derivative iff `∫_{Q_L} (∇U_G)ᵀ H (∇E) dx = 0` for all `E ∈ H¹₀(Q_L)`.
2. **`exists_orderN_bdryNormal_diffeo_3D`**: For any smooth uniformly elliptic 3D anisotropic conductivity `A`, any open bottom-face patch `B(x₀, δ) × {-L/2}`, and any finite order `N : ℕ`, explicitly constructs a global `C^∞` boundary-fixing diffeomorphism `(Φ, Ψ)` of `Q_L` putting the Tartar pushforward `Φ_* A` into order-`N` boundary-normal gauge (`∂_z^k (Φ_* A)₀₂ = ∂_z^k (Φ_* A)₁₂ = ∂_z^k (det (Φ_* A)_T - 1) = 0` for `0 ≤ k ≤ N`).
3. **`gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1`**: Gauge-free Lee–Uhlmann (1989, *CPAM*, Theorem 1.1) finite-order boundary jet determination in weak `H¹(Q_L)` with **zero boundary-normal-gauge input hypothesis** — for each finite `N`, constructs global `C^∞` boundary-fixing diffeomorphisms `(Φ₁, Ψ₁), (Φ₂, Ψ₂)` into order-`(2N + 5)` boundary-normal gauge whose normal derivatives of orders `0 ≤ m ≤ N` agree identically across `B(x₀, δ) × {-L/2}`.
4. **`gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1`**: Single-relative-diffeomorphism form — constructs a single global `C^∞` boundary-fixing diffeomorphism `(Φ, Ψ)` of `Q_L` with `∂_z^m (Φ_* A₁) = ∂_z^m A₂` for all `0 ≤ m ≤ N` across `B(x₀, δ) × {-L/2}`.
5. **`tiltedVaryingCond_witness`**: Explicit smooth `z`-varying non-diagonal uniformly elliptic witness violating boundary-normal gauge at both orders 0 and 1, with order-`N` normal-gauge companions having equal weak `H¹(Q_2)` DtN map and strictly distinct boundary value.
6. **`secondDeriv_weakDtN_strict_neg_witness`**: Explicit strict concavity witness (`d²/dt² < 0`) at `A₀ = I₃`, `H(x) = x₀ · I₃`, `g(x) = x₀` on `Q_2`.

## Honest Scope & Attribution

- Adapts J. M. Lee & G. Uhlmann (1989), *Determining anisotropic real-analytic conductivities by boundary measurements*, Comm. Pure Appl. Math. 42 (1989), no. 8, 1097–1112 (`doi:10.1002/cpa.3160420804`), Theorem 1.1, into the weak `H¹(Q_L)` Dirichlet-to-Neumann setting.
- For each finite order `N`, the boundary-fixing diffeomorphism `(Φ, Ψ)` depends on `N`; constructing a single `N`-independent diffeomorphism matching all orders simultaneously and global nonlinear uniqueness for smooth non-analytic 3D anisotropic conductivities remain open and are not claimed.
- Includes 13 verbatim Apache-2.0 upstream helper modules from `facebookresearch/atlas-lean` (see `NOTICE` and `LICENSE.atlas`).

## Verification

```bash
lake exe cache get
lake build GaugeFreeAnisoBdryJet3D Palomar.Solution AxiomAudit
lake env lean AxiomAudit.lean
```

All six compared theorems depend strictly on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `admit`, and zero `native_decide`.
