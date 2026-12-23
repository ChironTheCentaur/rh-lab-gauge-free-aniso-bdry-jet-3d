# Gauge-Free Lee–Uhlmann Boundary Jet Determination, Real-Analytic Nonlinear Weak `H¹(Q_L)` 3D Anisotropic DtN Map & Linearized Tensor Tomography (Lean 4)

Consolidated standalone Lean 4 (`v4.36.0`) + Mathlib formalization in the non-vacuous Hilbert Sobolev space `H¹(Q_L)` on the 3D cube `Q_L = (-L/2, L/2]³`.

## Main Results (`Palomar/Challenge.lean` & `Palomar/Solution.lean`)

1. **`analyticAt_and_concavity_weakDtN`**: Born–Neumann real-analyticity (`AnalyticAt ℝ ... 0`) and universal diagonal concavity (`d²/dt² ≤ 0`, with exact vanishing criterion) of `t ↦ ⟨Λ_{A₀ + t H} G, K⟩` for arbitrary bounded measurable uniformly elliptic `A₀` and bounded symmetric `H`.
2. **`exists_orderN_bdryNormal_diffeo_3D`**: Explicit global `C^∞` boundary-fixing box diffeomorphism `(Φ, Ψ)` of `Q_L` putting any smooth uniformly elliptic 3D conductivity into order-`N` boundary-normal coordinates across an open bottom-face patch `B(x₀, δ) × {-L/2}`.
3. **`gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1`**: Gauge-free Lee–Uhlmann (1989, *CPAM*, Theorem 1.1) finite-order boundary jet determination in canonical order-`(2N + 5)` normal gauge (zero boundary-normal-gauge input hypothesis).
4. **`gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1`**: Single-relative-diffeomorphism form `∂_z^m (Φ_* A₁) = ∂_z^m A₂` (`0 ≤ m ≤ N`) across `B(x₀, δ) × {-L/2}`.
5. **`nonlinear_aniso_dtn_first_order_gauge_and_solenoidal_recon_3D_H1`**: End-to-end nonlinear-to-Sharafutdinov bridge at `A₀ = I₃` (Saint-Venant vanishing, infinitesimal diffeomorphism gauge, solenoidal `L²` uniqueness, and closed-form 3-probe harmonic CGO reconstruction).
6. **`gauge_free_holder_aniso_bdry_cofactor_and_metric_3D_H1`**: Gauge-free `C^{0,α}` Hölder boundary cofactor and tangential metric `(det A) A⁻¹` reconstruction/determination at any bottom-face point with sharpness non-uniqueness of full boundary values `A(p₀)`.
7. **`tiltedVaryingCond_witness`**: Smooth `z`-varying non-diagonal witness violating boundary-normal gauge at orders 0 and 1, with order-`N` normal-gauge companions having equal weak `H¹` DtN map.
8. **`secondDeriv_weakDtN_strict_neg_witness`**: Strict concavity witness (`d²/dt² < 0`) on `Q_2`.

## Verification

```bash
lake exe cache get
lake build GaugeFreeAnisoBdryJet3D Palomar.Solution AxiomAudit
lake env lean AxiomAudit.lean
```
