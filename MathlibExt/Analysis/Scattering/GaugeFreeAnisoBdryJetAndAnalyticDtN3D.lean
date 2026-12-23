/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Taylor
public import MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

/-!
# Gauge-Free Arbitrary-Order Boundary Jet Determination & Real-Analytic Anisotropic DtN (AH72)

Advances Track F1 (general smooth 3D anisotropic Calderón in the non-vacuous weak Hilbert Sobolev
space `H¹(Q_L)`) beyond `AH52` (which required `IsBdryNormalGauge` as an input hypothesis) and
`AH69` (which established 1st-order Fréchet differentiability and 0th-order point-level boundary
cofactor determination):

1. **Section 1 — Full Real-Analytic Born–Neumann Expansion & Concavity of the Nonlinear Weak
   `H¹(Q_L)` Anisotropic DtN Map:**
   - Constructs the Lax–Milgram Born–Neumann resolvent step `bornNeumannStep` on `H¹₀(Q_L)` for any
     bounded measurable uniformly elliptic background `A₀` and bounded measurable symmetric
     perturbation `H` (`IsBddSymmPert L M H`).
   - Proves geometric convergence of the full Born–Neumann series in `H¹(Q_L)` and for
     `t ↦ dtnPairing L (A₀ + t • H) g h` on `6 * M * |t| ≤ c_min`.
   - Proves **`hasFPowerSeriesAt_dtnPairing`** and **`analyticAt_dtnPairing`**
     (`AnalyticAt ℝ (fun t => dtnPairing L (fun x => A₀ x + t • H x) g h) 0`), exact `k`-th
     order derivatives `iteratedDeriv_dtnPairing_zero`, exact 2nd-order Fréchet derivative
     `secondDeriv_dtnPairing_eq`, and **concavity of the DtN quadratic form**
     `secondDeriv_dtnPairing_diag_nonpos` (with exact zero characterization).
2. **Section 2 — Global `C^∞` Box Diffeomorphism Group & Explicit Order-`N` Boundary-Normal
   Coordinates (`IsOrderNBdryNormalGauge`):**
   - Defines `IsGlobalBoxDiffeo L Φ Ψ` (closed under identity, inverse, composition, and iteration)
     and proves functoriality, smoothness, uniform ellipticity, weak `H¹(Q_L)` DtN invariance, and
     the exact polynomial adjugate pullback identity `(Φ_* A).adjugate = DΨᵀ (A.adjugate ∘ Ψ) DΨ`.
   - Proves `exists_orderN_bdryNormal_diffeo_3D`: for ANY `C^∞` uniformly elliptic 3D conductivity
     `A`, ANY order `N : ℕ`, and ANY open patch `B(x₀, δ) ⊂ {x₂ = -L/2}`, constructs an explicit
     global `C^∞` boundary-fixing diffeomorphism `(Φ, Ψ)` of `Q_L` putting `Φ_* A` into order-`N`
     boundary-normal coordinates on `B(x₀, δ) × {-L/2}` (iterated small shears & vertical warps at
     order `0`, followed by inductive monomial diffeomorphisms at orders `k = 1, ..., N`).
3. **Section 3 — Gauge-Free Lee–Uhlmann (1989, *CPAM*, Theorem 1.1) Arbitrary-Order Boundary Jet
   Determination in Weak `H¹(Q_L)`:**
   - Using an exact-`IsBdryNormalGauge` smooth projection `bngProj A` agreeing with `A` to order
     `2 N + 5` on `B(x₀, δ) × {-L/2}` together with `AH52`'s WKB engine and `AH69`'s 0th-order
     cofactor recovery, proves **`gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1`** and the
     single-relative-diffeomorphism form **`gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1`**:
     two arbitrary `C^∞` uniformly elliptic 3D conductivities with equal weak `H¹(Q_L)` DtN maps
     (**ZERO `IsBdryNormalGauge` input hypothesis!**) agree to ALL normal-derivative orders
     `0 ≤ m ≤ N` on `B(x₀, δ) × {-L/2}` after a global `C^∞` boundary-fixing diffeomorphism.
4. **Section 4 — Non-Trivial Tilted `z`-Varying Anisotropic Witness, Strict Concavity Witness &
   Grand Capstone.**

## Attribution & Honest Scope

- Boundary jet determination up to boundary-fixing diffeomorphism formalizes J. M. Lee and
  G. Uhlmann (1989), *Determining anisotropic real-analytic conductivities by boundary
  measurements*, Comm. Pure Appl. Math. 42, Theorem 1.1, in the non-vacuous weak `H¹(Q_L)`
  formulation.
- Global nonlinear uniqueness up to diffeomorphism for general smooth non-analytic, non-CTA 3D
  anisotropic conductivities remains an open problem beyond boundary jet determination.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D

/-! ## Section 1: Real-Analytic Born–Neumann Series & Concavity of Weak `H¹` Anisotropic DtN -/

section RealAnalyticBornNeumann

private lemma abs_quad_le_of_bdd_entry {B : Matrix (Fin 3) (Fin 3) ℝ} {M : ℝ}
    (hB : ∀ i j, |B i j| ≤ M) (v : Fin 3 → ℝ) :
    |dotProduct v (B.mulVec v)| ≤ 3 * M * ∑ i : Fin 3, v i ^ 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hB 0 0)
  have h1 : |dotProduct v (B.mulVec v)| ≤ ∑ i : Fin 3, ∑ j : Fin 3, M * (|v i| * |v j|) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    calc |v i| * (|B i j| * |v j|) = |B i j| * (|v i| * |v j|) := by ring
      _ ≤ M * (|v i| * |v j|) := mul_le_mul_of_nonneg_right (hB i j) (by positivity)
  refine h1.trans ?_
  simp only [Fin.sum_univ_three]
  have h2 : (|v 0| + |v 1| + |v 2|) ^ 2 ≤ 3 * (|v 0| ^ 2 + |v 1| ^ 2 + |v 2| ^ 2) := by
    nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 1| - |v 2|), sq_nonneg (|v 0| - |v 2|)]
  simp only [sq_abs] at h2
  nlinarith [mul_le_mul_of_nonneg_left h2 hM]

private def shiftMat3 (s : ℝ) : AnisoMatR 3 := fun _ => s • (1 : Matrix (Fin 3) (Fin 3) ℝ)

private lemma isMeasurableAnisoElliptic_shiftMat3 {L M : ℝ} (_hM : 0 ≤ M) :
    IsMeasurableAnisoElliptic L 1 (6 * M + 1) (shiftMat3 (3 * M + 1)) := by
  refine ⟨fun i j => aestronglyMeasurable_const, Eventually.of_forall fun _ => ?_⟩
  refine ⟨Matrix.isSymm_one.smul (3 * M + 1), fun v => ?_⟩
  have hdot : dotProduct v (((3 * M + 1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec v) =
      (3 * M + 1) * ∑ i : Fin 3, v i ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1; simp [dotProduct, sq]
  have h0 : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [show shiftMat3 (3 * M + 1) _ = (3 * M + 1) • (1 : Matrix (Fin 3) (Fin 3) ℝ) from rfl, hdot]
  constructor <;> nlinarith

private lemma isMeasurableAnisoElliptic_pert_add_shift {L M : ℝ} (_hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) :
    IsMeasurableAnisoElliptic L 1 (6 * M + 1)
      (fun x => H x + shiftMat3 (3 * M + 1) x) := by
  refine ⟨fun i j => (hH.1 i j).add aestronglyMeasurable_const, ?_⟩
  filter_upwards [hH.2] with x hx
  refine ⟨hx.1.add (Matrix.isSymm_one.smul (3 * M + 1)), fun v => ?_⟩
  have hdot1 : dotProduct v ((shiftMat3 (3 * M + 1) x).mulVec v) =
      (3 * M + 1) * ∑ i : Fin 3, v i ^ 2 := by
    unfold shiftMat3
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1; simp [dotProduct, sq]
  have hsplit : dotProduct v ((H x + shiftMat3 (3 * M + 1) x).mulVec v) =
      dotProduct v ((H x).mulVec v) + (3 * M + 1) * ∑ i : Fin 3, v i ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add, hdot1]
  have hq := abs_le.mp (abs_quad_le_of_bdd_entry hx.2 v)
  have h0 : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hsplit]
  constructor <;> linarith [hq.1, hq.2]

private lemma h1AnisoBilin_bdd_eq_sub {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (u v : H1Box3 L) :
    h1AnisoBilin L H u v =
      h1AnisoBilin L (fun x => H x + shiftMat3 (3 * M + 1) x) u v -
        h1AnisoBilin L (shiftMat3 (3 * M + 1)) u v := by
  have h1 := isMeasurableAnisoElliptic_pert_add_shift hM hH
  have h2 := isMeasurableAnisoElliptic_shiftMat3 (L := L) hM
  have hsub := h1AnisoBilin_sub_mat_meas hL zero_lt_one h1 h2 u v
  have hfn : (fun x => (H x + shiftMat3 (3 * M + 1) x) - shiftMat3 (3 * M + 1) x) = H := by
    funext x; simp
  rw [← hsub, hfn]

private lemma abs_h1AnisoBilin_le_bdd {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (u v : H1Box3 L) :
    |h1AnisoBilin L H u v| ≤ 3 * M * ‖h1GradLp L u‖ * ‖h1GradLp L v‖ := by
  have h1 := isMeasurableAnisoElliptic_pert_add_shift hM hH
  have h2 := isMeasurableAnisoElliptic_shiftMat3 (L := L) hM
  rw [h1AnisoBilin_bdd_eq_sub hL hM hH,
    h1AnisoBilin_eq_inner_meas hL zero_lt_one h1,
    h1AnisoBilin_eq_inner_meas hL zero_lt_one h2, ← inner_sub_right]
  have hbd : ∀ᵐ x ∂(μBox3 L), ∀ i j : Fin 3,
      |(H x + shiftMat3 (3 * M + 1) x) i j - shiftMat3 (3 * M + 1) x i j| ≤ M := by
    filter_upwards [hH.2] with x hx i j
    have : (H x + shiftMat3 (3 * M + 1) x) i j - shiftMat3 (3 * M + 1) x i j = H x i j := by
      simp [Matrix.add_apply]
    rw [this]; exact hx.2 i j
  have hdiff := norm_mulAnisoLpMeas_sub_le_of_ae_entry_bound hL zero_lt_one hM h1 h2 hbd
    (h1GradLp L v)
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖h1GradLp L u‖ * ‖mulAnisoLpMeas hL zero_lt_one h1 (h1GradLp L v) -
        mulAnisoLpMeas hL zero_lt_one h2 (h1GradLp L v)‖
      ≤ ‖h1GradLp L u‖ * (3 * M * ‖h1GradLp L v‖) :=
        mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
    _ = 3 * M * ‖h1GradLp L u‖ * ‖h1GradLp L v‖ := by ring

private lemma h1AnisoBilin_bdd_add_right {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (u v₁ v₂ : H1Box3 L) :
    h1AnisoBilin L H u (v₁ + v₂) = h1AnisoBilin L H u v₁ + h1AnisoBilin L H u v₂ := by
  have h1 := isMeasurableAnisoElliptic_pert_add_shift hM hH
  have h2 := isMeasurableAnisoElliptic_shiftMat3 (L := L) hM
  rw [h1AnisoBilin_bdd_eq_sub hL hM hH, h1AnisoBilin_bdd_eq_sub hL hM hH u v₁,
    h1AnisoBilin_bdd_eq_sub hL hM hH u v₂,
    h1AnisoBilin_add_right_meas hL zero_lt_one h1,
    h1AnisoBilin_add_right_meas hL zero_lt_one h2]
  ring

private lemma h1AnisoBilin_bdd_smul_right {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (a : ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L H u (a • v) = a * h1AnisoBilin L H u v := by
  have h1 := isMeasurableAnisoElliptic_pert_add_shift hM hH
  have h2 := isMeasurableAnisoElliptic_shiftMat3 (L := L) hM
  rw [h1AnisoBilin_bdd_eq_sub hL hM hH, h1AnisoBilin_bdd_eq_sub hL hM hH u v,
    h1AnisoBilin_smul_right_meas hL zero_lt_one h1,
    h1AnisoBilin_smul_right_meas hL zero_lt_one h2]
  ring

private lemma h1AnisoBilin_bdd_add_left {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (u₁ u₂ v : H1Box3 L) :
    h1AnisoBilin L H (u₁ + u₂) v = h1AnisoBilin L H u₁ v + h1AnisoBilin L H u₂ v := by
  have h1 := isMeasurableAnisoElliptic_pert_add_shift hM hH
  have h2 := isMeasurableAnisoElliptic_shiftMat3 (L := L) hM
  rw [h1AnisoBilin_bdd_eq_sub hL hM hH, h1AnisoBilin_bdd_eq_sub hL hM hH u₁ v,
    h1AnisoBilin_bdd_eq_sub hL hM hH u₂ v,
    h1AnisoBilin_add_left_meas hL zero_lt_one h1,
    h1AnisoBilin_add_left_meas hL zero_lt_one h2]
  ring

private lemma h1AnisoBilin_bdd_smul_left {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (a : ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L H (a • u) v = a * h1AnisoBilin L H u v := by
  have h1 := isMeasurableAnisoElliptic_pert_add_shift hM hH
  have h2 := isMeasurableAnisoElliptic_shiftMat3 (L := L) hM
  rw [h1AnisoBilin_bdd_eq_sub hL hM hH, h1AnisoBilin_bdd_eq_sub hL hM hH u v,
    h1AnisoBilin_smul_left_meas hL zero_lt_one h1,
    h1AnisoBilin_smul_left_meas hL zero_lt_one h2]
  ring

private lemma h1AnisoBilin_bdd_sub_right {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H) (u v₁ v₂ : H1Box3 L) :
    h1AnisoBilin L H u (v₁ - v₂) = h1AnisoBilin L H u v₁ - h1AnisoBilin L H u v₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ v₂, h1AnisoBilin_bdd_add_right hL hM hH,
    h1AnisoBilin_bdd_smul_right hL hM hH]
  ring

private lemma h1AnisoBilin_bdd_symm {L M : ℝ} {H : AnisoMatR 3}
    (hH : IsBddSymmPert L M H) (u v : H1Box3 L) :
    h1AnisoBilin L H u v = h1AnisoBilin L H v u :=
  h1AnisoBilin_symm_meas (by filter_upwards [hH.2] with x hx; exact hx.1) u v

private lemma h1AnisoBilin_add_smul_mat {L c_min C_max M t : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hH : IsBddSymmPert L M H) (ht : 6 * M * |t| ≤ c_min) (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => A₀ x + t • H x) u v =
      h1AnisoBilin L A₀ u v + t * h1AnisoBilin L H u v := by
  have hc2 : 0 < c_min / 2 := by positivity
  have hE0 : IsMeasurableAnisoElliptic L (c_min / 2) (C_max + c_min / 2) A₀ :=
    isMeasurableAnisoElliptic_mono (by linarith) (by linarith) hE
  have hEt := isMeasurableAnisoElliptic_add_smul hE hH ht
  have hsub := h1AnisoBilin_sub_mat_meas hL hc2 hEt hE0 u v
  have hsmul : h1AnisoBilin L (fun x => (A₀ x + t • H x) - A₀ x) u v =
      t * h1AnisoBilin L H u v := by
    unfold h1AnisoBilin
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [add_sub_cancel_left, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

private lemma h1GradLp_norm_le_h1 {L : ℝ} (u : H1Box3 L) : ‖h1GradLp L u‖ ≤ ‖u‖ := by
  have hsq : ‖h1GradLp L u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have h1 := h1_norm_sq_eq L u
    unfold h1GradNormSq h1ValNormSq at h1
    linarith [sq_nonneg ‖h1ValLp L u‖]
  nlinarith [norm_nonneg (h1GradLp L u), norm_nonneg u]

/-- **Existence and uniqueness of the Born–Neumann resolvent step on `H¹₀(Q_L)`:**
for any `w ∈ H¹(Q_L)`, there is a unique `z ∈ H¹₀(Q_L)` solving
`∫_{Q_L} (∇z)ᵀ A₀ (∇e) = - ∫_{Q_L} (∇w)ᵀ H (∇e)` for every `e ∈ H¹₀(Q_L)`. -/
theorem exists_unique_bornNeumannStep {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (w : H1Box3 L) :
    ∃! z : H10Box3 L hL, ∀ e ∈ H10Box3 L hL,
      h1AnisoBilin L A₀ z.1 e = -h1AnisoBilin L H w e := by
  have hCpos : 0 < C_max := lt_of_lt_of_le hc (c_min_le_C_max_of_measurable hL hE)
  let B_lin : H10Box3 L hL →ₗ[ℝ] H10Box3 L hL →ₗ[ℝ] ℝ :=
    { toFun := fun u =>
        { toFun := fun v => h1AnisoBilin L A₀ u.1 v.1
          map_add' := fun v₁ v₂ => h1AnisoBilin_add_right_meas hL hc hE u.1 v₁.1 v₂.1
          map_smul' := fun c v => h1AnisoBilin_smul_right_meas hL hc hE c u.1 v.1 }
      map_add' := fun u₁ u₂ => by
        ext v; exact h1AnisoBilin_add_left_meas hL hc hE u₁.1 u₂.1 v.1
      map_smul' := fun c u => by
        ext v; exact h1AnisoBilin_smul_left_meas hL hc hE c u.1 v.1 }
  let B : H10Box3 L hL →L[ℝ] H10Box3 L hL →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂ B_lin C_max fun u v => by
      change |h1AnisoBilin L A₀ u.1 v.1| ≤ C_max * ‖u.1‖ * ‖v.1‖
      have h1 := abs_h1AnisoBilin_le_meas hL hc hE u.1 v.1
      have hgu : Real.sqrt (h1GradNormSq L u.1) ≤ ‖u.1‖ := by
        unfold h1GradNormSq; rw [Real.sqrt_sq (norm_nonneg _)]; exact h1GradLp_norm_le_h1 u.1
      have hgv : Real.sqrt (h1GradNormSq L v.1) ≤ ‖v.1‖ := by
        unfold h1GradNormSq; rw [Real.sqrt_sq (norm_nonneg _)]; exact h1GradLp_norm_le_h1 v.1
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hgu hCpos.le) hgv
        (Real.sqrt_nonneg _) (mul_nonneg hCpos.le (norm_nonneg u.1)))
  let ℓ : StrongDual ℝ (H10Box3 L hL) :=
    LinearMap.mkContinuous
      { toFun := fun v : H10Box3 L hL => -h1AnisoBilin L H w v.1
        map_add' := fun v₁ v₂ => by
          rw [Submodule.coe_add, h1AnisoBilin_bdd_add_right hL hM hH]; ring
        map_smul' := fun c v => by
          simp only [RingHom.id_apply, smul_eq_mul, Submodule.coe_smul]
          rw [h1AnisoBilin_bdd_smul_right hL hM hH]; ring }
      (3 * M * ‖h1GradLp L w‖) fun v => by
        change |-h1AnisoBilin L H w v.1| ≤ 3 * M * ‖h1GradLp L w‖ * ‖v.1‖
        rw [abs_neg]
        exact (abs_h1AnisoBilin_le_bdd hL hM hH w v.1).trans
          (mul_le_mul_of_nonneg_left (h1GradLp_norm_le_h1 v.1) (by positivity))
  let α : ℝ := c_min / (1 + L ^ 2 / 12)
  have hα : 0 < α := div_pos hc (by positivity)
  have hB_bd : ∀ u v : H10Box3 L hL, |B u v| ≤ C_max * ‖u‖ * ‖v‖ := fun u v => by
    change |h1AnisoBilin L A₀ u.1 v.1| ≤ C_max * ‖u.1‖ * ‖v.1‖
    have h1 := abs_h1AnisoBilin_le_meas hL hc hE u.1 v.1
    have hgu : Real.sqrt (h1GradNormSq L u.1) ≤ ‖u.1‖ := by
      unfold h1GradNormSq; rw [Real.sqrt_sq (norm_nonneg _)]; exact h1GradLp_norm_le_h1 u.1
    have hgv : Real.sqrt (h1GradNormSq L v.1) ≤ ‖v.1‖ := by
      unfold h1GradNormSq; rw [Real.sqrt_sq (norm_nonneg _)]; exact h1GradLp_norm_le_h1 v.1
    exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hgu hCpos.le) hgv
      (Real.sqrt_nonneg _) (mul_nonneg hCpos.le (norm_nonneg u.1)))
  have hB_coerc : ∀ u : H10Box3 L hL, α * ‖u‖ ^ 2 ≤ B u u := fun u => by
    change α * ‖u.1‖ ^ 2 ≤ h1AnisoBilin L A₀ u.1 u.1
    have hp := h10_norm_sq_le_grad hL u.2
    have hell := h1AnisoBilin_ge_elliptic_meas hL hc hE u.1
    have hpos : 0 < 1 + L ^ 2 / 12 := by positivity
    have hstep : α * ‖u.1‖ ^ 2 ≤ c_min * h1GradNormSq L u.1 := by
      dsimp only [α]; rw [div_mul_eq_mul_div, div_le_iff₀ hpos]; nlinarith
    exact hstep.trans hell
  obtain ⟨z, hz, hz_uniq⟩ := hilbert_lax_milgram_exists_unique hα hCpos B hB_bd hB_coerc ℓ
  refine ⟨z, fun e he => hz ⟨e, he⟩, fun z' hz' => hz_uniq z' fun v => hz' v.1 v.2⟩

/-- The unique `H¹₀(Q_L)` Born–Neumann resolvent step `S_H(w)` solving
`B_{A₀}(S_H w, e) = -B_H(w, e)` for all `e ∈ H¹₀(Q_L)`. -/
noncomputable def bornNeumannStep {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (w : H1Box3 L) : H10Box3 L hL :=
  (exists_unique_bornNeumannStep hL hc hE hM hH w).choose

theorem bornNeumannStep_spec {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (w : H1Box3 L) {e : H1Box3 L}
    (he : e ∈ H10Box3 L hL) :
    h1AnisoBilin L A₀ (bornNeumannStep hL hc hE hM hH w).1 e = -h1AnisoBilin L H w e :=
  (exists_unique_bornNeumannStep hL hc hE hM hH w).choose_spec.1 e he

theorem norm_grad_bornNeumannStep_le {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (w : H1Box3 L) :
    ‖h1GradLp L (bornNeumannStep hL hc hE hM hH w).1‖ ≤
      (3 * M / c_min) * ‖h1GradLp L w‖ := by
  set z := bornNeumannStep hL hc hE hM hH w
  have hcoerc : c_min * ‖h1GradLp L z.1‖ ^ 2 ≤ h1AnisoBilin L A₀ z.1 z.1 := by
    simpa [h1GradNormSq] using h1AnisoBilin_ge_elliptic_meas hL hc hE z.1
  have heq := bornNeumannStep_spec hL hc hE hM hH w z.2
  have hbd : h1AnisoBilin L A₀ z.1 z.1 ≤ 3 * M * ‖h1GradLp L w‖ * ‖h1GradLp L z.1‖ := by
    rw [heq]
    exact (neg_le_abs _).trans (abs_h1AnisoBilin_le_bdd hL hM hH w z.1)
  have hcomb : c_min * ‖h1GradLp L z.1‖ ^ 2 ≤ 3 * M * ‖h1GradLp L w‖ * ‖h1GradLp L z.1‖ :=
    hcoerc.trans hbd
  by_cases hz0 : ‖h1GradLp L z.1‖ = 0
  · rw [hz0]; positivity
  · have hzpos : 0 < ‖h1GradLp L z.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
    have hmul : c_min * ‖h1GradLp L z.1‖ ≤ 3 * M * ‖h1GradLp L w‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

/-- The `n`-th term `w_n ∈ H¹(Q_L)` in the Born–Neumann expansion of `u_g(A₀ + t H)`:
`w_0 = u_g(A₀)` and `w_{n+1} = S_H(w_n) ∈ H¹₀(Q_L)`. -/
noncomputable def bornNeumannTerm {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g : H1Box3 L) : ℕ → H1Box3 L
  | 0 => weakAnisoDirichletLiftMeas hL hc hE g
  | n + 1 => (bornNeumannStep hL hc hE hM hH (bornNeumannTerm hL hc hE hM hH g n)).1

theorem bornNeumannTerm_succ_mem {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g : H1Box3 L) (n : ℕ) :
    bornNeumannTerm hL hc hE hM hH g (n + 1) ∈ H10Box3 L hL :=
  (bornNeumannStep hL hc hE hM hH (bornNeumannTerm hL hc hE hM hH g n)).2

theorem norm_grad_bornNeumannTerm_le {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g : H1Box3 L) (n : ℕ) :
    ‖h1GradLp L (bornNeumannTerm hL hc hE hM hH g n)‖ ≤
      (3 * M / c_min) ^ n * ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖ := by
  induction n with
  | zero => simp [bornNeumannTerm]
  | succ n ih =>
    calc ‖h1GradLp L (bornNeumannTerm hL hc hE hM hH g (n + 1))‖
        ≤ (3 * M / c_min) * ‖h1GradLp L (bornNeumannTerm hL hc hE hM hH g n)‖ :=
          norm_grad_bornNeumannStep_le hL hc hE hM hH _
      _ ≤ (3 * M / c_min) *
            ((3 * M / c_min) ^ n * ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (3 * M / c_min) ^ (n + 1) *
            ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖ := by
          rw [pow_succ']; ring

/-- Exact scalar Born–Neumann Taylor coefficients `c_n(g, h)` of `t ↦ dtnPairing L (A₀ + t H) g h`:
`c_0 = dtnPairing L A₀ g h`, `c_{n+1} = B_H(u_h(A₀), w_n(g))`. -/
noncomputable def dtnNeumannCoeff {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g h : H1Box3 L) : ℕ → ℝ
  | 0 => dtnPairing L A₀ g h
  | n + 1 => h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
      (bornNeumannTerm hL hc hE hM hH g n)

theorem abs_dtnNeumannCoeff_succ_le {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g h : H1Box3 L) (n : ℕ) :
    |dtnNeumannCoeff hL hc hE hM hH g h (n + 1)| ≤
      3 * M * (3 * M / c_min) ^ n *
        ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
        ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖ := by
  unfold dtnNeumannCoeff
  have h1 := abs_h1AnisoBilin_le_bdd hL hM hH (weakAnisoDirichletLiftMeas hL hc hE h)
    (bornNeumannTerm hL hc hE hM hH g n)
  have h2 := norm_grad_bornNeumannTerm_le hL hc hE hM hH g n
  calc |h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
          (bornNeumannTerm hL hc hE hM hH g n)|
      ≤ 3 * M * ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
          ((3 * M / c_min) ^ n * ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = _ := by ring

private lemma h1AnisoBilin_sum_left_meas {L c_min C_max : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A)
    {ι : Type*} (s : Finset ι) (u : ι → H1Box3 L) (v : H1Box3 L) :
    h1AnisoBilin L A (∑ i ∈ s, u i) v = ∑ i ∈ s, h1AnisoBilin L A (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := h1AnisoBilin_smul_left_meas hL hc hE 0 (0 : H1Box3 L) v
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      h1AnisoBilin_add_left_meas hL hc hE, ih]

private lemma h1AnisoBilin_bdd_sum_left {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H)
    {ι : Type*} (s : Finset ι) (u : ι → H1Box3 L) (v : H1Box3 L) :
    h1AnisoBilin L H (∑ i ∈ s, u i) v = ∑ i ∈ s, h1AnisoBilin L H (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := h1AnisoBilin_bdd_smul_left hL hM hH 0 (0 : H1Box3 L) v
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      h1AnisoBilin_bdd_add_left hL hM hH, ih]

private lemma h1AnisoBilin_bdd_sum_right {L M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    {H : AnisoMatR 3} (hH : IsBddSymmPert L M H)
    {ι : Type*} (s : Finset ι) (u : H1Box3 L) (v : ι → H1Box3 L) :
    h1AnisoBilin L H u (∑ i ∈ s, v i) = ∑ i ∈ s, h1AnisoBilin L H u (v i) := by
  rw [h1AnisoBilin_bdd_symm hH, h1AnisoBilin_bdd_sum_left hL hM hH]
  exact Finset.sum_congr rfl fun i _ => h1AnisoBilin_bdd_symm hH _ _

/-- **Sobolev `H¹(Q_L)` Born–Neumann Remainder Estimate:**
for `6 * M * |t| ≤ c_min`, the `N`-th truncated Born–Neumann series
`U_N(t) = ∑_{k=0}^N t^k w_k` approximates the true weak `(A₀ + t H)`-harmonic lift `u_t`
with geometric gradient error `≤ (6 M / c_min) |t|^{N+1} (3 M / c_min)^N ‖∇u₀‖`. -/
theorem norm_grad_lift_sub_bornNeumannSum_le {L c_min C_max M t : ℝ} (hL : 0 < L)
    (hc : 0 < c_min) {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (ht : 6 * M * |t| ≤ c_min)
    (g : H1Box3 L) (N : ℕ) :
    let hc2 : 0 < c_min / 2 := by positivity
    let hEt := isMeasurableAnisoElliptic_add_smul hE hH ht
    ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc2 hEt g -
      ∑ k ∈ Finset.range (N + 1), t ^ k • bornNeumannTerm hL hc hE hM hH g k)‖ ≤
      (6 * M / c_min) * |t| ^ (N + 1) * (3 * M / c_min) ^ N *
        ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖ := by
  intro hc2 hEt
  set w := bornNeumannTerm hL hc hE hM hH g
  set U : H1Box3 L := ∑ k ∈ Finset.range (N + 1), t ^ k • w k
  set ut : H1Box3 L := weakAnisoDirichletLiftMeas hL hc2 hEt g
  have hU_sub : U - g ∈ H10Box3 L hL := by
    have hsplit : U - g = (w 0 - g) + ∑ k ∈ Finset.range N, t ^ (k + 1) • w (k + 1) := by
      dsimp only [U]
      rw [Finset.sum_range_succ', pow_zero, one_smul]
      abel
    rw [hsplit]
    refine (H10Box3 L hL).add_mem (weakAnisoDirichletLiftMeas_sub_mem hL hc hE g) ?_
    exact (H10Box3 L hL).sum_mem fun k _ =>
      (H10Box3 L hL).smul_mem _ (bornNeumannTerm_succ_mem hL hc hE hM hH g k)
  have hdiff_mem : ut - U ∈ H10Box3 L hL := by
    have hrew : ut - U = (ut - g) - (U - g) := by abel
    rw [hrew]
    exact (H10Box3 L hL).sub_mem (weakAnisoDirichletLiftMeas_sub_mem hL hc2 hEt g) hU_sub
  have htele : ∀ e ∈ H10Box3 L hL,
      h1AnisoBilin L (fun x => A₀ x + t • H x) U e =
        t ^ (N + 1) * h1AnisoBilin L H (w N) e := by
    intro e he
    rw [h1AnisoBilin_add_smul_mat hL hc hE hH ht,
      h1AnisoBilin_sum_left_meas hL hc hE,
      h1AnisoBilin_bdd_sum_left hL hM hH]
    have h1 : ∑ k ∈ Finset.range (N + 1), h1AnisoBilin L A₀ (t ^ k • w k) e =
        ∑ k ∈ Finset.range N, t ^ (k + 1) * h1AnisoBilin L A₀ (w (k + 1)) e := by
      rw [Finset.sum_range_succ', pow_zero, one_smul]
      have hw0 : h1AnisoBilin L A₀ (w 0) e = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc hE g e he
      rw [hw0, add_zero]
      exact Finset.sum_congr rfl fun k _ => h1AnisoBilin_smul_left_meas hL hc hE _ _ _
    have h2 : t * ∑ k ∈ Finset.range (N + 1), h1AnisoBilin L H (t ^ k • w k) e =
        (∑ k ∈ Finset.range N, t ^ (k + 1) * h1AnisoBilin L H (w k) e) +
          t ^ (N + 1) * h1AnisoBilin L H (w N) e := by
      rw [Finset.sum_range_succ, mul_add, Finset.mul_sum,
        h1AnisoBilin_bdd_smul_left hL hM hH]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [h1AnisoBilin_bdd_smul_left hL hM hH, pow_succ']; ring
      · rw [pow_succ']; ring
    rw [h1, h2, ← add_assoc, ← Finset.sum_add_distrib]
    have hzero : ∑ k ∈ Finset.range N,
        (t ^ (k + 1) * h1AnisoBilin L A₀ (w (k + 1)) e +
          t ^ (k + 1) * h1AnisoBilin L H (w k) e) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hspec := bornNeumannStep_spec hL hc hE hM hH (w k) he
      change h1AnisoBilin L A₀ (w (k + 1)) e = -h1AnisoBilin L H (w k) e at hspec
      rw [hspec]; ring
    rw [hzero, zero_add]
  have hres : h1AnisoBilin L (fun x => A₀ x + t • H x) (ut - U) (ut - U) =
      -(t ^ (N + 1) * h1AnisoBilin L H (w N) (ut - U)) := by
    rw [h1AnisoBilin_sub_left_meas hL hc2 hEt,
      weakAnisoDirichletLiftMeas_harmonic hL hc2 hEt g (ut - U) hdiff_mem,
      htele (ut - U) hdiff_mem, zero_sub]
  have hcoerc : (c_min / 2) * ‖h1GradLp L (ut - U)‖ ^ 2 ≤
      h1AnisoBilin L (fun x => A₀ x + t • H x) (ut - U) (ut - U) := by
    simpa [h1GradNormSq] using h1AnisoBilin_ge_elliptic_meas hL hc2 hEt (ut - U)
  have hbd : h1AnisoBilin L (fun x => A₀ x + t • H x) (ut - U) (ut - U) ≤
      3 * M * |t| ^ (N + 1) * ‖h1GradLp L (w N)‖ * ‖h1GradLp L (ut - U)‖ := by
    rw [hres]
    refine (neg_le_abs _).trans ?_
    rw [abs_mul, abs_pow]
    calc |t| ^ (N + 1) * |h1AnisoBilin L H (w N) (ut - U)|
        ≤ |t| ^ (N + 1) * (3 * M * ‖h1GradLp L (w N)‖ * ‖h1GradLp L (ut - U)‖) :=
          mul_le_mul_of_nonneg_left (abs_h1AnisoBilin_le_bdd hL hM hH _ _)
            (pow_nonneg (abs_nonneg _) _)
      _ = _ := by ring
  have hcomb := hcoerc.trans hbd
  have hwn := norm_grad_bornNeumannTerm_le hL hc hE hM hH g N
  by_cases h0 : ‖h1GradLp L (ut - U)‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖h1GradLp L (ut - U)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hlin : (c_min / 2) * ‖h1GradLp L (ut - U)‖ ≤
        3 * M * |t| ^ (N + 1) * ‖h1GradLp L (w N)‖ := by nlinarith
    have hdiv : ‖h1GradLp L (ut - U)‖ ≤ (6 * M / c_min) * |t| ^ (N + 1) * ‖h1GradLp L (w N)‖ := by
      have h1 : ‖h1GradLp L (ut - U)‖ ≤
          (3 * M * |t| ^ (N + 1) * ‖h1GradLp L (w N)‖) / (c_min / 2) := by
        rw [le_div_iff₀ hc2]; linarith
      refine h1.trans (le_of_eq ?_)
      field_simp [hc.ne']; ring
    calc ‖h1GradLp L (ut - U)‖
        ≤ (6 * M / c_min) * |t| ^ (N + 1) *
            ((3 * M / c_min) ^ N * ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖) :=
          hdiv.trans (mul_le_mul_of_nonneg_left hwn (by positivity))
      _ = _ := by ring

/-- **Exact `N`-th Order Born–Neumann Remainder Bound for the Nonlinear Weak `H¹` DtN Map:**
for `6 * M * |t| ≤ c_min`, the `(N + 1)`-th Born–Neumann Taylor polynomial approximates
`dtnPairing L (A₀ + t • H) g h` with explicit geometric error `O((3 M |t| / c_min)^{N+2})`. -/
theorem abs_dtnPairing_sub_bornNeumannSum_le {L c_min C_max M t : ℝ} (hL : 0 < L)
    (hc : 0 < c_min) {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (ht : 6 * M * |t| ≤ c_min)
    (g h : H1Box3 L) (N : ℕ) :
    |dtnPairing L (fun x => A₀ x + t • H x) g h -
      ∑ k ∈ Finset.range (N + 2), dtnNeumannCoeff hL hc hE hM hH g h k * t ^ k| ≤
      (18 * M ^ 2 / c_min) * (3 * M / c_min) ^ N * |t| ^ (N + 2) *
        ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
        ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖ := by
  have hc2 : 0 < c_min / 2 := by positivity
  have hE0 : IsMeasurableAnisoElliptic L (c_min / 2) (C_max + c_min / 2) A₀ :=
    isMeasurableAnisoElliptic_mono (by linarith) (by linarith) hE
  have hEt := isMeasurableAnisoElliptic_add_smul hE hH ht
  set uh := weakAnisoDirichletLiftMeas hL hc hE h
  set ut := weakAnisoDirichletLiftMeas hL hc2 hEt g
  set U := ∑ k ∈ Finset.range (N + 1), t ^ k • bornNeumannTerm hL hc hE hM hH g k
  have hal : dtnPairing L (fun x => A₀ x + t • H x) g h - dtnPairing L A₀ g h =
      t * h1AnisoBilin L H uh ut := by
    rw [dtnPairing_eq hL hc2 hEt, dtnPairing_eq hL hc2 hE0,
      weak_aniso_alessandrini_H1_meas hL hc2 hEt hE0 g h,
      weakAnisoDirichletLiftMeas_const_indep hL hc2 hc hE0 hE h]
    unfold h1AnisoBilin
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [uh, ut]
    simp only [add_sub_cancel_left, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsum_eq : ∑ k ∈ Finset.range (N + 2), dtnNeumannCoeff hL hc hE hM hH g h k * t ^ k =
      dtnPairing L A₀ g h + t * h1AnisoBilin L H uh U := by
    rw [Finset.sum_range_succ', pow_zero, mul_one, dtnNeumannCoeff, add_comm]
    congr 1
    dsimp only [U]
    rw [h1AnisoBilin_bdd_sum_right hL hM hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [h1AnisoBilin_bdd_smul_right hL hM hH, dtnNeumannCoeff, pow_succ']
    ring
  have hdiff : dtnPairing L (fun x => A₀ x + t • H x) g h -
      ∑ k ∈ Finset.range (N + 2), dtnNeumannCoeff hL hc hE hM hH g h k * t ^ k =
      t * h1AnisoBilin L H uh (ut - U) := by
    rw [hsum_eq, h1AnisoBilin_bdd_sub_right hL hM hH]
    linarith [hal]
  rw [hdiff, abs_mul]
  have h1 := abs_h1AnisoBilin_le_bdd hL hM hH uh (ut - U)
  have h2 := norm_grad_lift_sub_bornNeumannSum_le hL hc hE hM hH ht g N
  calc |t| * |h1AnisoBilin L H uh (ut - U)|
      ≤ |t| * (3 * M * ‖h1GradLp L uh‖ *
          ((6 * M / c_min) * |t| ^ (N + 1) * (3 * M / c_min) ^ N *
            ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (abs_nonneg t)
    _ = (18 * M ^ 2 / c_min) * (3 * M / c_min) ^ N * (|t| * |t| ^ (N + 1)) *
          ‖h1GradLp L uh‖ * ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖ := by ring
    _ = _ := by rw [← pow_succ']

/-- **Exact Convergence of the Born–Neumann Power Series for the Weak `H¹` Anisotropic DtN Map:**
for every `t` with `6 * M * |t| ≤ c_min`,
`dtnPairing L (A₀ + t • H) g h = ∑'_{n=0}^∞ dtnNeumannCoeff n g h * t ^ n`. -/
theorem dtnPairing_hasSum_neumann {L c_min C_max M t : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (ht : 6 * M * |t| ≤ c_min)
    (g h : H1Box3 L) :
    HasSum (fun n : ℕ => dtnNeumannCoeff hL hc hE hM hH g h n * t ^ n)
      (dtnPairing L (fun x => A₀ x + t • H x) g h) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hq : 3 * M * |t| / c_min ≤ 1 / 2 := by
      rw [div_le_iff₀ hc]; linarith
    have hq_nn : 0 ≤ 3 * M * |t| / c_min := by positivity
    set C0 : ℝ := (18 * M ^ 2 / c_min) * |t| ^ 2 *
      ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
      ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖
    have htail : Tendsto (fun N : ℕ => C0 * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C0
    have hshift : Tendsto
        (fun N : ℕ => ‖(∑ k ∈ Finset.range (N + 2),
          dtnNeumannCoeff hL hc hE hM hH g h k * t ^ k) -
          dtnPairing L (fun x => A₀ x + t • H x) g h‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) htail
      rw [Real.norm_eq_abs, abs_sub_comm]
      refine (abs_dtnPairing_sub_bornNeumannSum_le hL hc hE hM hH ht g h N).trans ?_
      have hpow : (3 * M / c_min) ^ N * |t| ^ (N + 2) =
          |t| ^ 2 * (3 * M * |t| / c_min) ^ N := by
        rw [pow_add, mul_div_right_comm, mul_pow]; ring
      have hle_half : (3 * M * |t| / c_min) ^ N ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_left₀ hq_nn hq N
      calc (18 * M ^ 2 / c_min) * (3 * M / c_min) ^ N * |t| ^ (N + 2) *
            ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
            ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖
          = C0 * (3 * M * |t| / c_min) ^ N := by
            dsimp only [C0]; rw [mul_assoc (18 * M ^ 2 / c_min), hpow]; ring
        _ ≤ C0 * (1 / 2 : ℝ) ^ N :=
            mul_le_mul_of_nonneg_left hle_half (by dsimp only [C0]; positivity)
    exact (tendsto_add_atTop_iff_nat 2).mp hshift
  · refine (summable_nat_add_iff 1).mp ?_
    set C1 : ℝ := 3 * M * |t| *
      ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
      ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C1)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have hq : 3 * M * |t| / c_min ≤ 1 / 2 := by rw [div_le_iff₀ hc]; linarith
    have h1 := abs_dtnNeumannCoeff_succ_le hL hc hE hM hH g h n
    calc |dtnNeumannCoeff hL hc hE hM hH g h (n + 1)| * |t| ^ (n + 1)
        ≤ (3 * M * (3 * M / c_min) ^ n *
            ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
            ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖) * |t| ^ (n + 1) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg (abs_nonneg _) _)
      _ = C1 * (3 * M * |t| / c_min) ^ n := by
          dsimp only [C1]; rw [pow_succ', mul_div_right_comm, mul_pow]; ring
      _ ≤ C1 * (1 / 2 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n)
            (by dsimp only [C1]; positivity)

/-- **Real-Analyticity (`HasFPowerSeriesAt`) of the Nonlinear Weak `H¹(Q_L)` Anisotropic DtN Map:**
along every bounded measurable symmetric perturbation `H`, the nonlinear map
`t ↦ dtnPairing L (A₀ + t • H) g h` has the explicit Born–Neumann formal power series at `t = 0`
with strictly positive convergence radius `≥ c_min / (6 * (M + 1))`. -/
theorem hasFPowerSeriesAt_dtnPairing {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g h : H1Box3 L) :
    HasFPowerSeriesAt (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g h)
      (FormalMultilinearSeries.ofScalars ℝ (dtnNeumannCoeff hL hc hE hM hH g h)) 0 := by
  set c := dtnNeumannCoeff hL hc hE hM hH g h
  let r : NNReal := ⟨c_min / (6 * (M + 1)), by positivity⟩
  have hr_val : (r : ℝ) = c_min / (6 * (M + 1)) := rfl
  have hr_pos : (0 : ℝ) < (r : ℝ) := by rw [hr_val]; positivity
  have hr_bound : 6 * M * (r : ℝ) ≤ c_min := by
    rw [hr_val]
    have hden : 0 < 6 * (M + 1) := by positivity
    rw [mul_div_assoc', div_le_iff₀ hden]; nlinarith
  have hsum_r : Summable
      (fun n : ℕ => ‖FormalMultilinearSeries.ofScalars ℝ c n‖ * (r : ℝ) ^ n) := by
    have hsn : Summable (fun n : ℕ => ‖c n * (r : ℝ) ^ n‖) := by
      refine (summable_nat_add_iff 1).mp ?_
      set C1 : ℝ := 3 * M * (r : ℝ) *
        ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
        ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C1)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hr_pos]
      have hq : 3 * M * (r : ℝ) / c_min ≤ 1 / 2 := by rw [div_le_iff₀ hc]; linarith
      have h1 := abs_dtnNeumannCoeff_succ_le hL hc hE hM hH g h n
      calc |c (n + 1)| * (r : ℝ) ^ (n + 1)
          ≤ (3 * M * (3 * M / c_min) ^ n *
              ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE h)‖ *
              ‖h1GradLp L (weakAnisoDirichletLiftMeas hL hc hE g)‖) * (r : ℝ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_pos.le _)
        _ = C1 * (3 * M * (r : ℝ) / c_min) ^ n := by
            dsimp only [C1]; rw [pow_succ', mul_div_right_comm, mul_pow]; ring
        _ ≤ C1 * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq n)
              (by dsimp only [C1]; positivity)
    refine hsn.congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Real.norm_of_nonneg hr_pos.le]
  have hRadius : (r : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ c).radius :=
    (FormalMultilinearSeries.ofScalars ℝ c).le_radius_of_summable (r := r) hsum_r
  have hp := (FormalMultilinearSeries.ofScalars ℝ c).hasFPowerSeriesOnBall
    (lt_of_lt_of_le (ENNReal.coe_pos.mpr (by exact_mod_cast hr_pos)) hRadius)
  refine hp.hasFPowerSeriesAt.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have ht_bd : 6 * M * |t| ≤ c_min :=
    (mul_le_mul_of_nonneg_left ht.le (by positivity)).trans hr_bound
  change FormalMultilinearSeries.ofScalarsSum c t =
    dtnPairing L (fun x => A₀ x + t • H x) g h
  simpa only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul] using
    (dtnPairing_hasSum_neumann hL hc hE hM hH ht_bd g h).tsum_eq

/-- Real-analyticity (`AnalyticAt ℝ ... 0`) of the nonlinear weak `H¹(Q_L)` anisotropic DtN map. -/
theorem analyticAt_dtnPairing {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g h : H1Box3 L) :
    AnalyticAt ℝ (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g h) 0 :=
  ⟨FormalMultilinearSeries.ofScalars ℝ (dtnNeumannCoeff hL hc hE hM hH g h),
    hasFPowerSeriesAt_dtnPairing hL hc hE hM hH g h⟩

/-- **Exact `k`-th Order Fréchet Derivative of the Nonlinear Weak `H¹` Anisotropic DtN Map:**
for every `k : ℕ`,
`d^k/dt^k |_{t=0} ⟨Λ_{A₀ + t H} g, h⟩ = k! · dtnNeumannCoeff k g h`. -/
theorem iteratedDeriv_dtnPairing_zero {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g h : H1Box3 L) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g h) 0 =
      (Nat.factorial k : ℝ) * dtnNeumannCoeff hL hc hE hM hH g h k := by
  obtain ⟨r, hr⟩ := hasFPowerSeriesAt_dtnPairing hL hc hE hM hH g h
  have hfs := hr.factorial_smul (1 : ℝ) k
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfs
  rw [← hfs, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul]

/-- **Exact 2nd-Order Fréchet Derivative of the Nonlinear Weak `H¹` Anisotropic DtN Map:**
`d²/dt² |_{t=0} ⟨Λ_{A₀ + t H} g, h⟩ = -2 · B_{A₀}(S_H u_h, S_H u_g)`. -/
theorem secondDeriv_dtnPairing_eq {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g h : H1Box3 L) :
    iteratedDeriv 2 (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g h) 0 =
      -2 * h1AnisoBilin L A₀
        (bornNeumannStep hL hc hE hM hH (weakAnisoDirichletLiftMeas hL hc hE h)).1
        (bornNeumannStep hL hc hE hM hH (weakAnisoDirichletLiftMeas hL hc hE g)).1 := by
  rw [iteratedDeriv_dtnPairing_zero hL hc hE hM hH g h 2]
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hc2 : dtnNeumannCoeff hL hc hE hM hH g h 2 =
      h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE h)
        (bornNeumannStep hL hc hE hM hH (weakAnisoDirichletLiftMeas hL hc hE g)).1 := rfl
  rw [hfac, hc2]
  have hspec := bornNeumannStep_spec hL hc hE hM hH (weakAnisoDirichletLiftMeas hL hc hE h)
    (bornNeumannStep hL hc hE hM hH (weakAnisoDirichletLiftMeas hL hc hE g)).2
  linarith

/-- **Concavity of the Nonlinear Weak `H¹` Anisotropic DtN Quadratic Form:**
for every `g ∈ H¹(Q_L)` and every bounded measurable symmetric perturbation `H`,
`d²/dt² |_{t=0} ⟨Λ_{A₀ + t H} g, g⟩ ≤ 0`, with equality iff `B_H(u_g, e) = 0` for all `e ∈ H¹₀`. -/
theorem secondDeriv_dtnPairing_diag_nonpos {L c_min C_max M : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g : H1Box3 L) :
    iteratedDeriv 2 (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g g) 0 ≤ 0 := by
  rw [secondDeriv_dtnPairing_eq hL hc hE hM hH g g]
  have hge := h1AnisoBilin_ge_elliptic_meas hL hc hE
    (bornNeumannStep hL hc hE hM hH (weakAnisoDirichletLiftMeas hL hc hE g)).1
  have hnn : 0 ≤ h1GradNormSq L
      (bornNeumannStep hL hc hE hM hH (weakAnisoDirichletLiftMeas hL hc hE g)).1 := by
    unfold h1GradNormSq; exact sq_nonneg _
  nlinarith

theorem secondDeriv_dtnPairing_diag_eq_zero_iff {L c_min C_max M : ℝ} (hL : 0 < L)
    (hc : 0 < c_min) {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c_min C_max A₀)
    (hM : 0 ≤ M) (hH : IsBddSymmPert L M H) (g : H1Box3 L) :
    iteratedDeriv 2 (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g g) 0 = 0 ↔
      ∀ e ∈ H10Box3 L hL, h1AnisoBilin L H (weakAnisoDirichletLiftMeas hL hc hE g) e = 0 := by
  rw [secondDeriv_dtnPairing_eq hL hc hE hM hH g g]
  set z := bornNeumannStep hL hc hE hM hH (weakAnisoDirichletLiftMeas hL hc hE g)
  constructor
  · intro h0 e he
    have hB0 : h1AnisoBilin L A₀ z.1 z.1 = 0 := by linarith
    have hge : c_min * ‖h1GradLp L z.1‖ ^ 2 ≤ 0 := by
      have := h1AnisoBilin_ge_elliptic_meas hL hc hE z.1
      unfold h1GradNormSq at this; linarith
    have hgz0 : ‖h1GradLp L z.1‖ = 0 := by
      have : ‖h1GradLp L z.1‖ ^ 2 ≤ 0 := by nlinarith
      nlinarith [norm_nonneg (h1GradLp L z.1), sq_nonneg ‖h1GradLp L z.1‖]
    have hspec := bornNeumannStep_spec hL hc hE hM hH
      (weakAnisoDirichletLiftMeas hL hc hE g) he
    have hle := abs_h1AnisoBilin_le_meas hL hc hE z.1 e
    unfold h1GradNormSq at hle
    rw [hgz0, sq, mul_zero, Real.sqrt_zero, mul_zero, zero_mul] at hle
    have hAz0 : h1AnisoBilin L A₀ z.1 e = 0 := abs_nonpos_iff.mp hle
    linarith
  · intro hzero
    have hz0 : z = 0 := (exists_unique_bornNeumannStep hL hc hE hM hH
      (weakAnisoDirichletLiftMeas hL hc hE g)).unique
      (fun e he => bornNeumannStep_spec hL hc hE hM hH _ he)
      (fun e he => by
        rw [hzero e he, neg_zero]
        have h0 := h1AnisoBilin_smul_left_meas hL hc hE 0 (0 : H1Box3 L) e
        simpa using h0)
    have hz1 : z.1 = 0 := congrArg Subtype.val hz0
    rw [hz1]
    have h0 := h1AnisoBilin_smul_left_meas hL hc hE 0 (0 : H1Box3 L) (0 : H1Box3 L)
    simp only [zero_smul, zero_mul] at h0
    rw [h0]; ring

end RealAnalyticBornNeumann

/-! ## Section 2: Global `C^∞` Box Diffeomorphism Group & Order-`N` Boundary-Normal Coordinates -/

section GlobalBoxDiffeoGroup

/-- A global `C^∞` diffeomorphism `(Φ, Ψ)` of `ℝ³` that preserves the cube `Q_L`, fixes all six
faces of `∂Q_L` pointwise, has strictly positive Jacobian determinant everywhere, and equals the
identity outside a closed ball. -/
structure IsGlobalBoxDiffeo (L : ℝ) (Φ Ψ : R3 → R3) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) Φ
  smooth_inv : ContDiff ℝ (⊤ : ℕ∞) Ψ
  left_inv : ∀ x, Ψ (Φ x) = x
  right_inv : ∀ x, Φ (Ψ x) = x
  mem_iff : ∀ x, Φ x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L
  fix_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
    Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y
  det_pos : ∀ x, 0 < (fderiv ℝ Φ x).det
  eq_id_off : ∃ R : ℝ, ∀ x, x ∉ Metric.closedBall (0 : R3) R → Φ x = x

/-- Tartar pushforward `Φ_* A` with inverse `Ψ = Φ⁻¹`. -/
noncomputable def boxDiffeoPush (Φ Ψ : R3 → R3) (A : AnisoMatR 3) : AnisoMatR 3 :=
  pushforwardAniso Ψ (fun z => clmToMat (fderiv ℝ Φ z)) A

private lemma clmToMat_comp (L₂ L₁ : R3 →L[ℝ] R3) :
    clmToMat (L₂.comp L₁) = clmToMat L₂ * clmToMat L₁ := by
  ext i j
  simp only [clmToMat, ContinuousLinearMap.comp_apply, Matrix.mul_apply]
  have hdec : L₁ (EuclideanSpace.single j (1 : ℝ)) =
      ∑ k : Fin 3, (L₁ (EuclideanSpace.single j 1) k) • EuclideanSpace.single k (1 : ℝ) := by
    ext m
    fin_cases m <;>
      simp [Fin.sum_univ_three, EuclideanSpace.single]
  conv_lhs => rw [hdec, map_sum]
  simp only [Fin.sum_univ_three, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma clmToMat_id : clmToMat (ContinuousLinearMap.id ℝ R3) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clmToMat, EuclideanSpace.single]

theorem IsGlobalBoxDiffeo.refl (L : ℝ) : IsGlobalBoxDiffeo L id id where
  smooth := contDiff_id
  smooth_inv := contDiff_id
  left_inv _ := rfl
  right_inv _ := rfl
  mem_iff _ := Iff.rfl
  fix_bdry _ _ _ := ⟨rfl, rfl⟩
  det_pos x := by
    rw [fderiv_id, ← clmToMat_det_eq, clmToMat_id, Matrix.det_one]
    exact zero_lt_one
  eq_id_off := ⟨0, fun _ _ => rfl⟩

theorem IsGlobalBoxDiffeo.symm {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ) :
    IsGlobalBoxDiffeo L Ψ Φ where
  smooth := h.smooth_inv
  smooth_inv := h.smooth
  left_inv := h.right_inv
  right_inv := h.left_inv
  mem_iff x := by
    have h1 := h.mem_iff (Ψ x)
    rw [h.right_inv] at h1
    exact h1.symm
  fix_bdry j y hy := by
    obtain ⟨h1, h2⟩ := h.fix_bdry j y hy
    exact ⟨by conv_lhs => rw [← h1, h.left_inv], by conv_lhs => rw [← h2, h.left_inv]⟩
  det_pos x := by
    have hd1 : DifferentiableAt ℝ Φ (Ψ x) := h.smooth.differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ Ψ x := h.smooth_inv.differentiable (by simp) _
    have hcomp : (fderiv ℝ Φ (Ψ x)).comp (fderiv ℝ Ψ x) = ContinuousLinearMap.id ℝ R3 := by
      rw [← fderiv_comp x hd1 hd2]
      have hid : Φ ∘ Ψ = id := funext h.right_inv
      rw [hid, fderiv_id]
    have hdet : (fderiv ℝ Φ (Ψ x)).det * (fderiv ℝ Ψ x).det = 1 := by
      rw [← clmToMat_det_eq, ← clmToMat_det_eq, ← Matrix.det_mul, ← clmToMat_comp, hcomp,
        clmToMat_id, Matrix.det_one]
    have hp := h.det_pos (Ψ x)
    nlinarith
  eq_id_off := by
    obtain ⟨R, hR⟩ := h.eq_id_off
    refine ⟨R, fun x hx => ?_⟩
    have h1 := hR x hx
    conv_lhs => rw [← h1, h.left_inv]

theorem IsGlobalBoxDiffeo.comp {L : ℝ} {Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3}
    (h₂ : IsGlobalBoxDiffeo L Φ₂ Ψ₂) (h₁ : IsGlobalBoxDiffeo L Φ₁ Ψ₁) :
    IsGlobalBoxDiffeo L (Φ₂ ∘ Φ₁) (Ψ₁ ∘ Ψ₂) where
  smooth := h₂.smooth.comp h₁.smooth
  smooth_inv := h₁.smooth_inv.comp h₂.smooth_inv
  left_inv x := by simp [Function.comp, h₂.left_inv, h₁.left_inv]
  right_inv x := by simp [Function.comp, h₁.right_inv, h₂.right_inv]
  mem_iff x := (h₂.mem_iff (Φ₁ x)).trans (h₁.mem_iff x)
  fix_bdry j y hy := by
    obtain ⟨a1, a2⟩ := h₁.fix_bdry j y hy
    obtain ⟨b1, b2⟩ := h₂.fix_bdry j y hy
    exact ⟨by simp [Function.comp, a1, b1], by simp [Function.comp, a2, b2]⟩
  det_pos x := by
    have hd1 : DifferentiableAt ℝ Φ₁ x := h₁.smooth.differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ Φ₂ (Φ₁ x) := h₂.smooth.differentiable (by simp) _
    rw [fderiv_comp x hd2 hd1, ← clmToMat_det_eq, clmToMat_comp, Matrix.det_mul,
      clmToMat_det_eq, clmToMat_det_eq]
    exact mul_pos (h₂.det_pos (Φ₁ x)) (h₁.det_pos x)
  eq_id_off := by
    obtain ⟨R₁, hR₁⟩ := h₁.eq_id_off
    obtain ⟨R₂, hR₂⟩ := h₂.eq_id_off
    refine ⟨max R₁ R₂, fun x hx => ?_⟩
    have hx1 : x ∉ Metric.closedBall (0 : R3) R₁ := fun h =>
      hx (Metric.closedBall_subset_closedBall (le_max_left R₁ R₂) h)
    have hx2 : x ∉ Metric.closedBall (0 : R3) R₂ := fun h =>
      hx (Metric.closedBall_subset_closedBall (le_max_right R₁ R₂) h)
    simp [Function.comp, hR₁ x hx1, hR₂ x hx2]

theorem IsGlobalBoxDiffeo.iterate {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ)
    (m : ℕ) : IsGlobalBoxDiffeo L (Φ^[m]) (Ψ^[m]) := by
  induction m with
  | zero => exact IsGlobalBoxDiffeo.refl L
  | succ m ih =>
    rw [Function.iterate_succ' Φ m, Function.iterate_succ Ψ m]
    exact h.comp ih

theorem boxDiffeoPush_comp {L : ℝ} {Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3}
    (h₂ : IsGlobalBoxDiffeo L Φ₂ Ψ₂) (h₁ : IsGlobalBoxDiffeo L Φ₁ Ψ₁) (A : AnisoMatR 3) :
    boxDiffeoPush (Φ₂ ∘ Φ₁) (Ψ₁ ∘ Ψ₂) A =
      boxDiffeoPush Φ₂ Ψ₂ (boxDiffeoPush Φ₁ Ψ₁ A) := by
  funext y
  unfold boxDiffeoPush pushforwardAniso pushforwardMatAt
  have hd1 : DifferentiableAt ℝ Φ₁ (Ψ₁ (Ψ₂ y)) := h₁.smooth.differentiable (by simp) _
  have hd2 : DifferentiableAt ℝ Φ₂ (Φ₁ (Ψ₁ (Ψ₂ y))) := h₂.smooth.differentiable (by simp) _
  simp only [Function.comp_apply]
  rw [fderiv_comp (Ψ₁ (Ψ₂ y)) hd2 hd1, clmToMat_comp, h₁.right_inv (Ψ₂ y)]
  set J₂ := clmToMat (fderiv ℝ Φ₂ (Ψ₂ y))
  set J₁ := clmToMat (fderiv ℝ Φ₁ (Ψ₁ (Ψ₂ y)))
  rw [Matrix.det_mul, abs_mul, mul_inv, Matrix.transpose_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  simp only [Matrix.mul_assoc]

theorem boxDiffeoPush_refl (A : AnisoMatR 3) : boxDiffeoPush id id A = A := by
  funext y
  unfold boxDiffeoPush pushforwardAniso pushforwardMatAt
  simp [fderiv_id, clmToMat_id]

theorem contDiff_coord3 (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : R3 => x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_boxJac {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ)
    (i j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun z => clmToMat (fderiv ℝ Φ z) i j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := h.smooth.fderiv_right (by simp)
  exact (contDiff_coord3 i).comp (h1.clm_apply contDiff_const)

private lemma boxJac_det_pos {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ) (z : R3) :
    0 < (clmToMat (fderiv ℝ Φ z)).det := by
  rw [clmToMat_det_eq]; exact h.det_pos z

private lemma contDiff_boxJac_det_inv {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => |(clmToMat (fderiv ℝ Φ z)).det|⁻¹) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z => (clmToMat (fderiv ℝ Φ z)).det) := by
    simp only [Matrix.det_fin_three]
    have hj := contDiff_boxJac h
    exact (((((((hj 0 0).mul (hj 1 1)).mul (hj 2 2)).sub (((hj 0 0).mul (hj 1 2)).mul (hj 2 1))).sub
      (((hj 0 1).mul (hj 1 0)).mul (hj 2 2))).add (((hj 0 1).mul (hj 1 2)).mul (hj 2 0))).add
      (((hj 0 2).mul (hj 1 0)).mul (hj 2 1))).sub (((hj 0 2).mul (hj 1 1)).mul (hj 2 0))
  have h2 : (fun z => |(clmToMat (fderiv ℝ Φ z)).det|⁻¹) =
      fun z => ((clmToMat (fderiv ℝ Φ z)).det)⁻¹ := by
    funext z; rw [abs_of_pos (boxJac_det_pos h z)]
  rw [h2]
  exact h1.inv fun z => (boxJac_det_pos h z).ne'

private lemma pushforwardMatAt_apply3 (J M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    pushforwardMatAt J M i j =
      ∑ k : Fin 3, ∑ l : Fin 3, (|J.det|⁻¹ * J i l * J j k) * M l k := by
  simp only [pushforwardMatAt, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem contDiff_boxDiffeoPush {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (i j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun x => boxDiffeoPush Φ Ψ A x i j) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      fun z => pushforwardMatAt (clmToMat (fderiv ℝ Φ z)) (A z) i j := by
    simp only [pushforwardMatAt_apply3]
    exact ContDiff.sum fun k _ => ContDiff.sum fun l _ =>
      (((contDiff_boxJac_det_inv h).mul (contDiff_boxJac h i l)).mul
        (contDiff_boxJac h j k)).mul (hA l k)
  exact h1.comp h.smooth_inv

theorem continuous_boxDiffeoPush {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (i j : Fin 3) :
    Continuous (fun x => boxDiffeoPush Φ Ψ A x i j) := by
  have h1 : Continuous fun z => pushforwardMatAt (clmToMat (fderiv ℝ Φ z)) (A z) i j := by
    simp only [pushforwardMatAt_apply3]
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      ((((contDiff_boxJac_det_inv h).mul (contDiff_boxJac h i l)).mul
        (contDiff_boxJac h j k)).continuous).mul (hA l k)
  exact h1.comp h.smooth_inv.continuous

private lemma quad_pushforwardMatAt3 (J M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    dotProduct v ((pushforwardMatAt J M).mulVec v) =
      |J.det|⁻¹ * dotProduct (Jᵀ.mulVec v) (M.mulVec (Jᵀ.mulVec v)) := by
  unfold pushforwardMatAt
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

theorem exists_isAnisoElliptic_boxDiffeoPush {L c C : ℝ} (hc : 0 < c)
    {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) :
    ∃ c' C' : ℝ, 0 < c' ∧ IsAnisoElliptic c' C' A ∧
      IsAnisoElliptic c' C' (boxDiffeoPush Φ Ψ A) := by
  obtain ⟨R, hR⟩ := h.eq_id_off
  have hfderiv_off : ∀ z, z ∉ Metric.closedBall (0 : R3) R →
      clmToMat (fderiv ℝ Φ z) = 1 := fun z hz => by
    have hev : Φ =ᶠ[𝓝 z] id := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
      exact hR y hy
    rw [hev.fderiv_eq, fderiv_id, clmToMat_id]
  let q : R3 × R3 → ℝ := fun w => |(clmToMat (fderiv ℝ Φ w.1)).det|⁻¹ *
    ∑ i, ((clmToMat (fderiv ℝ Φ w.1))ᵀ.mulVec w.2.ofLp) i ^ 2
  have hqc : Continuous q := by
    have h1 := (contDiff_boxJac_det_inv h).continuous
    have h2 := fun i j => (contDiff_boxJac h i j).continuous
    refine (h1.comp continuous_fst).mul (continuous_finsetSum _ fun i _ => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact (continuous_finsetSum _ fun j _ => ((h2 j i).comp continuous_fst).mul
      (((contDiff_coord3 j (n := 0)).continuous).comp continuous_snd)).pow 2
  have hS0 : IsCompact (Metric.closedBall (0 : R3) R ×ˢ Metric.sphere (0 : R3) 1) :=
    (isCompact_closedBall (0 : R3) R).prod (isCompact_sphere _ _)
  have hpos : ∀ w ∈ Metric.closedBall (0 : R3) R ×ˢ Metric.sphere (0 : R3) 1, 0 < q w := by
    rintro ⟨z, v⟩ ⟨_, hv⟩
    have hd := boxJac_det_pos h z
    refine mul_pos (inv_pos.mpr (abs_pos.mpr hd.ne')) ?_
    have hne : (clmToMat (fderiv ℝ Φ z))ᵀ.mulVec v.ofLp ≠ 0 := by
      intro h0
      have h1 := Matrix.eq_zero_of_mulVec_eq_zero
        (by rw [Matrix.det_transpose]; exact hd.ne') h0
      have h2 : v = 0 := by ext i; simpa using congrFun h1 i
      simp [h2] at hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
      simpa using sq_pos_of_ne_zero hi⟩
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧
      ∀ w ∈ Metric.closedBall (0 : R3) R ×ˢ Metric.sphere (0 : R3) 1, m ≤ q w := by
    rcases (Metric.closedBall (0 : R3) R ×ˢ Metric.sphere (0 : R3) 1).eq_empty_or_nonempty with
      he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨w, hw, hmin⟩ := hS0.exists_isMinOn hne hqc.continuousOn
      exact ⟨q w, hpos w hw, fun y hy => hmin hy⟩
  obtain ⟨M, hM⟩ := hS0.exists_bound_of_continuousOn hqc.continuousOn
  set m' := min m 1
  set M' := max M 1
  have hm' : 0 < m' := lt_min hm0 one_pos
  have hm'1 : m' ≤ 1 := min_le_right _ _
  have hM'1 : 1 ≤ M' := le_max_right _ _
  have hb : ∀ (z : R3) (v : Fin 3 → ℝ),
      m' * ∑ i, v i ^ 2 ≤ |(clmToMat (fderiv ℝ Φ z)).det|⁻¹ *
        ∑ i, ((clmToMat (fderiv ℝ Φ z))ᵀ.mulVec v) i ^ 2 ∧
      |(clmToMat (fderiv ℝ Φ z)).det|⁻¹ *
        ∑ i, ((clmToMat (fderiv ℝ Φ z))ᵀ.mulVec v) i ^ 2 ≤ M' * ∑ i, v i ^ 2 := fun z v => by
    by_cases hz : z ∈ Metric.closedBall (0 : R3) R
    · set u : R3 := WithLp.toLp 2 v
      by_cases hu : u = 0
      · have hv : v = 0 := by simpa [u] using hu
        simp [hv, Matrix.mulVec_zero]
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hnsq : ‖u‖ ^ 2 = ∑ i, v i ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
      have hmem : (z, ‖u‖⁻¹ • u) ∈ Metric.closedBall (0 : R3) R ×ˢ Metric.sphere (0 : R3) 1 := by
        refine ⟨hz, ?_⟩; simp [norm_smul, inv_mul_cancel₀ hn.ne']
      have hscale : q (z, ‖u‖⁻¹ • u) * ‖u‖ ^ 2 = |(clmToMat (fderiv ℝ Φ z)).det|⁻¹ *
          ∑ i, ((clmToMat (fderiv ℝ Φ z))ᵀ.mulVec v) i ^ 2 := by
        have h1 : (‖u‖⁻¹ • u).ofLp = ‖u‖⁻¹ • v := rfl
        simp only [q, h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        field_simp
      rw [← hscale, ← hnsq]
      refine ⟨mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (hm _ hmem)) (sq_nonneg _),
        mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
      exact ((le_abs_self _).trans (hM _ hmem)).trans (le_max_left _ _)
    · have h0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      simp only [hfderiv_off z hz, Matrix.det_one, abs_one, inv_one, Matrix.transpose_one,
        Matrix.one_mulVec, one_mul]
      exact ⟨mul_le_of_le_one_left h0 hm'1, le_mul_of_one_le_left h0 hM'1⟩
  have hC : 0 < C := by
    have h0 := (hE 0).2 ![1, 0, 0]
    have h1 := h0.1.trans h0.2
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    linarith
  refine ⟨c * m', C * M', mul_pos hc hm',
    isAnisoElliptic_mono (mul_le_of_le_one_right hc.le hm'1)
      (le_mul_of_one_le_right hC.le hM'1) hE, fun y => ⟨?_, fun v => ?_⟩⟩
  · have h1 := (hE (Ψ y)).1
    unfold boxDiffeoPush pushforwardAniso pushforwardMatAt
    refine Matrix.IsSymm.smul ?_ _
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      h1.eq, Matrix.mul_assoc]
  · unfold boxDiffeoPush pushforwardAniso
    rw [quad_pushforwardMatAt3]
    set J := clmToMat (fderiv ℝ Φ (Ψ y))
    have hJ : 0 ≤ |J.det|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    obtain ⟨h1, h2⟩ := (hE (Ψ y)).2 (Jᵀ.mulVec v)
    obtain ⟨h3, h4⟩ := hb (Ψ y) v
    constructor
    · calc c * m' * ∑ i, v i ^ 2 = c * (m' * ∑ i, v i ^ 2) := by ring
        _ ≤ c * (|J.det|⁻¹ * ∑ i, (Jᵀ.mulVec v) i ^ 2) := mul_le_mul_of_nonneg_left h3 hc.le
        _ = |J.det|⁻¹ * (c * ∑ i, (Jᵀ.mulVec v) i ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 hJ
    · calc _ ≤ |J.det|⁻¹ * (C * ∑ i, (Jᵀ.mulVec v) i ^ 2) := mul_le_mul_of_nonneg_left h2 hJ
        _ = C * (|J.det|⁻¹ * ∑ i, (Jᵀ.mulVec v) i ^ 2) := by ring
        _ ≤ C * (M' * ∑ i, v i ^ 2) := mul_le_mul_of_nonneg_left h4 hC.le
        _ = _ := by ring

/-- Weak `H¹(Q_L)` DtN invariance under any global `C^∞` boundary-fixing box diffeomorphism. -/
theorem hasEqualWeakH1AnisoDtN_boxDiffeoPush {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    (hE' : IsAnisoElliptic c C (boxDiffeoPush Φ Ψ A)) :
    HasEqualWeakH1AnisoDtN hL hc (continuous_boxDiffeoPush h hA) hA hE' hE := by
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  refine hasEqualWeakH1AnisoDtN_pushforward hL hc hA hE (h.smooth.of_le h2)
    (h.smooth_inv.of_le h2) ?_ (fun x _ y _ hxy => by rw [← h.left_inv x, hxy, h.left_inv])
    (fun x _ => h.left_inv x) (fun x _ => h.right_inv x) (fun x _ => (h.det_pos x).ne')
    h.fix_bdry (h.symm.fix_bdry) rfl (continuous_boxDiffeoPush h hA) hE'
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (h.mem_iff x).mpr hx
  · intro hy; exact ⟨Ψ y, (h.mem_iff _).mp (by rwa [h.right_inv]), h.right_inv y⟩

/-- **Exact Polynomial Adjugate Pullback Identity:**
for any global `C^∞` box diffeomorphism `(Φ, Ψ)` and any 3D conductivity `A`,
`(Φ_* A)(y).adjugate = (DΨ(y))ᵀ * (A (Ψ y)).adjugate * (DΨ(y))`! -/
theorem adjugate_boxDiffeoPush {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ)
    (A : AnisoMatR 3) (y : R3) :
    (boxDiffeoPush Φ Ψ A y).adjugate =
      (clmToMat (fderiv ℝ Ψ y))ᵀ * (A (Ψ y)).adjugate * clmToMat (fderiv ℝ Ψ y) := by
  set J := clmToMat (fderiv ℝ Φ (Ψ y))
  set K := clmToMat (fderiv ℝ Ψ y)
  have hdet_pos : 0 < J.det := boxJac_det_pos h (Ψ y)
  have hJK : J * K = 1 := by
    have hd1 : DifferentiableAt ℝ Φ (Ψ y) := h.smooth.differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ Ψ y := h.smooth_inv.differentiable (by simp) _
    rw [← clmToMat_comp, ← fderiv_comp y hd1 hd2]
    have hid : Φ ∘ Ψ = id := funext h.right_inv
    rw [hid, fderiv_id, clmToMat_id]
  have hadjJ : J.adjugate = J.det • K := by
    have h1 : J.adjugate = J.adjugate * (J * K) := by rw [hJK, Matrix.mul_one]
    rw [h1, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hadjJT : Jᵀ.adjugate = J.det • Kᵀ := by
    rw [← Matrix.adjugate_transpose, hadjJ, Matrix.transpose_smul]
  unfold boxDiffeoPush pushforwardAniso pushforwardMatAt
  rw [abs_of_pos hdet_pos, Matrix.adjugate_smul, Fintype.card_fin]
  simp only [Nat.reduceSub]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadjJT, hadjJ,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul, Matrix.mul_assoc]
  have hcancel : (J.det⁻¹) ^ 2 * J.det * J.det = 1 := by
    have hne : J.det ≠ 0 := hdet_pos.ne'
    field_simp [hne]
  rw [hcancel, one_smul]

/-! ### Taylor Vanishing Bridge (`O(|τ|^{N+1})` ↔ `∀ k ≤ N, iteratedDeriv k f 0 = 0`) -/

/-- If a smooth function `f : ℝ → ℝ` satisfies `|f τ| ≤ C * |τ| ^ (N + 1)` near `0`, then
`iteratedDeriv k f 0 = 0` for EVERY `0 ≤ k ≤ N`. -/
theorem iteratedDeriv_eq_zero_of_abs_le_mul_pow {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {N : ℕ} {r C : ℝ} (hr : 0 < r) (_hC : 0 ≤ C)
    (hbd : ∀ τ : ℝ, |τ| ≤ r → |f τ| ≤ C * |τ| ^ (N + 1)) :
    ∀ k ≤ N, iteratedDeriv k f 0 = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hcomp : Continuous (iteratedDeriv (k + 1) f) :=
      hf.continuous_iteratedDeriv (k + 1) (by simp)
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
      hcomp.continuousOn
    set M' := max M 0
    have hM' : ∀ τ : ℝ, |τ| ≤ r → |iteratedDeriv (k + 1) f τ| ≤ M' := fun τ hτ => by
      have hmem : τ ∈ Set.Icc (-r) r := abs_le.mp hτ
      exact (by simpa [Real.norm_eq_abs] using hM τ hmem : |_| ≤ M).trans (le_max_left _ _)
    have hterm : ∀ h : ℝ, 0 < h → h ≤ r →
        |((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0| ≤
          (C * r ^ (N - k) + M' / (Nat.factorial k : ℝ)) * h ^ (k + 1) := by
      intro h hh hhr
      have ht := taylor1D_abs_bound hf k (h := h) (M := M')
        (fun τ hτ => hM' τ (hτ.trans (by rwa [abs_of_pos hh])))
      have hsum_eq : ∑ j ∈ Finset.range (k + 1),
          ((Nat.factorial j : ℝ)⁻¹ * h ^ j) * iteratedDeriv j f 0 =
          ((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0 := by
        rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
          have hjk : j < k := Finset.mem_range.mp hj
          rw [ih j hjk (by omega), mul_zero], zero_add]
      rw [hsum_eq, abs_of_pos hh] at ht
      have hfh : |f h| ≤ C * h ^ (N + 1) := by
        simpa [abs_of_pos hh] using hbd h (by rwa [abs_of_pos hh])
      have hpow_le : h ^ (N + 1) ≤ r ^ (N - k) * h ^ (k + 1) := by
        have hexp : N + 1 = (N - k) + (k + 1) := by omega
        rw [hexp, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hhr (N - k)) (pow_nonneg hh.le _)
      have htri : |((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0| ≤
          |f h| + |f h - ((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0| := by
        have := abs_sub (f h) (f h - ((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0)
        simpa using this
      calc |((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0|
          ≤ C * (r ^ (N - k) * h ^ (k + 1)) + M' * h ^ (k + 1) / (Nat.factorial k : ℝ) := by
            linarith [mul_le_mul_of_nonneg_left hpow_le _hC]
        _ = (C * r ^ (N - k) + M' / (Nat.factorial k : ℝ)) * h ^ (k + 1) := by ring
    set K := C * r ^ (N - k) + M' / (Nat.factorial k : ℝ)
    have hK_nn : 0 ≤ K := by dsimp [K, M']; positivity
    have ha_le : ∀ h : ℝ, 0 < h → h ≤ r →
        |(Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0| ≤ K * h := by
      intro h hh hhr
      have h1 := hterm h hh hhr
      have hrew : ((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k f 0 =
          ((Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0) * h ^ k := by ring
      rw [hrew, abs_mul, abs_of_pos (pow_pos hh k), pow_succ] at h1
      have hpk : 0 < h ^ k := pow_pos hh k
      nlinarith
    have ha0 : |(Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0| = 0 := by
      by_contra hne
      have hpos : 0 < |(Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0| :=
        lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      set h0 := min r (|(Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0| / (2 * (K + 1)))
      have hh0 : 0 < h0 := lt_min hr (by positivity)
      have hle := ha_le h0 hh0 (min_le_left _ _)
      have h2 : K * h0 ≤ (K + 1) * (|(Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0| /
          (2 * (K + 1))) :=
        mul_le_mul (le_add_of_nonneg_right zero_le_one) (min_le_right _ _) hh0.le (by positivity)
      have h3 : (K + 1) * (|(Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0| / (2 * (K + 1))) =
          |(Nat.factorial k : ℝ)⁻¹ * iteratedDeriv k f 0| / 2 := by
        have hd : (K + 1 : ℝ) ≠ 0 := by positivity
        field_simp [hd]
      linarith
    have hmul0 := abs_eq_zero.mp ha0
    exact (mul_eq_zero.mp hmul0).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))

/-- Converse Taylor vanishing bound: if `∀ k ≤ N, iteratedDeriv k f 0 = 0`, then
`|f τ| ≤ C * |τ| ^ (N + 1)` on `|τ| ≤ r`. -/
theorem exists_abs_le_mul_pow_of_iteratedDeriv_zero {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {N : ℕ} (hvan : ∀ k ≤ N, iteratedDeriv k f 0 = 0) {r : ℝ} (_hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |τ| ≤ r → |f τ| ≤ C * |τ| ^ (N + 1) := by
  have hcomp : Continuous (iteratedDeriv (N + 1) f) :=
    hf.continuous_iteratedDeriv (N + 1) (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    hcomp.continuousOn
  set M' := max M 0
  refine ⟨M' / (Nat.factorial N : ℝ), by dsimp [M']; positivity, fun τ hτ => ?_⟩
  have ht := taylor1D_abs_bound hf N (h := τ) (M := M') fun u hu => by
    have hu_r : |u| ≤ r := hu.trans hτ
    exact (by simpa [Real.norm_eq_abs] using hM u (abs_le.mp hu_r) : |_| ≤ M).trans
      (le_max_left _ _)
  have hsum : ∑ k ∈ Finset.range (N + 1),
      ((Nat.factorial k : ℝ)⁻¹ * τ ^ k) * iteratedDeriv k f 0 = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [hvan k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_zero]
  rw [hsum, sub_zero] at ht
  exact ht.trans (le_of_eq (by ring))

/-! ### Universal Small-Perturbation Global Box Diffeomorphism Builder -/

private lemma det_one_add_pos_of_entry_le {E : Matrix (Fin 3) (Fin 3) ℝ}
    (hE : ∀ i j : Fin 3, |E i j| ≤ 1 / 12) :
    0 < (1 + E).det := by
  rw [Matrix.det_fin_three]
  have h00 := abs_le.mp (hE 0 0)
  have h11 := abs_le.mp (hE 1 1)
  have h22 := abs_le.mp (hE 2 2)
  have h01 := abs_le.mp (hE 0 1)
  have h10 := abs_le.mp (hE 1 0)
  have h02 := abs_le.mp (hE 0 2)
  have h20 := abs_le.mp (hE 2 0)
  have h12 := abs_le.mp (hE 1 2)
  have h21 := abs_le.mp (hE 2 1)
  simp only [Matrix.add_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, zero_add]
  have hd01 : (11 / 12 : ℝ) * (11 / 12) ≤ (1 + E 0 0) * (1 + E 1 1) := by nlinarith
  have hd : (11 / 12 : ℝ) * (11 / 12) * (11 / 12) ≤
      (1 + E 0 0) * (1 + E 1 1) * (1 + E 2 2) := by nlinarith
  have hb : ∀ a b c : ℝ, |a| ≤ 13 / 12 → |b| ≤ 1 / 12 → |c| ≤ 1 / 12 →
      |a * b * c| ≤ (13 / 12) * (1 / 12) * (1 / 12) := fun a b c ha hb' hc => by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul ha hb' (abs_nonneg _) (by norm_num)) hc
      (abs_nonneg _) (by norm_num)
  have t1 := (abs_le.mp (hb (1 + E 0 0) (E 1 2) (E 2 1)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (hE 1 2) (hE 2 1))).2
  have t2 := (abs_le.mp (hb (1 + E 2 2) (E 0 1) (E 1 0)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (hE 0 1) (hE 1 0))).2
  have t3 := (abs_le.mp (hb (1 + E 1 1) (E 0 2) (E 2 0)
    (abs_le.mpr ⟨by linarith, by linarith⟩) (hE 0 2) (hE 2 0))).2
  have t4 := (abs_le.mp (hb (E 0 1) (E 1 2) (E 2 0)
    ((hE 0 1).trans (by norm_num)) (hE 1 2) (hE 2 0))).1
  have t5 := (abs_le.mp (hb (E 0 2) (E 1 0) (E 2 1)
    ((hE 0 2).trans (by norm_num)) (hE 1 0) (hE 2 1))).1
  have e2 : E 0 1 * E 1 0 * (1 + E 2 2) = (1 + E 2 2) * E 0 1 * E 1 0 := by ring
  have e3 : E 0 2 * (1 + E 1 1) * E 2 0 = (1 + E 1 1) * E 0 2 * E 2 0 := by ring
  linarith

/-- **Universal Small-Perturbation Global Box Diffeomorphism Builder:**
any `C^∞` perturbation `F : ℝ³ → ℝ³` with `‖fderiv ℝ F x‖ ≤ 1 / 12` globally, compact support,
vanishing on `∂Q_L`, and `x + F x ∈ Q_L ↔ x ∈ Q_L`, makes `Ψ(x) = x + F(x)` a global `C^∞`
boundary-fixing diffeomorphism of `Q_L` with global `C^∞` inverse `Φ` satisfying
`IsGlobalBoxDiffeo L Φ Ψ`. -/
theorem globalBoxDiffeo_of_fderiv_le {L : ℝ} {F : R3 → R3} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hFd : ∀ x : R3, ‖fderiv ℝ F x‖ ≤ 1 / 12)
    (hmem : ∀ x : R3, x + F x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L)
    (hfix : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      F (boxPoint b3 j (L / 2) y) = 0 ∧ F (boxPoint b3 j (-L / 2) y) = 0)
    (hsupp : ∃ R : ℝ, ∀ x, x ∉ Metric.closedBall (0 : R3) R → F x = 0) :
    ∃ Φ : R3 → R3, IsGlobalBoxDiffeo L Φ (fun x => x + F x) := by
  set Ψ : R3 → R3 := fun x => x + F x
  have hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ := contDiff_id.add hF
  have hLip : ∀ x y : R3, ‖F y - F x‖ ≤ (1 / 12 : ℝ) * ‖y - x‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hF.differentiable (by simp) z) (fun z _ => hFd z)
      (Set.mem_univ x) (Set.mem_univ y)
  have hinj : Function.Injective Ψ := fun x y hxy => by
    have hsub : y - x = F x - F y := by
      rw [sub_eq_sub_iff_add_eq_add]
      have h1 : x + F x = y + F y := hxy
      rw [add_comm x (F x)] at h1
      exact h1.symm
    have hle : ‖y - x‖ ≤ (1 / 12 : ℝ) * ‖y - x‖ := by
      calc ‖y - x‖ = ‖F x - F y‖ := by rw [hsub]
        _ = ‖F y - F x‖ := norm_sub_rev _ _
        _ ≤ (1 / 12 : ℝ) * ‖y - x‖ := hLip x y
    have h0 : ‖y - x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  have hsurj : Function.Surjective Ψ := fun y => by
    let T : R3 → R3 := fun x => y - F x
    have hT : ContractingWith (1 / 12 : NNReal) T := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      have hdiff : T a - T b = F b - F a := by dsimp [T]; abel
      rw [dist_eq_norm, hdiff, dist_eq_norm]
      calc ‖F b - F a‖ ≤ (1 / 12 : ℝ) * ‖b - a‖ := hLip a b
        _ = ((1 / 12 : NNReal) : ℝ) * ‖a - b‖ := by rw [norm_sub_rev]; norm_num
    set x := hT.fixedPoint T
    refine ⟨x, ?_⟩
    have hfp : y - F x = x := hT.fixedPoint_isFixedPt
    dsimp only [Ψ]
    nth_rewrite 1 [← hfp]; abel
  have hdet : ∀ x : R3, 0 < (fderiv ℝ Ψ x).det := fun x => by
    rw [← clmToMat_det_eq]
    have hfd : fderiv ℝ Ψ x = ContinuousLinearMap.id ℝ R3 + fderiv ℝ F x :=
      ((hasFDerivAt_id x).add (hF.differentiable (by simp) x).hasFDerivAt).fderiv
    have hmat : clmToMat (fderiv ℝ Ψ x) = 1 + clmToMat (fderiv ℝ F x) := by
      ext i j
      rw [hfd, clmToMat, Matrix.add_apply, add_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply]
      congr 1
      fin_cases i <;> fin_cases j <;>
        simp [EuclideanSpace.single]
    rw [hmat]
    refine det_one_add_pos_of_entry_le fun i j => ?_
    have h1 : |clmToMat (fderiv ℝ F x) i j| ≤ ‖fderiv ℝ F x (EuclideanSpace.single j 1)‖ := by
      simpa [clmToMat, Real.norm_eq_abs] using
        PiLp.norm_apply_le (fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))) i
    have h2 : ‖fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖fderiv ℝ F x‖ * 1 := by
      have hsn : ‖(EuclideanSpace.single j (1 : ℝ) : R3)‖ = 1 := by simp
      simpa [hsn] using (fderiv ℝ F x).le_opNorm (EuclideanSpace.single j (1 : ℝ))
    linarith [hFd x]
  let Ψ' : R3 → R3 ≃L[ℝ] R3 := fun x =>
    ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero (fderiv ℝ Ψ x) (hdet x).ne'
  have hΨ' : ∀ x, HasStrictFDerivAt Ψ (Ψ' x : R3 →L[ℝ] R3) x := fun x => by
    have h1 : HasStrictFDerivAt Ψ (fderiv ℝ Ψ x) x :=
      (hΨ.contDiffAt (x := x)).hasStrictFDerivAt_fderiv (by simp)
    simpa only [Ψ', ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using h1
  let e : R3 ≃ₜ R3 := (Equiv.ofBijective Ψ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    hΨ.continuous (isOpenMap_of_hasStrictFDerivAt_equiv hΨ')
  have hΨ_diffeo : IsGlobalBoxDiffeo L Ψ e.symm :=
    { smooth := hΨ
      smooth_inv := e.contDiff_symm (fun x => (hΨ' x).hasFDerivAt) hΨ
      left_inv := e.symm_apply_apply
      right_inv := e.apply_symm_apply
      mem_iff := hmem
      fix_bdry := fun j y hy => by
        obtain ⟨h1, h2⟩ := hfix j y hy
        exact ⟨by simp [Ψ, h1], by simp [Ψ, h2]⟩
      det_pos := hdet
      eq_id_off := by
        obtain ⟨R, hR⟩ := hsupp
        exact ⟨R, fun x hx => by simp [Ψ, hR x hx]⟩ }
  exact ⟨e.symm, hΨ_diffeo.symm⟩

end GlobalBoxDiffeoGroup

/-! ### Order-`N` Boundary-Normal Coordinates (`IsOrderNBdryNormalGauge`) -/

section OrderNBdryNormalCoordinates

/-- Order-`N` boundary-normal gauge on `B(x₀, δ) × {-L/2}`: the metric `g(x) = (A x).adjugate`
satisfies `∂_z^k g_{02} = ∂_z^k g_{12} = 0` and `∂_z^k (g_{22} - 1) = 0` for all `0 ≤ k ≤ N`
and all `x' ∈ B(x₀, δ)`. By `isOrderNBdryNormalGauge_entries`, for symmetric uniformly elliptic
smooth `A` this is equivalent to `∂_z^k A_{02} = ∂_z^k A_{12} = 0` and
`∂_z^k (A_{00} A_{11} - A_{01}² - 1) = 0` for all `0 ≤ k ≤ N`. -/
def IsOrderNBdryNormalGauge (L : ℝ) (x₀ : R2) (δ : ℝ) (N : ℕ) (A : AnisoMatR 3) : Prop :=
  ∀ x' ∈ Metric.ball x₀ δ, ∀ k ≤ N,
    iterDirDerivR 2 k (fun x => (A x).adjugate 0 2) (pt3 x' (-L / 2)) = 0 ∧
    iterDirDerivR 2 k (fun x => (A x).adjugate 1 2) (pt3 x' (-L / 2)) = 0 ∧
    iterDirDerivR 2 k (fun x => (A x).adjugate 2 2 - 1) (pt3 x' (-L / 2)) = 0

private lemma contDiff_adjugate3 {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j)) (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (A x).adjugate i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact ((hA 1 1).mul (hA 2 2)).sub ((hA 1 2).mul (hA 2 1))
  · exact ((hA 0 1).mul (hA 2 2)).neg.add ((hA 0 2).mul (hA 2 1))
  · exact ((hA 0 1).mul (hA 1 2)).sub ((hA 0 2).mul (hA 1 1))
  · exact ((hA 1 0).mul (hA 2 2)).neg.add ((hA 1 2).mul (hA 2 0))
  · exact ((hA 0 0).mul (hA 2 2)).sub ((hA 0 2).mul (hA 2 0))
  · exact ((hA 0 0).mul (hA 1 2)).neg.add ((hA 0 2).mul (hA 1 0))
  · exact ((hA 1 0).mul (hA 2 1)).sub ((hA 1 1).mul (hA 2 0))
  · exact ((hA 0 0).mul (hA 2 1)).neg.add ((hA 0 1).mul (hA 2 0))
  · exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))

private lemma elliptic_symm3 {c C : ℝ} {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A)
    (x : R3) (i j : Fin 3) : A x j i = A x i j := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun (hE x).1 i) j

private lemma elliptic_diag_ge {c C : ℝ} {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A)
    (x : R3) (i : Fin 3) : c ≤ A x i i := by
  have h := ((hE x).2 (fun k => if k = i then 1 else 0)).1
  have hsum : (∑ k : Fin 3, (if k = i then (1 : ℝ) else 0) ^ 2) = 1 := by simp
  have hdot : dotProduct (fun k => if k = i then (1 : ℝ) else 0)
      ((A x).mulVec (fun k => if k = i then (1 : ℝ) else 0)) = A x i i := by
    simp [dotProduct, Matrix.mulVec]
  rw [hsum, hdot, mul_one] at h; exact h

private lemma elliptic_tanDet_ge {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) (x : R3) :
    c ^ 2 ≤ A x 0 0 * A x 1 1 - A x 0 1 ^ 2 := by
  have h00 : c ≤ A x 0 0 := elliptic_diag_ge hE x 0
  have h00_pos : 0 < A x 0 0 := hc.trans_le h00
  have h10 : A x 1 0 = A x 0 1 := elliptic_symm3 hE x 0 1
  have h := ((hE x).2 ![A x 0 1, -A x 0 0, 0]).1
  have hdot : dotProduct ![A x 0 1, -A x 0 0, 0] ((A x).mulVec ![A x 0 1, -A x 0 0, 0]) =
      A x 0 0 * (A x 0 0 * A x 1 1 - A x 0 1 ^ 2) := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10]; ring
  have hsum : (∑ k : Fin 3, (![A x 0 1, -A x 0 0, 0] : Fin 3 → ℝ) k ^ 2) =
      A x 0 1 ^ 2 + A x 0 0 ^ 2 := by
    simp [Fin.sum_univ_three]
  rw [hdot, hsum] at h
  have hge : c * A x 0 0 ^ 2 ≤ A x 0 0 * (A x 0 0 * A x 1 1 - A x 0 1 ^ 2) := by
    nlinarith [sq_nonneg (A x 0 1)]
  have h1 : c * A x 0 0 ≤ A x 0 0 * A x 1 1 - A x 0 1 ^ 2 := by
    nlinarith [hge, h00_pos]
  nlinarith [h1, h00, hc]

private lemma elliptic_det_pos {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) (x : R3) : 0 < (A x).det := by
  have h22_adj : (A x).adjugate 2 2 = A x 0 0 * A x 1 1 - A x 0 1 ^ 2 := by
    have h10 : A x 1 0 = A x 0 1 := elliptic_symm3 hE x 0 1
    simp [Matrix.adjugate_fin_three, h10]; ring
  have hv2_pos : 0 < (A x).adjugate 2 2 := by
    rw [h22_adj]; exact (pow_pos hc 2).trans_le (elliptic_tanDet_ge hc hE x)
  let v : Fin 3 → ℝ := fun i => (A x).adjugate i 2
  have hmul : (A x).mulVec v = fun i => if i = 2 then (A x).det else 0 := by
    funext i
    have h1 := congrFun (congrFun (Matrix.mul_adjugate (A x)) i) 2
    simpa [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
      using h1
  have h := ((hE x).2 v).1
  have hdot : dotProduct v ((A x).mulVec v) = v 2 * (A x).det := by
    simp [dotProduct, hmul]
  have hsum : v 2 ^ 2 ≤ ∑ i : Fin 3, v i ^ 2 :=
    Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ 2)
  rw [hdot] at h
  have hv2 : 0 < v 2 := hv2_pos
  have hc_v2 : 0 < v 2 * (A x).det :=
    lt_of_lt_of_le (by positivity) ((mul_le_mul_of_nonneg_left hsum hc.le).trans h)
  exact pos_of_mul_pos_right hc_v2 hv2.le

private lemma contDiff_det3 {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => (A x).det) := by
  simp only [Matrix.det_fin_three]
  exact (((((((hA 0 0).mul (hA 1 1)).mul (hA 2 2)).sub (((hA 0 0).mul (hA 1 2)).mul (hA 2 1))).sub
    (((hA 0 1).mul (hA 1 0)).mul (hA 2 2))).add (((hA 0 1).mul (hA 1 2)).mul (hA 2 0))).add
    (((hA 0 2).mul (hA 1 0)).mul (hA 2 1))).sub (((hA 0 2).mul (hA 1 1)).mul (hA 2 0))

/-- Order-`N` boundary-normal gauge on `A.adjugate` implies order-`N` vanishing of the mixed
entries `A₀₂, A₁₂, A₂₀, A₂₁` and `A₀₀ A₁₁ - A₀₁² - 1` on `B(x₀, δ) × {-L/2}`. -/
theorem isOrderNBdryNormalGauge_entries {L c C δ : ℝ} {x₀ : R2} {N : ℕ} {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (hBNG : IsOrderNBdryNormalGauge L x₀ δ N A) :
    ∀ x' ∈ Metric.ball x₀ δ, ∀ k ≤ N,
      iterDirDerivR 2 k (fun x => A x 0 2) (pt3 x' (-L / 2)) = 0 ∧
      iterDirDerivR 2 k (fun x => A x 1 2) (pt3 x' (-L / 2)) = 0 ∧
      iterDirDerivR 2 k (fun x => A x 2 0) (pt3 x' (-L / 2)) = 0 ∧
      iterDirDerivR 2 k (fun x => A x 2 1) (pt3 x' (-L / 2)) = 0 ∧
      iterDirDerivR 2 k (fun x => A x 0 0 * A x 1 1 - A x 0 1 ^ 2 - 1) (pt3 x' (-L / 2)) = 0 := by
  intro x' hx'
  set p := pt3 x' (-L / 2)
  let φ : ℝ → R3 := fun τ => p + τ • b3 2
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_eq : ∀ {F : R3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) F → ∀ k : ℕ,
      iterDirDerivR 2 k F p = iteratedDeriv k (fun τ => F (φ τ)) 0 := fun hF k => by
    simpa [φ] using (iteratedDeriv_comp_line 2 k hF p 0).symm
  have h22_eq : (fun x : R3 => A x 0 0 * A x 1 1 - A x 0 1 ^ 2 - 1) =
      fun x => (A x).adjugate 2 2 - 1 := funext fun x => by
    have h10 := elliptic_symm3 hE x 0 1
    simp [Matrix.adjugate_fin_three, h10]; ring
  have hg02_van : ∀ k ≤ N, iteratedDeriv k (fun τ => (A (φ τ)).adjugate 0 2) 0 = 0 := fun k hk => by
    rw [← hline_eq (contDiff_adjugate3 hA 0 2) k]; exact (hBNG x' hx' k hk).1
  have hg12_van : ∀ k ≤ N, iteratedDeriv k (fun τ => (A (φ τ)).adjugate 1 2) 0 = 0 := fun k hk => by
    rw [← hline_eq (contDiff_adjugate3 hA 1 2) k]; exact (hBNG x' hx' k hk).2.1
  have hg22_0 : (A (φ 0)).adjugate 2 2 = 1 := by
    have h0 := (hBNG x' hx' 0 (Nat.zero_le N)).2.2
    simp only [iterDirDerivR, φ, zero_smul, add_zero] at h0 ⊢; linarith
  have hcont22 : Continuous (fun τ => (A (φ τ)).adjugate 2 2) :=
    ((contDiff_adjugate3 hA 2 2).comp hφ).continuous
  obtain ⟨r₁, hr₁, hr₁_ge⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ τ : ℝ, |τ| ≤ r₁ →
      (1 / 2 : ℝ) ≤ (A (φ τ)).adjugate 2 2 := by
    have hmem : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 ((A (φ 0)).adjugate 2 2) :=
      isOpen_Ioi.mem_nhds (by rw [hg22_0]; norm_num)
    obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.mp (hcont22.continuousAt.preimage_mem_nhds hmem)
    exact ⟨r₁ / 2, by positivity, fun τ hτ => le_of_lt (hball (by
      simpa [Metric.mem_ball, Real.dist_eq] using lt_of_le_of_lt hτ (by linarith)))⟩
  obtain ⟨C0, hC0_nn, hC0⟩ := exists_abs_le_mul_pow_of_iteratedDeriv_zero
    ((contDiff_adjugate3 hA 0 2).comp hφ) hg02_van hr₁
  obtain ⟨C1, hC1_nn, hC1⟩ := exists_abs_le_mul_pow_of_iteratedDeriv_zero
    ((contDiff_adjugate3 hA 1 2).comp hφ) hg12_van hr₁
  have hbd_A : ∀ α : Fin 2, ∃ M : ℝ, 0 ≤ M ∧ ∀ τ : ℝ, |τ| ≤ r₁ →
      |A (φ τ) α.castSucc 0| ≤ M ∧ |A (φ τ) α.castSucc 1| ≤ M := fun α => by
    obtain ⟨m0, hm0⟩ := (isCompact_Icc (a := -r₁) (b := r₁)).exists_bound_of_continuousOn
      (((hA α.castSucc 0).comp hφ).continuous.continuousOn)
    obtain ⟨m1, hm1⟩ := (isCompact_Icc (a := -r₁) (b := r₁)).exists_bound_of_continuousOn
      (((hA α.castSucc 1).comp hφ).continuous.continuousOn)
    exact ⟨max (max m0 m1) 0, le_max_right _ _, fun τ hτ =>
      ⟨(by simpa [Real.norm_eq_abs] using hm0 τ (abs_le.mp hτ) : |_| ≤ m0).trans
        ((le_max_left _ _).trans (le_max_left _ _)),
      (by simpa [Real.norm_eq_abs] using hm1 τ (abs_le.mp hτ) : |_| ≤ m1).trans
        ((le_max_right _ _).trans (le_max_left _ _))⟩⟩
  have hα_van : ∀ α : Fin 2, ∀ k ≤ N,
      iterDirDerivR 2 k (fun x => A x α.castSucc 2) p = 0 := fun α => by
    obtain ⟨M, hM_nn, hM⟩ := hbd_A α
    have hvan := iteratedDeriv_eq_zero_of_abs_le_mul_pow ((hA α.castSucc 2).comp hφ) hr₁
      (by positivity : 0 ≤ 2 * M * (C0 + C1)) (fun τ hτ => by
        have hmul := congrFun (congrFun (Matrix.mul_adjugate (A (φ τ))) α.castSucc) 2
        have hne : α.castSucc ≠ (2 : Fin 3) := by fin_cases α <;> decide
        simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, Matrix.one_apply,
          hne, ↓reduceIte, smul_zero] at hmul
        have h22 := hr₁_ge τ hτ
        have hEq : A (φ τ) α.castSucc 2 * (A (φ τ)).adjugate 2 2 =
            -(A (φ τ) α.castSucc 0 * (A (φ τ)).adjugate 0 2 +
              A (φ τ) α.castSucc 1 * (A (φ τ)).adjugate 1 2) := by linarith
        have habs : |A (φ τ) α.castSucc 2| * (1 / 2) ≤
            M * (C0 * |τ| ^ (N + 1)) + M * (C1 * |τ| ^ (N + 1)) := by
          have h1 : |A (φ τ) α.castSucc 2| * (1 / 2) ≤
              |A (φ τ) α.castSucc 2| * (A (φ τ)).adjugate 2 2 :=
            mul_le_mul_of_nonneg_left h22 (abs_nonneg _)
          have h22_pos : 0 < (A (φ τ)).adjugate 2 2 := by linarith
          have h2 : |A (φ τ) α.castSucc 2| * (A (φ τ)).adjugate 2 2 =
              |A (φ τ) α.castSucc 2 * (A (φ τ)).adjugate 2 2| := by
            rw [abs_mul, abs_of_pos h22_pos]
          rw [h2, hEq, abs_neg] at h1
          have h3 : |A (φ τ) α.castSucc 0 * (A (φ τ)).adjugate 0 2| ≤
              M * (C0 * |τ| ^ (N + 1)) := by
            rw [abs_mul]
            exact mul_le_mul (hM τ hτ).1 (hC0 τ hτ) (abs_nonneg _) hM_nn
          have h4 : |A (φ τ) α.castSucc 1 * (A (φ τ)).adjugate 1 2| ≤
              M * (C1 * |τ| ^ (N + 1)) := by
            rw [abs_mul]
            exact mul_le_mul (hM τ hτ).2 (hC1 τ hτ) (abs_nonneg _) hM_nn
          exact h1.trans ((abs_add_le _ _).trans (add_le_add h3 h4))
        have hrhs : M * (C0 * |τ| ^ (N + 1)) + M * (C1 * |τ| ^ (N + 1)) =
            (1 / 2) * (2 * M * (C0 + C1) * |τ| ^ (N + 1)) := by ring
        rw [hrhs] at habs
        change |A (φ τ) α.castSucc 2| ≤ 2 * M * (C0 + C1) * |τ| ^ (N + 1)
        linarith)
    intro k hk
    rw [hline_eq (hA α.castSucc 2) k]
    exact hvan k hk
  intro k hk
  have h20 : (fun x : R3 => A x 2 0) = fun x => A x 0 2 := funext fun x => elliptic_symm3 hE x 0 2
  have h21 : (fun x : R3 => A x 2 1) = fun x => A x 1 2 := funext fun x => elliptic_symm3 hE x 1 2
  refine ⟨hα_van 0 k hk, hα_van 1 k hk, ?_, ?_, ?_⟩
  · rw [h20]; exact hα_van 0 k hk
  · rw [h21]; exact hα_van 1 k hk
  · rw [h22_eq]; exact (hBNG x' hx' k hk).2.2

private lemma inner_b3_eq (j : Fin 3) (x : R3) : ⟪b3 j, x⟫ = x j := by
  simpa [b3] using EuclideanSpace.inner_single_left j (1 : ℝ) x

private lemma norm_proj2_sub_ge_coord (α : Fin 2) (x : R3) (x₀ : R2) :
    |x α.castSucc - x₀ α| ≤ ‖proj2 x - x₀‖ := by
  have h := PiLp.norm_apply_le (proj2 x - x₀) α
  fin_cases α <;> simpa [proj2, e2, Real.norm_eq_abs] using h

private lemma norm_R3_le_proj2_add_z (x : R3) (x₀ : R2) (L : ℝ) :
    ‖x‖ ≤ ‖proj2 x - x₀‖ + ‖x₀‖ + |x 2 + L / 2| + |L / 2| := by
  have hx : x = ((x 0 • b3 0 + x 1 • b3 1) + x 2 • b3 2) := by
    ext i; fin_cases i <;> simp [b3]
  have hxy : ‖x 0 • b3 0 + x 1 • b3 1‖ = ‖proj2 x‖ := by
    have hsq : ‖x 0 • b3 0 + x 1 • b3 1‖ ^ 2 = ‖proj2 x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Fin.sum_univ_two, b3, proj2, e2]
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  have h1 : ‖x‖ ≤ ‖proj2 x‖ + |x 2| := by
    conv_lhs => rw [hx]
    refine (norm_add_le _ _).trans ?_
    rw [hxy, norm_smul, b3.norm_eq_one 2, mul_one, Real.norm_eq_abs]
  have h2 : ‖proj2 x‖ ≤ ‖proj2 x - x₀‖ + ‖x₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (proj2 x - x₀) x₀
  have h3 : |x 2| ≤ |x 2 + L / 2| + |L / 2| := by
    have : x 2 = (x 2 + L / 2) - L / 2 := by ring
    conv_lhs => rw [this]
    exact abs_sub _ _
  linarith

/-- Unified local-patch wrapper around `globalBoxDiffeo_of_fderiv_le`: any smooth perturbation `F`
supported on `‖proj2 x - x₀‖ < δ₁` and `|x 2 + L/2| < r_z ≤ L/3`, vanishing at `x 2 = -L/2`, with
small horizontal displacement, `|F x 2| ≤ (1/2) |x 2 + L/2|`, and `‖DF‖ ≤ 1/12`, produces a global
`C^∞` boundary-fixing box diffeomorphism `(Φ, x ↦ x + F x)`. -/
private lemma globalBoxDiffeo_of_patch_pert {L δ δ₁ r_z : ℝ} {x₀ : R2}
    (hL : 0 < L) (_hδ : 0 < δ) (_hδ1 : δ < δ₁)
    (hδ1_0 : |x₀ 0| + δ₁ < L / 2) (hδ1_1 : |x₀ 1| + δ₁ < L / 2)
    (hrz : 0 < r_z) (hrzL : r_z ≤ L / 3)
    {F : R3 → R3} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hsupp_xy : ∀ x : R3, δ₁ ≤ ‖proj2 x - x₀‖ → F x = 0)
    (hsupp_z : ∀ x : R3, r_z ≤ |x 2 + L / 2| → F x = 0)
    (hbot : ∀ x : R3, x 2 + L / 2 = 0 → F x = 0)
    (hF_xy : ∀ x : R3,
      |F x 0| ≤ (L / 2 - |x₀ 0| - δ₁) / 2 ∧ |F x 1| ≤ (L / 2 - |x₀ 1| - δ₁) / 2)
    (hF_z : ∀ x : R3, |F x 2| ≤ (1 / 2) * |x 2 + L / 2|)
    (hFd : ∀ x : R3, ‖fderiv ℝ F x‖ ≤ 1 / 12) :
    ∃ Φ : R3 → R3, IsGlobalBoxDiffeo L Φ (fun x => x + F x) := by
  refine globalBoxDiffeo_of_fderiv_le hF hFd ?_ ?_ ?_
  · intro x
    by_cases hxy : δ₁ ≤ ‖proj2 x - x₀‖
    · simp [hsupp_xy x hxy]
    by_cases hz : r_z ≤ |x 2 + L / 2|
    · simp [hsupp_z x hz]
    push Not at hxy hz
    have hx0 : |x 0| < L / 2 - (L / 2 - |x₀ 0| - δ₁) := by
      have h1 : |x 0 - x₀ 0| ≤ ‖proj2 x - x₀‖ := norm_proj2_sub_ge_coord 0 x x₀
      have h2 : |x 0| ≤ |x 0 - x₀ 0| + |x₀ 0| := by
        simpa [sub_add_cancel] using abs_add_le (x 0 - x₀ 0) (x₀ 0)
      linarith
    have hx1 : |x 1| < L / 2 - (L / 2 - |x₀ 1| - δ₁) := by
      have h1 : |x 1 - x₀ 1| ≤ ‖proj2 x - x₀‖ := norm_proj2_sub_ge_coord 1 x x₀
      have h2 : |x 1| ≤ |x 1 - x₀ 1| + |x₀ 1| := by
        simpa [sub_add_cancel] using abs_add_le (x 1 - x₀ 1) (x₀ 1)
      linarith
    have hfx0 : |x 0 + F x 0| < L / 2 := by
      have h1 := (hF_xy x).1
      have h2 := abs_add_le (x 0) (F x 0)
      linarith
    have hfx1 : |x 1 + F x 1| < L / 2 := by
      have h1 := (hF_xy x).2
      have h2 := abs_add_le (x 1) (F x 1)
      linarith
    have h0_in : x 0 ∈ Set.Ioc (-L / 2) (L / 2) := by
      have := abs_lt.mp (by linarith : |x 0| < L / 2); exact ⟨by linarith [this.1], this.2.le⟩
    have h1_in : x 1 ∈ Set.Ioc (-L / 2) (L / 2) := by
      have := abs_lt.mp (by linarith : |x 1| < L / 2); exact ⟨by linarith [this.1], this.2.le⟩
    have hf0_in : (x + F x) 0 ∈ Set.Ioc (-L / 2) (L / 2) := by
      have := abs_lt.mp hfx0; exact ⟨by change -L / 2 < x 0 + F x 0; linarith [this.1],
        by change x 0 + F x 0 ≤ L / 2; exact this.2.le⟩
    have hf1_in : (x + F x) 1 ∈ Set.Ioc (-L / 2) (L / 2) := by
      have := abs_lt.mp hfx1; exact ⟨by change -L / 2 < x 1 + F x 1; linarith [this.1],
        by change x 1 + F x 1 ≤ L / 2; exact this.2.le⟩
    have hz_hi : x 2 ≤ L / 2 := by have := (abs_lt.mp hz).2; linarith
    have hfz_hi : (x + F x) 2 ≤ L / 2 := by
      have h1 := (abs_le.mp (hF_z x)).2
      have h2 := (abs_lt.mp hz).2
      have h3 : |x 2 + L / 2| < L / 3 := hz.trans_le hrzL
      change x 2 + F x 2 ≤ L / 2; linarith
    have hz_iff : -L / 2 < (x + F x) 2 ↔ -L / 2 < x 2 := by
      change -L / 2 < x 2 + F x 2 ↔ -L / 2 < x 2
      have hfz := abs_le.mp (hF_z x)
      constructor
      · intro hgt
        by_contra hle; push Not at hle
        have hneg : |x 2 + L / 2| = -(x 2 + L / 2) := abs_of_nonpos (by linarith)
        rw [hneg] at hfz; linarith
      · intro hgt
        have hpos : |x 2 + L / 2| = x 2 + L / 2 := abs_of_pos (by linarith)
        rw [hpos] at hfz; linarith
    simp only [boxSetND, Set.mem_ofPred_eq, inner_b3_eq]
    constructor
    · intro h j; fin_cases j
      · exact h0_in
      · exact h1_in
      · exact ⟨hz_iff.mp (h 2).1, hz_hi⟩
    · intro h j; fin_cases j
      · exact hf0_in
      · exact hf1_in
      · exact ⟨hz_iff.mpr (h 2).1, hfz_hi⟩
  · intro j y _
    have hcoord : ∀ (i : Fin 3) (v : ℝ), boxPoint b3 i v y i = v := fun i v => by
      have h := boxPoint_inner_same b3 i v y
      rwa [inner_b3_eq] at h
    fin_cases j
    · change F (boxPoint b3 0 (L / 2) y) = 0 ∧ F (boxPoint b3 0 (-L / 2) y) = 0
      constructor
      · refine hsupp_xy _ ?_
        have h1 : |(boxPoint b3 0 (L / 2) y) 0 - x₀ 0| ≤ ‖proj2 (boxPoint b3 0 (L / 2) y) - x₀‖ :=
          norm_proj2_sub_ge_coord 0 (boxPoint b3 0 (L / 2) y) x₀
        rw [hcoord 0 (L / 2)] at h1
        have h2 := le_abs_self (x₀ 0)
        have h3 : L / 2 - x₀ 0 ≤ |L / 2 - x₀ 0| := le_abs_self _
        linarith
      · refine hsupp_xy _ ?_
        have h1 : |(boxPoint b3 0 (-L / 2) y) 0 - x₀ 0| ≤
            ‖proj2 (boxPoint b3 0 (-L / 2) y) - x₀‖ :=
          norm_proj2_sub_ge_coord 0 (boxPoint b3 0 (-L / 2) y) x₀
        rw [hcoord 0 (-L / 2)] at h1
        have h2 := neg_abs_le (x₀ 0)
        have h3 : -(-L / 2 - x₀ 0) ≤ |-L / 2 - x₀ 0| := neg_le_abs _
        linarith
    · change F (boxPoint b3 1 (L / 2) y) = 0 ∧ F (boxPoint b3 1 (-L / 2) y) = 0
      constructor
      · refine hsupp_xy _ ?_
        have h1 : |(boxPoint b3 1 (L / 2) y) 1 - x₀ 1| ≤ ‖proj2 (boxPoint b3 1 (L / 2) y) - x₀‖ :=
          norm_proj2_sub_ge_coord 1 (boxPoint b3 1 (L / 2) y) x₀
        rw [hcoord 1 (L / 2)] at h1
        have h2 := le_abs_self (x₀ 1)
        have h3 : L / 2 - x₀ 1 ≤ |L / 2 - x₀ 1| := le_abs_self _
        linarith
      · refine hsupp_xy _ ?_
        have h1 : |(boxPoint b3 1 (-L / 2) y) 1 - x₀ 1| ≤
            ‖proj2 (boxPoint b3 1 (-L / 2) y) - x₀‖ :=
          norm_proj2_sub_ge_coord 1 (boxPoint b3 1 (-L / 2) y) x₀
        rw [hcoord 1 (-L / 2)] at h1
        have h2 := neg_abs_le (x₀ 1)
        have h3 : -(-L / 2 - x₀ 1) ≤ |-L / 2 - x₀ 1| := neg_le_abs _
        linarith
    · change F (boxPoint b3 2 (L / 2) y) = 0 ∧ F (boxPoint b3 2 (-L / 2) y) = 0
      constructor
      · refine hsupp_z _ ?_
        rw [hcoord 2 (L / 2), show L / 2 + L / 2 = L by ring, abs_of_pos hL]
        linarith
      · refine hbot _ ?_
        rw [hcoord 2 (-L / 2)]; ring
  · refine ⟨‖x₀‖ + δ₁ + r_z + |L / 2|, fun x hx => ?_⟩
    have hgt : ‖x₀‖ + δ₁ + r_z + |L / 2| < ‖x‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have htri := norm_R3_le_proj2_add_z x x₀ L
    by_cases hxy : δ₁ ≤ ‖proj2 x - x₀‖
    · exact hsupp_xy x hxy
    · exact hsupp_z x (by linarith)

/-- Compactly supported smooth `R3 → R3` functions have a global uniform bound on both value and
Fréchet derivative. -/
private lemma exists_global_bound_of_compactSupp {G : R3 → R3} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    {R : ℝ} (hsupp : ∀ x : R3, R < ‖x‖ → G x = 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : R3, ‖G x‖ ≤ M ∧ ‖fderiv ℝ G x‖ ≤ M := by
  set R' := max R 0 + 1
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : R3) R').exists_bound_of_continuousOn
    hG.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : R3) R').exists_bound_of_continuousOn
    (hG.continuous_fderiv (by simp)).continuousOn
  refine ⟨max (max M1 M2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ R'
  · have hmem : x ∈ Metric.closedBall (0 : R3) R' := by simpa [Metric.mem_closedBall] using hx
    exact ⟨(hM1 x hmem).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hM2 x hmem).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · push Not at hx
    have hev : G =ᶠ[𝓝 x] 0 := by
      have hnb : {y : R3 | R' < ‖y‖} ∈ 𝓝 x :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hx
      filter_upwards [hnb] with y hy
      exact hsupp y (by linarith [le_max_left R 0])
    have hGx : G x = 0 := hsupp x (by linarith [le_max_left R 0])
    have hfd : fderiv ℝ G x = 0 := by rw [hev.fderiv_eq]; simp
    rw [hGx, hfd, norm_zero, norm_zero]
    exact ⟨le_trans zero_le_one (le_max_right _ _), le_trans zero_le_one (le_max_right _ _)⟩

/-- Helper: Fréchet derivative of `(x 2 + L/2) • H(x)` at any boundary point `p` with `p 2 = -L/2`
is `u ↦ (u 2) • H p`. -/
private lemma fderiv_z_mul_smul_at_bot {L : ℝ} {H : R3 → R3} (hH : ContDiff ℝ (⊤ : ℕ∞) H)
    {p : R3} (hp : p 2 + L / 2 = 0) :
    fderiv ℝ (fun x : R3 => (x 2 + L / 2) • H x) p =
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (H p) := by
  have hz : HasFDerivAt (fun x : R3 => x 2 + L / 2)
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) p := by
    simpa using (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.add_const (L / 2)
  have hHd : HasFDerivAt H (fderiv ℝ H p) p := (hH.differentiable (by simp) p).hasFDerivAt
  have hsm := hz.smul hHd
  rw [hp, zero_smul, zero_add] at hsm
  exact hsm.fderiv

/-- **Tangential Shear Box Diffeomorphism (`exists_tanShear_boxDiffeo`):**
given any smooth tangential vector field `v : R2 → R3` (`v _ 2 = 0`), constructs a global `C^∞`
boundary-fixing box diffeomorphism `(Φ, Ψ)` whose inverse Jacobian at every `p = (x', -L/2)` with
`x' ∈ B(x₀, δ)` equals `!![1, 0, v x' 0; 0, 1, v x' 1; 0, 0, 1]`. -/
theorem exists_tanShear_boxDiffeo {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {x₀ : R2}
    (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {v : R2 → R3} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (hv2 : ∀ y : R2, v y 2 = 0) :
    ∃ Φ Ψ : R3 → R3, IsGlobalBoxDiffeo L Φ Ψ ∧
      ∀ x' ∈ Metric.ball x₀ δ,
        clmToMat (fderiv ℝ Ψ (pt3 x' (-L / 2))) =
          !![1, 0, v x' 0; 0, 1, v x' 1; 0, 0, 1] := by
  set R_b : ℝ := min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|)
  have hδR : δ < R_b := lt_min (by linarith) (by linarith)
  set δ₁ : ℝ := (δ + R_b) / 2
  have hδ1_gt : δ < δ₁ := by dsimp [δ₁]; linarith
  have hδ1_0 : |x₀ 0| + δ₁ < L / 2 := by
    have : R_b ≤ L / 2 - |x₀ 0| := min_le_left _ _; dsimp [δ₁]; linarith
  have hδ1_1 : |x₀ 1| + δ₁ < L / 2 := by
    have : R_b ≤ L / 2 - |x₀ 1| := min_le_right _ _; dsimp [δ₁]; linarith
  set r_z : ℝ := min (L / 3) 1
  have hrz : 0 < r_z := lt_min (by positivity) one_pos
  have hrzL : r_z ≤ L / 3 := min_le_left _ _
  let β : ContDiffBump x₀ := ⟨δ, δ₁, hδ, hδ1_gt⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨r_z / 2, r_z, by positivity, by linarith⟩
  let H : R3 → R3 := fun x => (β (proj2 x) * χ (x 2 + L / 2)) • v (proj2 x)
  have hH : ContDiff ℝ (⊤ : ℕ∞) H :=
    ((β.contDiff.comp contDiff_proj2).mul
      (χ.contDiff.comp ((contDiff_coord3 2).add contDiff_const))).smul (hv.comp contDiff_proj2)
  let F_base : R3 → R3 := fun x => (x 2 + L / 2) • H x
  have hFb : ContDiff ℝ (⊤ : ℕ∞) F_base := ((contDiff_coord3 2).add contDiff_const).smul hH
  have hFb_xy : ∀ x : R3, δ₁ ≤ ‖proj2 x - x₀‖ → F_base x = 0 := fun x hx => by
    have h0 : β (proj2 x) = 0 := β.zero_of_le_dist (by simpa [β, dist_eq_norm] using hx)
    simp [F_base, H, h0]
  have hFb_z : ∀ x : R3, r_z ≤ |x 2 + L / 2| → F_base x = 0 := fun x hx => by
    have h0 : χ (x 2 + L / 2) = 0 :=
      χ.zero_of_le_dist (by simpa [χ, dist_zero_right, Real.norm_eq_abs] using hx)
    simp [F_base, H, h0]
  obtain ⟨M, hM, hMb⟩ := exists_global_bound_of_compactSupp hFb (R := ‖x₀‖ + δ₁ + r_z + |L / 2|)
    fun x hx => by
      have htri := norm_R3_le_proj2_add_z x x₀ L
      by_cases hxy : δ₁ ≤ ‖proj2 x - x₀‖
      · exact hFb_xy x hxy
      · exact hFb_z x (by linarith)
  set gap : ℝ := min (1 / 12) (min ((L / 2 - |x₀ 0| - δ₁) / 2) ((L / 2 - |x₀ 1| - δ₁) / 2))
  have hgap : 0 < gap := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (M / gap)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (div_pos hM hgap) hm_gt
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hMg : M / (m : ℝ) ≤ gap := by
    rw [div_le_iff₀ hm_pos]
    have := (div_lt_iff₀ hgap).mp hm_gt
    linarith
  let F_step : R3 → R3 := fun x => ((m : ℝ)⁻¹) • F_base x
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F_step := hFb.const_smul _
  have hFs_d : ∀ x : R3, ‖fderiv ℝ F_step x‖ ≤ 1 / 12 := fun x => by
    have h1 : fderiv ℝ F_step x = (m : ℝ)⁻¹ • fderiv ℝ F_base x :=
      ((hFb.differentiable (by simp) x).hasFDerivAt.const_smul (m : ℝ)⁻¹).fderiv
    rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div]
    exact ((div_le_div_of_nonneg_right (hMb x).2 hm_pos.le).trans hMg).trans (min_le_left _ _)
  have hFs_xy : ∀ x : R3,
      |F_step x 0| ≤ (L / 2 - |x₀ 0| - δ₁) / 2 ∧
      |F_step x 1| ≤ (L / 2 - |x₀ 1| - δ₁) / 2 := fun x => by
    have hnorm : ‖F_step x‖ ≤ M / (m : ℝ) := by
      dsimp only [F_step]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hMb x).1 hm_pos.le
    have h0 : |F_step x 0| ≤ ‖F_step x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F_step x) 0
    have h1 : |F_step x 1| ≤ ‖F_step x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F_step x) 1
    exact ⟨(h0.trans hnorm).trans (hMg.trans ((min_le_right _ _).trans (min_le_left _ _))),
      (h1.trans hnorm).trans (hMg.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨Φ_step, hStep⟩ := globalBoxDiffeo_of_patch_pert hL hδ hδ1_gt hδ1_0 hδ1_1 hrz hrzL hFs
    (fun x hx => by simp [F_step, hFb_xy x hx])
    (fun x hx => by simp [F_step, hFb_z x hx])
    (fun x hx => by simp [F_step, F_base, hx])
    hFs_xy
    (fun x => by
      have h0 : F_step x 2 = 0 := by simp [F_step, F_base, H, hv2]
      rw [h0, abs_zero]; positivity)
    hFs_d
  set Ψ_step : R3 → R3 := fun x => x + F_step x
  refine ⟨Φ_step^[m], Ψ_step^[m], hStep.iterate m, fun x' hx' => ?_⟩
  set p := pt3 x' (-L / 2)
  have hp2 : p 2 + L / 2 = 0 := by simp [p, pt3, b3]; ring
  have hproj : proj2 p = x' := by ext α; fin_cases α <;> simp [p, pt3, proj2, b3, e2]
  have hβ1 : β x' = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx')
  have hχ1 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hHp : H p = v x' := by simp [H, hproj, hp2, hβ1, hχ1]
  have hΨ_fix : Ψ_step p = p := by simp [Ψ_step, F_step, F_base, hp2]
  have hΨ_fd : clmToMat (fderiv ℝ Ψ_step p) =
      1 + ((m : ℝ)⁻¹) • !![0, 0, v x' 0; 0, 0, v x' 1; 0, 0, 0] := by
    have hfd_Fb := fderiv_z_mul_smul_at_bot hH hp2
    rw [hHp] at hfd_Fb
    have hfd_Fs : fderiv ℝ F_step p =
        (m : ℝ)⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight (v x') := by
      have h1 : fderiv ℝ F_step p = (m : ℝ)⁻¹ • fderiv ℝ F_base p :=
        ((hFb.differentiable (by simp) p).hasFDerivAt.const_smul (m : ℝ)⁻¹).fderiv
      rw [h1, hfd_Fb]
    have hfd_Ψ : fderiv ℝ Ψ_step p = ContinuousLinearMap.id ℝ R3 + fderiv ℝ F_step p :=
      ((hasFDerivAt_id p).add (hFs.differentiable (by simp) p).hasFDerivAt).fderiv
    ext i j
    rw [hfd_Ψ, hfd_Fs]
    fin_cases i <;> fin_cases j <;>
      simp [clmToMat, EuclideanSpace.single, hv2]
  set N : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, v x' 0; 0, 0, v x' 1; 0, 0, 0]
  have hN2 : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_three]
  have hiter : ∀ k : ℕ, Ψ_step^[k] p = p ∧
      clmToMat (fderiv ℝ (Ψ_step^[k]) p) = 1 + ((k : ℝ) * (m : ℝ)⁻¹) • N := by
    intro k
    induction k with
    | zero => simp [fderiv_id, clmToMat_id]
    | succ k ih =>
      have hfk : Ψ_step^[k + 1] p = p := by
        rw [Function.iterate_succ_apply', ih.1, hΨ_fix]
      refine ⟨hfk, ?_⟩
      rw [Function.iterate_succ']
      have hd1 : DifferentiableAt ℝ (Ψ_step^[k]) p :=
        (hStep.iterate k).smooth_inv.differentiable (by simp) p
      have hd2 : DifferentiableAt ℝ Ψ_step (Ψ_step^[k] p) :=
        hStep.smooth_inv.differentiable (by simp) _
      rw [fderiv_comp p hd2 hd1, ih.1, clmToMat_comp, hΨ_fd, ih.2]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, hN2, smul_zero,
        smul_zero, add_zero, add_assoc, ← add_smul]
      congr 2; push_cast; ring
  rw [(hiter m).2, mul_inv_cancel₀ hm_ne, one_smul]
  ext i j; fin_cases i <;> fin_cases j <;> simp [N]

/-- **Vertical Warp Box Diffeomorphism (`exists_vertWarp_boxDiffeo`):**
given any smooth strictly positive scale `s : R2 → ℝ`, constructs a global `C^∞` boundary-fixing
box diffeomorphism `(Φ, Ψ)` whose inverse Jacobian at every `p = (x', -L/2)` with
`x' ∈ B(x₀, δ)` equals `diag(1, 1, s x')`. -/
theorem exists_vertWarp_boxDiffeo {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {x₀ : R2}
    (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {s : R2 → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) s) (hs_pos : ∀ y : R2, 0 < s y) :
    ∃ Φ Ψ : R3 → R3, IsGlobalBoxDiffeo L Φ Ψ ∧
      ∀ x' ∈ Metric.ball x₀ δ,
        clmToMat (fderiv ℝ Ψ (pt3 x' (-L / 2))) =
          !![1, 0, 0; 0, 1, 0; 0, 0, s x'] := by
  set R_b : ℝ := min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|)
  have hδR : δ < R_b := lt_min (by linarith) (by linarith)
  set δ₁ : ℝ := (δ + R_b) / 2
  have hδ1_gt : δ < δ₁ := by dsimp [δ₁]; linarith
  have hδ1_0 : |x₀ 0| + δ₁ < L / 2 := by
    have : R_b ≤ L / 2 - |x₀ 0| := min_le_left _ _; dsimp [δ₁]; linarith
  have hδ1_1 : |x₀ 1| + δ₁ < L / 2 := by
    have : R_b ≤ L / 2 - |x₀ 1| := min_le_right _ _; dsimp [δ₁]; linarith
  set r_z : ℝ := min (L / 3) 1
  have hrz : 0 < r_z := lt_min (by positivity) one_pos
  have hrzL : r_z ≤ L / 3 := min_le_left _ _
  let β : ContDiffBump x₀ := ⟨δ, δ₁, hδ, hδ1_gt⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨r_z / 2, r_z, by positivity, by linarith⟩
  let g : R3 → ℝ := fun x => β (proj2 x) * Real.log (s (proj2 x))
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    (β.contDiff.comp contDiff_proj2).mul
      ((hs.log fun y => (hs_pos y).ne').comp contDiff_proj2)
  let θ : R3 → ℝ := fun x => (x 2 + L / 2) * χ (x 2 + L / 2)
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ :=
    ((contDiff_coord3 2).add contDiff_const).mul
      (χ.contDiff.comp ((contDiff_coord3 2).add contDiff_const))
  have hg_xy : ∀ x : R3, δ₁ ≤ ‖proj2 x - x₀‖ → g x = 0 := fun x hx => by
    have h0 : β (proj2 x) = 0 := β.zero_of_le_dist (by simpa [β, dist_eq_norm] using hx)
    simp [g, h0]
  have hθ_z : ∀ x : R3, r_z ≤ |x 2 + L / 2| → θ x = 0 := fun x hx => by
    have h0 : χ (x 2 + L / 2) = 0 :=
      χ.zero_of_le_dist (by simpa [χ, dist_zero_right, Real.norm_eq_abs] using hx)
    simp [θ, h0]
  set R_c : ℝ := ‖x₀‖ + δ₁ + r_z + |L / 2| + 1
  obtain ⟨Mg1, hMg1⟩ := (isCompact_closedBall (0 : R3) R_c).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨Mg2, hMg2⟩ := (isCompact_closedBall (0 : R3) R_c).exists_bound_of_continuousOn
    (hg.continuous_fderiv (by simp)).continuousOn
  obtain ⟨Mθ1, hMθ1⟩ := (isCompact_closedBall (0 : R3) R_c).exists_bound_of_continuousOn
    hθ.continuous.continuousOn
  obtain ⟨Mθ2, hMθ2⟩ := (isCompact_closedBall (0 : R3) R_c).exists_bound_of_continuousOn
    (hθ.continuous_fderiv (by simp)).continuousOn
  set M : ℝ := max (max (max Mg1 Mg2) (max Mθ1 Mθ2)) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hbd_box : ∀ x : R3, ‖x‖ ≤ R_c →
      |g x| ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ |θ x| ≤ M ∧ ‖fderiv ℝ θ x‖ ≤ M := fun x hx => by
    have hmem : x ∈ Metric.closedBall (0 : R3) R_c := by simpa [Metric.mem_closedBall] using hx
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (by simpa [Real.norm_eq_abs] using hMg1 x hmem : |_| ≤ Mg1).trans
        (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · exact (hMg2 x hmem).trans
        (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
    · exact (by simpa [Real.norm_eq_abs] using hMθ1 x hmem : |_| ≤ Mθ1).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    · exact (hMθ2 x hmem).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (72 * M ^ 2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hm_gt
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hM_m : M / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]; nlinarith
  let h_m : R3 → ℝ := fun x => Real.exp ((m : ℝ)⁻¹ * g x) - 1
  have hhm : ContDiff ℝ (⊤ : ℕ∞) h_m := ((contDiff_const.mul hg).exp).sub contDiff_const
  let F_step : R3 → R3 := fun x => (h_m x * θ x) • b3 2
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F_step := (hhm.mul hθ).smul contDiff_const
  have hexp_le3 : ∀ t : ℝ, |t| ≤ 1 → |Real.exp t - 1| ≤ 3 * |t| ∧ Real.exp t ≤ 3 := fun t ht => by
    have hle1 : t ≤ 1 := (abs_le.mp ht).2
    have he1 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; linarith
    have het : Real.exp t ≤ 3 := (Real.exp_le_exp.mpr hle1).trans he1
    refine ⟨?_, het⟩
    have hmvt : ‖Real.exp t - Real.exp 0‖ ≤ 3 * ‖t - 0‖ :=
      (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (fun u _ => Real.differentiableAt_exp)
        (fun u hu => by
          rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]
          exact (Real.exp_le_exp.mpr hu.2).trans he1)
        (by constructor <;> norm_num) (abs_le.mp ht)
    simpa [Real.norm_eq_abs] using hmvt
  have hFs_xy_supp : ∀ x : R3, δ₁ ≤ ‖proj2 x - x₀‖ → F_step x = 0 := fun x hx => by
    simp [F_step, h_m, hg_xy x hx]
  have hFs_z_supp : ∀ x : R3, r_z ≤ |x 2 + L / 2| → F_step x = 0 := fun x hx => by
    simp [F_step, hθ_z x hx]
  have hFs_d : ∀ x : R3, ‖fderiv ℝ F_step x‖ ≤ 1 / 12 := fun x => by
    by_cases hx : ‖x‖ ≤ R_c
    · obtain ⟨hg1, hg2, hθ1, hθ2⟩ := hbd_box x hx
      have ht_le1 : |(m : ℝ)⁻¹ * g x| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div]
        exact (div_le_div_of_nonneg_right hg1 hm_pos.le).trans hM_m
      obtain ⟨hh1, hexp3⟩ := hexp_le3 _ ht_le1
      have hhm_val : |h_m x| ≤ 3 * M / (m : ℝ) := by
        refine hh1.trans ?_
        rw [abs_mul, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div]
        calc 3 * (|g x| / (m : ℝ)) ≤ 3 * (M / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg1 hm_pos.le) (by norm_num)
          _ = 3 * M / (m : ℝ) := by ring
      have hhm_d : ‖fderiv ℝ h_m x‖ ≤ 3 * M / (m : ℝ) := by
        have h1 : HasFDerivAt h_m
            ((Real.exp ((m : ℝ)⁻¹ * g x) * (m : ℝ)⁻¹) • fderiv ℝ g x) x := by
          have hg' : HasFDerivAt (fun y => (m : ℝ)⁻¹ * g y)
              ((m : ℝ)⁻¹ • fderiv ℝ g x) x :=
            (hg.differentiable (by simp) x).hasFDerivAt.const_mul _
          have he' := hg'.exp
          simpa [h_m, smul_smul] using he'.sub_const (1 : ℝ)
        rw [h1.fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_inv, abs_of_pos hm_pos]
        calc Real.exp ((m : ℝ)⁻¹ * g x) * (m : ℝ)⁻¹ * ‖fderiv ℝ g x‖
            ≤ 3 * (m : ℝ)⁻¹ * M :=
              mul_le_mul (mul_le_mul_of_nonneg_right hexp3 (inv_nonneg.mpr hm_pos.le)) hg2
                (norm_nonneg _) (by positivity)
          _ = 3 * M / (m : ℝ) := by ring
      have hmul_d : HasFDerivAt (fun y => h_m y * θ y)
          (h_m x • fderiv ℝ θ x + θ x • fderiv ℝ h_m x) x :=
        (hhm.differentiable (by simp) x).hasFDerivAt.mul
          (hθ.differentiable (by simp) x).hasFDerivAt
      have hF_fd : fderiv ℝ F_step x =
          (h_m x • fderiv ℝ θ x + θ x • fderiv ℝ h_m x).smulRight (b3 2) :=
        (hmul_d.smul_const (b3 2)).fderiv
      rw [hF_fd]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul, b3.norm_eq_one 2, mul_one,
        Real.norm_eq_abs]
      have hL : ‖h_m x • fderiv ℝ θ x + θ x • fderiv ℝ h_m x‖ ≤ 6 * M ^ 2 / (m : ℝ) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : |h_m x| * ‖fderiv ℝ θ x‖ ≤ (3 * M / (m : ℝ)) * M :=
          mul_le_mul hhm_val hθ2 (norm_nonneg _) (by positivity)
        have h2 : |θ x| * ‖fderiv ℝ h_m x‖ ≤ M * (3 * M / (m : ℝ)) :=
          mul_le_mul hθ1 hhm_d (norm_nonneg _) hM.le
        have hsum : (3 * M / (m : ℝ)) * M + M * (3 * M / (m : ℝ)) = 6 * M ^ 2 / (m : ℝ) := by ring
        linarith
      have h6 : 6 * M ^ 2 / (m : ℝ) ≤ 1 / 12 := by
        rw [div_le_iff₀ hm_pos]; linarith
      calc |(h_m x • fderiv ℝ θ x + θ x • fderiv ℝ h_m x) u|
          ≤ ‖h_m x • fderiv ℝ θ x + θ x • fderiv ℝ h_m x‖ * ‖u‖ := by
            simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
              (h_m x • fderiv ℝ θ x + θ x • fderiv ℝ h_m x) u
        _ ≤ (1 / 12) * ‖u‖ := mul_le_mul_of_nonneg_right (hL.trans h6) (norm_nonneg u)
    · push Not at hx
      have hev : F_step =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        have htri := norm_R3_le_proj2_add_z y x₀ L
        by_cases hxy : δ₁ ≤ ‖proj2 y - x₀‖
        · exact hFs_xy_supp y hxy
        · exact hFs_z_supp y (by linarith)
      rw [hev.fderiv_eq]; simp
  have hFs_z : ∀ x : R3, |F_step x 2| ≤ (1 / 2) * |x 2 + L / 2| := fun x => by
    by_cases hxy : δ₁ ≤ ‖proj2 x - x₀‖
    · rw [hFs_xy_supp x hxy]; simp
    by_cases hz : r_z ≤ |x 2 + L / 2|
    · rw [hFs_z_supp x hz]; simp
    push Not at hxy hz
    have hx_le : ‖x‖ ≤ R_c := by
      have := norm_R3_le_proj2_add_z x x₀ L; dsimp [R_c]; linarith
    have hg1 := (hbd_box x hx_le).1
    have ht_le1 : |(m : ℝ)⁻¹ * g x| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right hg1 hm_pos.le).trans hM_m
    have hhm_val : |h_m x| ≤ 3 * M / (m : ℝ) := by
      refine (hexp_le3 _ ht_le1).1.trans ?_
      rw [abs_mul, abs_inv, abs_of_pos hm_pos, inv_mul_eq_div]
      calc 3 * (|g x| / (m : ℝ)) ≤ 3 * (M / (m : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg1 hm_pos.le) (by norm_num)
        _ = 3 * M / (m : ℝ) := by ring
    have hhm_half : |h_m x| ≤ 1 / 2 := by
      refine hhm_val.trans ?_
      rw [div_le_iff₀ hm_pos]; nlinarith
    have hχ_le1 : |χ (x 2 + L / 2)| ≤ 1 := by
      rw [abs_of_nonneg (χ.nonneg' _)]; exact χ.le_one
    have hval : F_step x 2 = h_m x * χ (x 2 + L / 2) * (x 2 + L / 2) := by
      simp [F_step, θ, b3]; ring
    rw [hval, abs_mul, abs_mul]
    calc |h_m x| * |χ (x 2 + L / 2)| * |x 2 + L / 2|
        ≤ (1 / 2) * 1 * |x 2 + L / 2| :=
          mul_le_mul_of_nonneg_right (mul_le_mul hhm_half hχ_le1 (abs_nonneg _) (by norm_num))
            (abs_nonneg _)
      _ = (1 / 2) * |x 2 + L / 2| := by ring
  obtain ⟨Φ_step, hStep⟩ := globalBoxDiffeo_of_patch_pert hL hδ hδ1_gt hδ1_0 hδ1_1 hrz hrzL hFs
    hFs_xy_supp hFs_z_supp (fun x hx => by simp [F_step, θ, hx])
    (fun x => by
      have h0 : F_step x 0 = 0 := by simp [F_step, b3]
      have h1 : F_step x 1 = 0 := by simp [F_step, b3]
      rw [h0, h1, abs_zero]; constructor <;> linarith)
    hFs_z hFs_d
  set Ψ_step : R3 → R3 := fun x => x + F_step x
  refine ⟨Φ_step^[m], Ψ_step^[m], hStep.iterate m, fun x' hx' => ?_⟩
  set p := pt3 x' (-L / 2)
  have hp2 : p 2 + L / 2 = 0 := by simp [p, pt3, b3]; ring
  have hproj : proj2 p = x' := by ext α; fin_cases α <;> simp [p, pt3, proj2, b3, e2]
  have hβ1 : β x' = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hx')
  have hχ1 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have hΨ_fix : Ψ_step p = p := by simp [Ψ_step, F_step, θ, hp2]
  set lamM : ℝ := Real.exp ((m : ℝ)⁻¹ * Real.log (s x'))
  have hF_eq : F_step = fun x => (x 2 + L / 2) • ((h_m x * χ (x 2 + L / 2)) • b3 2) := by
    funext x; simp only [F_step, θ, smul_smul]; congr 1; ring
  have hH2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => (h_m x * χ (x 2 + L / 2)) • b3 2) :=
    (hhm.mul (χ.contDiff.comp ((contDiff_coord3 2).add contDiff_const))).smul contDiff_const
  have hΨ_fd : clmToMat (fderiv ℝ Ψ_step p) = !![1, 0, 0; 0, 1, 0; 0, 0, lamM] := by
    have hfd_Fs : fderiv ℝ F_step p =
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight ((lamM - 1) • b3 2) := by
      rw [hF_eq, fderiv_z_mul_smul_at_bot hH2 hp2]
      have hhp : h_m p * χ (p 2 + L / 2) = lamM - 1 := by
        simp [h_m, g, hproj, hp2, hβ1, hχ1, lamM]
      rw [hhp]
    have hfd_Ψ : fderiv ℝ Ψ_step p = ContinuousLinearMap.id ℝ R3 + fderiv ℝ F_step p :=
      ((hasFDerivAt_id p).add (hFs.differentiable (by simp) p).hasFDerivAt).fderiv
    ext i j
    rw [hfd_Ψ, hfd_Fs]
    fin_cases i <;> fin_cases j <;>
      simp [clmToMat, EuclideanSpace.single, b3]
  have hiter : ∀ k : ℕ, Ψ_step^[k] p = p ∧
      clmToMat (fderiv ℝ (Ψ_step^[k]) p) = !![1, 0, 0; 0, 1, 0; 0, 0, lamM ^ k] := by
    intro k
    induction k with
    | zero =>
      refine ⟨rfl, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [fderiv_id, clmToMat_id]
    | succ k ih =>
      refine ⟨by rw [Function.iterate_succ_apply', ih.1, hΨ_fix], ?_⟩
      rw [Function.iterate_succ']
      have hd1 : DifferentiableAt ℝ (Ψ_step^[k]) p :=
        (hStep.iterate k).smooth_inv.differentiable (by simp) p
      have hd2 : DifferentiableAt ℝ Ψ_step (Ψ_step^[k] p) :=
        hStep.smooth_inv.differentiable (by simp) _
      rw [fderiv_comp p hd2 hd1, ih.1, clmToMat_comp, hΨ_fd, ih.2]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three, pow_succ']
  rw [(hiter m).2]
  have hlamM : lamM ^ m = s x' := by
    dsimp only [lamM]
    rw [← Real.exp_nat_mul, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul,
      Real.exp_log (hs_pos x')]
  rw [hlamM]

/-- **Order-`0` Boundary-Normal Diffeomorphism (`exists_order0_bdryNormal_diffeo_3D`):**
composes a tangential shear (`v = (A₀₂/A₂₂, A₁₂/A₂₂, 0)`) and a vertical warp
(`s = (det A_T)^{-1/2}`) to put any smooth uniformly elliptic conductivity `A` into
order-`0` boundary-normal gauge on `B(x₀, δ) × {-L/2}`. -/
theorem exists_order0_bdryNormal_diffeo_3D {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) :
    ∃ Φ Ψ : R3 → R3, IsGlobalBoxDiffeo L Φ Ψ ∧
      IsOrderNBdryNormalGauge L x₀ δ 0 (boxDiffeoPush Φ Ψ A) := by
  have hpt : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => pt3 y (-L / 2)) := by
    unfold pt3
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const)).add
        contDiff_const
  have h22_pos : ∀ y : R2, 0 < A (pt3 y (-L / 2)) 2 2 := fun y =>
    hc.trans_le (elliptic_diag_ge hE (pt3 y (-L / 2)) 2)
  let v : R2 → R3 := fun y =>
    (A (pt3 y (-L / 2)) 0 2 / A (pt3 y (-L / 2)) 2 2) • b3 0 +
      (A (pt3 y (-L / 2)) 1 2 / A (pt3 y (-L / 2)) 2 2) • b3 1
  have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
    ((((hA 0 2).comp hpt).div ((hA 2 2).comp hpt) fun y => (h22_pos y).ne').smul
      contDiff_const).add
      ((((hA 1 2).comp hpt).div ((hA 2 2).comp hpt) fun y => (h22_pos y).ne').smul
        contDiff_const)
  have hv2 : ∀ y : R2, v y 2 = 0 := fun y => by simp [v, b3]
  obtain ⟨Φ₁, Ψ₁, hD₁, hJ₁⟩ := exists_tanShear_boxDiffeo hL hδ hx0 hx1 hv hv2
  set A₁ := boxDiffeoPush Φ₁ Ψ₁ A
  have hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j) :=
    contDiff_boxDiffeoPush hD₁ hA
  obtain ⟨c₁, C₁, hc₁, _, hE₁⟩ := exists_isAnisoElliptic_boxDiffeoPush hc hD₁ hE
  have hA1_adj22_pos : ∀ y : R2, 0 < (A₁ (pt3 y (-L / 2))).adjugate 2 2 := fun y => by
    have h10 : A₁ (pt3 y (-L / 2)) 1 0 = A₁ (pt3 y (-L / 2)) 0 1 :=
      elliptic_symm3 hE₁ (pt3 y (-L / 2)) 0 1
    have heq : (A₁ (pt3 y (-L / 2))).adjugate 2 2 =
        A₁ (pt3 y (-L / 2)) 0 0 * A₁ (pt3 y (-L / 2)) 1 1 -
          A₁ (pt3 y (-L / 2)) 0 1 ^ 2 := by
      simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val]
      rw [h10]; ring
    rw [heq]; exact (pow_pos hc₁ 2).trans_le (elliptic_tanDet_ge hc₁ hE₁ _)
  let s : R2 → ℝ := fun y => (Real.sqrt ((A₁ (pt3 y (-L / 2))).adjugate 2 2))⁻¹
  have hs : ContDiff ℝ (⊤ : ℕ∞) s :=
    (((contDiff_adjugate3 hA₁ 2 2).comp hpt).sqrt fun y => (hA1_adj22_pos y).ne').inv
      fun y => (Real.sqrt_pos.mpr (hA1_adj22_pos y)).ne'
  have hs_pos : ∀ y : R2, 0 < s y := fun y =>
    inv_pos.mpr (Real.sqrt_pos.mpr (hA1_adj22_pos y))
  obtain ⟨Φ₂, Ψ₂, hD₂, hJ₂⟩ := exists_vertWarp_boxDiffeo hL hδ hx0 hx1 hs hs_pos
  refine ⟨Φ₂ ∘ Φ₁, Ψ₁ ∘ Ψ₂, hD₂.comp hD₁, fun x' hx' k hk => ?_⟩
  have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
  subst hk0
  set p := pt3 x' (-L / 2)
  have hmem_p : (fun j : Fin 2 => x' j) ∈ boxCube 2 L := by
    intro α _; fin_cases α
    · have h1 : |x' 0 - x₀ 0| < δ := by
        have := PiLp.norm_apply_le (x' - x₀) 0
        have hlt : ‖x' - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
        simpa [Real.norm_eq_abs] using this.trans_lt hlt
      have h2 := abs_lt.mp h1
      have h3 := le_abs_self (x₀ 0)
      have h4 := neg_abs_le (x₀ 0)
      change -L / 2 < x' 0 ∧ x' 0 ≤ L / 2
      exact ⟨by linarith, by linarith⟩
    · have h1 : |x' 1 - x₀ 1| < δ := by
        have := PiLp.norm_apply_le (x' - x₀) 1
        have hlt : ‖x' - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
        simpa [Real.norm_eq_abs] using this.trans_lt hlt
      have h2 := abs_lt.mp h1
      have h3 := le_abs_self (x₀ 1)
      have h4 := neg_abs_le (x₀ 1)
      change -L / 2 < x' 1 ∧ x' 1 ≤ L / 2
      exact ⟨by linarith, by linarith⟩
  have hp_bp : p = boxPoint b3 2 (-L / 2) (fun j : Fin 2 => x' j) := by
    ext i; fin_cases i
    · have h := boxPoint_inner_succAbove b3 2 (-L / 2) (fun j : Fin 2 => x' j) 0
      rw [show (2 : Fin 3).succAbove 0 = 0 from rfl, inner_b3_eq] at h
      simpa [p, pt3, b3] using h.symm
    · have h := boxPoint_inner_succAbove b3 2 (-L / 2) (fun j : Fin 2 => x' j) 1
      rw [show (2 : Fin 3).succAbove 1 = 1 from rfl, inner_b3_eq] at h
      simpa [p, pt3, b3] using h.symm
    · have h := boxPoint_inner_same b3 2 (-L / 2) (fun j : Fin 2 => x' j)
      rw [inner_b3_eq] at h
      simpa [p, pt3, b3] using h.symm
  have hΨ1_p : Ψ₁ p = p := by
    rw [hp_bp]; exact (hD₁.symm.fix_bdry 2 _ hmem_p).2
  have hΨ2_p : Ψ₂ p = p := by
    rw [hp_bp]; exact (hD₂.symm.fix_bdry 2 _ hmem_p).2
  have hA1_02 : (A₁ p).adjugate 0 2 = 0 ∧ (A₁ p).adjugate 1 2 = 0 := by
    have hadj := adjugate_boxDiffeoPush hD₁ A p
    rw [hΨ1_p, hJ₁ x' hx'] at hadj
    have hv0 : v x' 0 = A p 0 2 / A p 2 2 := by simp [v, b3, p]
    have hv1 : v x' 1 = A p 1 2 / A p 2 2 := by simp [v, b3, p]
    have hmul_adj := Matrix.adjugate_mul (A p)
    have hrow0 : ∑ l : Fin 3, (A p).adjugate 0 l * A p l 2 = 0 := by
      have := congrFun (congrFun hmul_adj 0) 2
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using this
    have hrow1 : ∑ l : Fin 3, (A p).adjugate 1 l * A p l 2 = 0 := by
      have := congrFun (congrFun hmul_adj 1) 2
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using this
    have h22ne : A p 2 2 ≠ 0 := (h22_pos x').ne'
    constructor
    · have h1 := congrFun (congrFun hadj 0) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hv0, hv1, mul_one, one_mul, zero_mul, add_zero] at h1
      simp only [Fin.sum_univ_three] at hrow0
      rw [h1]; field_simp [h22ne]; linarith
    · have h1 := congrFun (congrFun hadj 1) 2
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        hv0, hv1, mul_one, one_mul, zero_mul, add_zero, zero_add] at h1
      simp only [Fin.sum_univ_three] at hrow1
      rw [h1]; field_simp [h22ne]; linarith
  rw [boxDiffeoPush_comp hD₂ hD₁]
  have hadj2 := adjugate_boxDiffeoPush hD₂ A₁ p
  rw [hΨ2_p, hJ₂ x' hx'] at hadj2
  simp only [iterDirDerivR]
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrFun (congrFun hadj2 0) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, one_mul, zero_mul, add_zero, hA1_02.1] at h1
    exact h1
  · have h1 := congrFun (congrFun hadj2 1) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, one_mul, zero_mul, add_zero, zero_add, hA1_02.2] at h1
    exact h1
  · have h1 := congrFun (congrFun hadj2 2) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, zero_mul, add_zero, zero_add] at h1
    rw [h1]
    have hpos := hA1_adj22_pos x'
    have hsq : s x' * ((A₁ p).adjugate 2 2 * s x') = 1 := by
      dsimp only [s, p]
      have hs2 : Real.sqrt ((A₁ (pt3 x' (-L / 2))).adjugate 2 2) ^ 2 =
          (A₁ (pt3 x' (-L / 2))).adjugate 2 2 := Real.sq_sqrt hpos.le
      calc (Real.sqrt ((A₁ (pt3 x' (-L / 2))).adjugate 2 2))⁻¹ *
            ((A₁ (pt3 x' (-L / 2))).adjugate 2 2 *
              (Real.sqrt ((A₁ (pt3 x' (-L / 2))).adjugate 2 2))⁻¹)
          = (A₁ (pt3 x' (-L / 2))).adjugate 2 2 /
              Real.sqrt ((A₁ (pt3 x' (-L / 2))).adjugate 2 2) ^ 2 := by ring
        _ = (A₁ (pt3 x' (-L / 2))).adjugate 2 2 / (A₁ (pt3 x' (-L / 2))).adjugate 2 2 := by
            rw [hs2]
        _ = 1 := div_self hpos.ne'
    linarith

private lemma iteratedDeriv_zero_fn (n : ℕ) : iteratedDeriv n (0 : ℝ → ℝ) = 0 := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have h0 : deriv (0 : ℝ → ℝ) = 0 := by funext x; exact deriv_const x (0 : ℝ)
    rw [h0, ih]

private lemma iteratedDeriv_pow_div_factorial_zero (k m : ℕ) :
    iteratedDeriv m (fun τ : ℝ => τ ^ k / (Nat.factorial k : ℝ)) 0 =
      if m = k then 1 else 0 := by
  have hpow : ∀ n : ℕ, iteratedDeriv n (fun τ : ℝ => τ ^ n) 0 = (Nat.factorial n : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ']
      have hd : deriv (fun τ : ℝ => τ ^ (n + 1)) = fun τ : ℝ => ((n + 1 : ℝ) * τ ^ n) := by
        funext τ; simp
      rw [hd, iteratedDeriv_const_mul_field, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
  by_cases hmk : m = k
  · subst hmk
    have hrew : (fun τ : ℝ => τ ^ m / (Nat.factorial m : ℝ)) =
        fun τ : ℝ => (Nat.factorial m : ℝ)⁻¹ * τ ^ m := funext fun τ => div_eq_inv_mul _ _
    simp only [↓reduceIte]
    rw [hrew, iteratedDeriv_const_mul_field, hpow m,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  · simp only [hmk, ↓reduceIte]
    rcases lt_or_gt_of_ne hmk with hlt | hgt
    · exact iteratedDeriv_eq_zero_of_abs_le_mul_pow
        ((contDiff_id.pow k).div_const _) one_pos zero_le_one (N := m) (fun τ hτ => by
          have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos k)
          change |τ ^ k / (Nat.factorial k : ℝ)| ≤ 1 * |τ| ^ (m + 1)
          rw [abs_div, abs_pow, abs_of_pos hfac_pos]
          have h1 : |τ| ^ k ≤ |τ| ^ (m + 1) := pow_le_pow_of_le_one (abs_nonneg τ) hτ (by omega)
          have h2 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) :=
            Nat.one_le_cast.mpr (Nat.factorial_pos k)
          calc |τ| ^ k / (Nat.factorial k : ℝ) ≤ |τ| ^ k / 1 :=
                div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) one_pos h2
            _ = |τ| ^ k := div_one _
            _ ≤ 1 * |τ| ^ (m + 1) := by linarith) m le_rfl
    · have hdeg : ∀ j : ℕ, iteratedDeriv (j + 1) (fun τ : ℝ => τ ^ j) = 0 := by
        intro j
        induction j with
        | zero =>
          rw [iteratedDeriv_succ']
          have h1 : (fun τ : ℝ => τ ^ 0) = fun _ => (1 : ℝ) := funext fun _ => pow_zero _
          have h2 : deriv (fun _ : ℝ => (1 : ℝ)) = 0 := by funext τ; simp
          rw [h1, h2]; exact iteratedDeriv_zero_fn 0
        | succ j ihj =>
          rw [iteratedDeriv_succ']
          have hd : deriv (fun τ : ℝ => τ ^ (j + 1)) = fun τ : ℝ => ((j + 1 : ℝ) * τ ^ j) := by
            funext τ; simp
          rw [hd]
          funext τ
          rw [iteratedDeriv_const_mul_field, ihj]; simp
      have hrew : (fun τ : ℝ => τ ^ k / (Nat.factorial k : ℝ)) =
          fun τ : ℝ => (Nat.factorial k : ℝ)⁻¹ * τ ^ k := funext fun τ => div_eq_inv_mul _ _
      rw [hrew, iteratedDeriv_const_mul_field]
      have hsplit : m = (m - (k + 1)) + (k + 1) := by omega
      have hzero : iteratedDeriv m (fun τ : ℝ => τ ^ k) 0 = 0 := by
        have hd_eq : (deriv^[k + 1] fun τ : ℝ => τ ^ k) = 0 := by
          rw [← iteratedDeriv_eq_iterate]; exact hdeg k
        rw [hsplit, iteratedDeriv_eq_iterate, Function.iterate_add_apply, hd_eq,
          ← iteratedDeriv_eq_iterate, iteratedDeriv_zero_fn]
        rfl
      rw [hzero, mul_zero]

/-- Local monomial patch diffeomorphism: for any `C^∞` vector field `cVec : R2 → R3` and `k ≥ 1`,
constructs a global `C^∞` boundary-fixing box diffeomorphism `(Φ, Ψ)` and depth `r_z > 0` such that
near every `p + τ • b3 2` (`x' ∈ B(x₀, δ)`, `|τ| < r_z / 2`),
`Ψ(y) = y + ((y 2 + L/2)^(k+1) / (k+1)!) • cVec(proj2 y)`. -/
private lemma exists_monomial_patch_diffeo {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) {x₀ : R2}
    (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {cVec : R2 → R3} (hcVec : ContDiff ℝ (⊤ : ℕ∞) cVec) {k : ℕ} (hk1 : 1 ≤ k) :
    ∃ (Φ Ψ : R3 → R3) (r_z : ℝ), IsGlobalBoxDiffeo L Φ Ψ ∧ 0 < r_z ∧
      ∀ x' ∈ Metric.ball x₀ δ, ∀ τ : ℝ, |τ| < r_z / 2 →
        Ψ =ᶠ[𝓝 (pt3 x' (-L / 2) + τ • b3 2)] fun y : R3 =>
          y + ((y 2 + L / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) • cVec (proj2 y) := by
  set R_b : ℝ := min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|)
  have hδR : δ < R_b := lt_min (by linarith) (by linarith)
  set δ₁ : ℝ := (δ + R_b) / 2
  have hδ1_gt : δ < δ₁ := by dsimp [δ₁]; linarith
  have hδ1_0 : |x₀ 0| + δ₁ < L / 2 := by
    have : R_b ≤ L / 2 - |x₀ 0| := min_le_left _ _; dsimp [δ₁]; linarith
  have hδ1_1 : |x₀ 1| + δ₁ < L / 2 := by
    have : R_b ≤ L / 2 - |x₀ 1| := min_le_right _ _; dsimp [δ₁]; linarith
  let β : ContDiffBump x₀ := ⟨δ, δ₁, hδ, hδ1_gt⟩
  let B : R3 → R3 := fun x => β (proj2 x) • cVec (proj2 x)
  have hB : ContDiff ℝ (⊤ : ℕ∞) B :=
    (β.contDiff.comp contDiff_proj2).smul (hcVec.comp contDiff_proj2)
  have hB_xy : ∀ x : R3, δ₁ ≤ ‖proj2 x - x₀‖ → B x = 0 := fun x hx => by
    have h0 : β (proj2 x) = 0 := β.zero_of_le_dist (by simpa [β, dist_eq_norm] using hx)
    simp [B, h0]
  have hB_bdd : ∃ M_B : ℝ, 0 < M_B ∧ ∀ x : R3, ‖B x‖ ≤ M_B ∧ ‖fderiv ℝ B x‖ ≤ M_B := by
    let B2 : R2 → R3 := fun y => β y • cVec y
    have hB2 : ContDiff ℝ (⊤ : ℕ∞) B2 := β.contDiff.smul hcVec
    set R2b := ‖x₀‖ + δ₁ + 1
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : R2) R2b).exists_bound_of_continuousOn
      hB2.continuous.continuousOn
    obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : R2) R2b).exists_bound_of_continuousOn
      (hB2.continuous_fderiv (by simp)).continuousOn
    refine ⟨max (max M1 M2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
    by_cases hy : ‖proj2 x‖ ≤ R2b
    · have hmem : proj2 x ∈ Metric.closedBall (0 : R2) R2b := by
        simpa [Metric.mem_closedBall] using hy
      have h1 : ‖B x‖ ≤ M1 := hM1 (proj2 x) hmem
      have hproj_clm : ∃ P : R3 →L[ℝ] R2, (∀ z, P z = proj2 z) ∧ ‖P‖ ≤ 1 := by
        let P : R3 →L[ℝ] R2 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (e2 0) +
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (e2 1)
        have hP_eq : ∀ z : R3, P z = proj2 z := fun z => by
          ext α; fin_cases α <;> simp [P, proj2, e2]
        refine ⟨P, hP_eq, ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_⟩
        have hsq : ‖P z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [hP_eq z, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_two, Fin.sum_univ_three, proj2, e2]
          nlinarith [sq_nonneg (z 2)]
        have hle : ‖P z‖ ≤ ‖z‖ := by
          have := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
        linarith
      obtain ⟨P, hP_eq, hP_norm⟩ := hproj_clm
      have hfd_B : fderiv ℝ B x = (fderiv ℝ B2 (proj2 x)).comp P := by
        have hcomp : B = B2 ∘ P := funext fun z => by simp [B, B2, hP_eq]
        rw [hcomp, fderiv_comp x (hB2.differentiable (by simp) _) P.differentiableAt,
          P.fderiv, hP_eq]
      have h2 : ‖fderiv ℝ B x‖ ≤ M2 := by
        rw [hfd_B]
        calc ‖(fderiv ℝ B2 (proj2 x)).comp P‖ ≤ ‖fderiv ℝ B2 (proj2 x)‖ * ‖P‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ M2 * 1 := mul_le_mul (hM2 _ hmem) hP_norm (norm_nonneg _)
                ((norm_nonneg _).trans (hM2 _ hmem))
          _ = M2 := mul_one _
      exact ⟨h1.trans ((le_max_left _ _).trans (le_max_left _ _)),
        h2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    · push Not at hy
      have hev : B =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isOpen_lt continuous_const (contDiff_proj2.continuous.norm)).mem_nhds hy]
          with z hz
        have hdist : δ₁ ≤ ‖proj2 z - x₀‖ := by
          have := norm_add_le (proj2 z - x₀) x₀
          rw [sub_add_cancel] at this; dsimp [R2b] at hz; linarith
        exact hB_xy z hdist
      have hBx : B x = 0 := hev.eq_of_nhds
      have hfd : fderiv ℝ B x = 0 := by rw [hev.fderiv_eq]; simp
      rw [hBx, hfd, norm_zero, norm_zero]
      exact ⟨zero_le_one.trans (le_max_right _ _), zero_le_one.trans (le_max_right _ _)⟩
  obtain ⟨M_B, hMB_pos, hMB⟩ := hB_bdd
  let χ₀ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hχ0_sm : ContDiff ℝ (⊤ : ℕ∞) (χ₀ : ℝ → ℝ) := χ₀.contDiff
  obtain ⟨Mχ0, hMχ0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (hχ0_sm.continuous_deriv (by simp)).continuousOn
  set M_χ : ℝ := max Mχ0 1
  have hMχ_pos : 0 < M_χ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hχ0_d : ∀ t : ℝ, |deriv χ₀ t| ≤ M_χ := fun t => by
    by_cases ht : |t| ≤ 2
    · exact (by simpa [Real.norm_eq_abs] using hMχ0 t (abs_le.mp ht) : |_| ≤ Mχ0).trans
        (le_max_left _ _)
    · push Not at ht
      have hev : (χ₀ : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with u hu
        exact χ₀.zero_of_le_dist (by simpa [χ₀, dist_zero_right, Real.norm_eq_abs] using
          (by linarith : (1 : ℝ) ≤ |u|))
      rw [hev.deriv_eq, show deriv (0 : ℝ → ℝ) t = 0 from deriv_const t (0 : ℝ), abs_zero]
      exact hMχ_pos.le
  set gap : ℝ := min (L / 3) (min 1 (min ((L / 2 - |x₀ 0| - δ₁) / (2 * M_B))
    (min ((L / 2 - |x₀ 1| - δ₁) / (2 * M_B))
      (min (1 / (2 * M_B)) (1 / (12 * M_B * (M_χ + 2)))))))
  have hgap : 0 < gap := lt_min (by positivity) (lt_min one_pos
    (lt_min (div_pos (by linarith) (by positivity))
      (lt_min (div_pos (by linarith) (by positivity))
        (lt_min (by positivity) (by positivity)))))
  set r_z : ℝ := gap
  have hrz : 0 < r_z := hgap
  have hrzL : r_z ≤ L / 3 := min_le_left _ _
  have hrz1 : r_z ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let φ_rz : ℝ → ℝ := fun z => χ₀ (z / r_z) * (z ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
  have hφ_rz : ContDiff ℝ (⊤ : ℕ∞) φ_rz :=
    (hχ0_sm.comp (contDiff_id.div_const r_z)).mul ((contDiff_id.pow (k + 1)).div_const _)
  have hφ_supp : ∀ z : ℝ, r_z ≤ |z| → φ_rz z = 0 := fun z hz => by
    have h1 : (1 : ℝ) ≤ |z| / |r_z| := by
      rw [abs_of_pos hrz, one_le_div hrz]; exact hz
    have h0 : χ₀ (z / r_z) = 0 :=
      χ₀.zero_of_le_dist (by simpa [χ₀, dist_zero_right, Real.norm_eq_abs, abs_div] using h1)
    simp [φ_rz, h0]
  have hφ_val : ∀ z : ℝ, |φ_rz z| ≤ r_z * |z| ∧ |φ_rz z| ≤ r_z := fun z => by
    by_cases hz : r_z ≤ |z|
    · rw [hφ_supp z hz, abs_zero]; exact ⟨by positivity, hrz.le⟩
    · push Not at hz
      have hχ1 : |χ₀ (z / r_z)| ≤ 1 := by rw [abs_of_nonneg (χ₀.nonneg' _)]; exact χ₀.le_one
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos (k + 1))
      have hpow1 : |z| ^ (k + 1) ≤ r_z * |z| := by
        rw [pow_succ]
        have hzk : |z| ^ k ≤ r_z := by
          calc |z| ^ k ≤ r_z ^ k := pow_le_pow_left₀ (abs_nonneg _) hz.le k
            _ ≤ r_z ^ 1 := pow_le_pow_of_le_one hrz.le hrz1 hk1
            _ = r_z := pow_one _
        exact mul_le_mul_of_nonneg_right hzk (abs_nonneg _)
      have hle : |φ_rz z| ≤ |z| ^ (k + 1) := by
        dsimp only [φ_rz]
        have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
        rw [abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos]
        calc |χ₀ (z / r_z)| * (|z| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            ≤ 1 * (|z| ^ (k + 1) / 1) :=
              mul_le_mul hχ1 (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) one_pos hfac1)
                (by positivity) zero_le_one
          _ = |z| ^ (k + 1) := by ring
      exact ⟨hle.trans hpow1, hle.trans (hpow1.trans (by nlinarith))⟩
  have hφ_deriv : ∀ z : ℝ, |deriv φ_rz z| ≤ (M_χ + 1) * r_z := fun z => by
    by_cases hz : r_z < |z|
    · have hev : φ_rz =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hz] with u hu
        exact hφ_supp u hu.le
      rw [hev.deriv_eq, show deriv (0 : ℝ → ℝ) z = 0 from deriv_const z (0 : ℝ), abs_zero]
      positivity
    · push Not at hz
      have hd1 : HasDerivAt (fun u => χ₀ (u / r_z)) (deriv χ₀ (z / r_z) / r_z) z := by
        have h1 : HasDerivAt (fun u => u / r_z) (1 / r_z) z :=
          (hasDerivAt_id z).div_const r_z
        have h2 := (hχ0_sm.differentiable (by simp) (z / r_z)).hasDerivAt.comp z h1
        exact h2.congr_deriv (by ring)
      have hd2 : HasDerivAt (fun u => u ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          (z ^ k / (Nat.factorial k : ℝ)) z := by
        have h1 := (hasDerivAt_pow (k + 1) z).div_const (Nat.factorial (k + 1) : ℝ)
        refine h1.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
      have hφ_eq : φ_rz = (fun u => χ₀ (u / r_z)) *
          (fun u => u ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) := rfl
      rw [hφ_eq, (hd1.mul hd2).deriv]
      have hχ1 : |χ₀ (z / r_z)| ≤ 1 := by rw [abs_of_nonneg (χ₀.nonneg' _)]; exact χ₀.le_one
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos (k + 1))
      have hfac0 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos k)
      have hzk : |z| ^ k ≤ r_z :=
        (pow_le_pow_left₀ (abs_nonneg _) hz k).trans
          ((pow_le_pow_of_le_one hrz.le hrz1 hk1).trans_eq (pow_one _))
      have ht1 : |(deriv χ₀ (z / r_z) / r_z) *
          (z ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))| ≤ M_χ * r_z := by
        have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
        rw [abs_mul, abs_div, abs_div, abs_of_pos hrz, abs_pow, abs_of_pos hfac_pos]
        have h1 : |z| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ r_z * r_z := by
          have : |z| ^ (k + 1) ≤ r_z * r_z := by
            rw [pow_succ]; exact mul_le_mul hzk hz (abs_nonneg _) hrz.le
          exact (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) one_pos hfac1).trans
            (by simpa using this)
        calc |deriv χ₀ (z / r_z)| / r_z * (|z| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
            ≤ (M_χ / r_z) * (r_z * r_z) :=
              mul_le_mul (div_le_div_of_nonneg_right (hχ0_d _) hrz.le) h1 (by positivity)
                (by positivity)
          _ = M_χ * r_z := by field_simp [hrz.ne']
      have ht2 : |χ₀ (z / r_z) * (z ^ k / (Nat.factorial k : ℝ))| ≤ r_z := by
        have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos k)
        rw [abs_mul, abs_div, abs_pow, abs_of_pos hfac_pos]
        calc |χ₀ (z / r_z)| * (|z| ^ k / (Nat.factorial k : ℝ))
            ≤ 1 * (r_z / 1) :=
              mul_le_mul hχ1 (div_le_div₀ hrz.le hzk one_pos hfac0) (by positivity) zero_le_one
          _ = r_z := by ring
      exact (abs_add_le _ _).trans (by linarith)
  let F : R3 → R3 := fun x => φ_rz (x 2 + L / 2) • B x
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (hφ_rz.comp ((contDiff_coord3 2).add contDiff_const)).smul hB
  have hF_d : ∀ x : R3, ‖fderiv ℝ F x‖ ≤ 1 / 12 := fun x => by
    have h1 : HasFDerivAt (fun y : R3 => φ_rz (y 2 + L / 2))
        (deriv φ_rz (x 2 + L / 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
      have hz : HasFDerivAt (fun y : R3 => y 2 + L / 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.add_const (L / 2)
      exact (hφ_rz.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x hz
    have hsm := h1.smul (hB.differentiable (by simp) x).hasFDerivAt
    have hF_eq : F = (fun y : R3 => φ_rz (y 2 + L / 2)) • B := rfl
    rw [hF_eq, hsm.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have hproj2_u : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) u = u 2 := rfl
    rw [hproj2_u]
    have ht1 : ‖φ_rz (x 2 + L / 2) • fderiv ℝ B x u‖ ≤ r_z * M_B * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |φ_rz (x 2 + L / 2)| * ‖fderiv ℝ B x u‖
          ≤ r_z * (M_B * ‖u‖) := mul_le_mul (hφ_val _).2
            ((ContinuousLinearMap.le_opNorm _ u).trans
              (mul_le_mul_of_nonneg_right (hMB x).2 (norm_nonneg u)))
            (norm_nonneg _) hrz.le
        _ = r_z * M_B * ‖u‖ := by ring
    have ht2 : ‖(deriv φ_rz (x 2 + L / 2) * u 2) • B x‖ ≤ (M_χ + 1) * r_z * M_B * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hu2 : |u 2| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 2
      calc |deriv φ_rz (x 2 + L / 2)| * |u 2| * ‖B x‖
          ≤ ((M_χ + 1) * r_z) * ‖u‖ * M_B :=
            mul_le_mul (mul_le_mul (hφ_deriv _) hu2 (abs_nonneg _) (by positivity))
              (hMB x).1 (norm_nonneg _) (by positivity)
        _ = (M_χ + 1) * r_z * M_B * ‖u‖ := by ring
    have hrz_bound : r_z ≤ 1 / (12 * M_B * (M_χ + 2)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have hsum : (M_χ + 2) * r_z * M_B ≤ 1 / 12 := by
      have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 12 * M_B * (M_χ + 2))).mp hrz_bound
      linarith
    have htri := norm_add_le (φ_rz (x 2 + L / 2) • fderiv ℝ B x u)
      ((deriv φ_rz (x 2 + L / 2) * u 2) • B x)
    have hcoef : r_z * M_B * ‖u‖ + (M_χ + 1) * r_z * M_B * ‖u‖ =
        ((M_χ + 2) * r_z * M_B) * ‖u‖ := by ring
    calc ‖φ_rz (x 2 + L / 2) • fderiv ℝ B x u + (deriv φ_rz (x 2 + L / 2) * u 2) • B x‖
        ≤ ((M_χ + 2) * r_z * M_B) * ‖u‖ := by linarith
      _ ≤ (1 / 12) * ‖u‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg u)
  have hF_xy : ∀ x : R3,
      |F x 0| ≤ (L / 2 - |x₀ 0| - δ₁) / 2 ∧ |F x 1| ≤ (L / 2 - |x₀ 1| - δ₁) / 2 := fun x => by
    have hnorm : ‖F x‖ ≤ r_z * M_B := by
      dsimp only [F]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hφ_val _).2 (hMB x).1 (norm_nonneg _) hrz.le
    have h0 : |F x 0| ≤ r_z * M_B :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F x) 0 : |_| ≤ ‖F x‖).trans hnorm
    have h1 : |F x 1| ≤ r_z * M_B :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F x) 1 : |_| ≤ ‖F x‖).trans hnorm
    have hr0 : r_z ≤ (L / 2 - |x₀ 0| - δ₁) / (2 * M_B) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr1 : r_z ≤ (L / 2 - |x₀ 1| - δ₁) / (2 * M_B) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_B)] at hr0 hr1
    exact ⟨by linarith, by linarith⟩
  have hF_z : ∀ x : R3, |F x 2| ≤ (1 / 2) * |x 2 + L / 2| := fun x => by
    have hnorm : ‖F x‖ ≤ r_z * |x 2 + L / 2| * M_B := by
      dsimp only [F]; rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hφ_val _).1 (hMB x).1 (norm_nonneg _) (by positivity)
    have h2 : |F x 2| ≤ r_z * M_B * |x 2 + L / 2| := by
      have := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F x) 2 : |_| ≤ ‖F x‖).trans
        hnorm
      linarith
    have hr2 : r_z ≤ 1 / (2 * M_B) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M_B)] at hr2
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  obtain ⟨Φ, hD⟩ := globalBoxDiffeo_of_patch_pert hL hδ hδ1_gt hδ1_0 hδ1_1 hrz hrzL hF
    (fun x hx => by simp [F, hB_xy x hx])
    (fun x hx => by simp [F, hφ_supp _ hx])
    (fun x hx => by simp [F, φ_rz, hx])
    hF_xy hF_z hF_d
  refine ⟨Φ, fun x => x + F x, r_z, hD, hrz, fun x' hx' τ hτ => ?_⟩
  set p := pt3 x' (-L / 2)
  let q : ℝ → R3 := fun s => p + s • b3 2
  have hnb1 : {y : R3 | proj2 y ∈ Metric.ball x₀ δ} ∈ 𝓝 (q τ) := by
    refine (Metric.isOpen_ball.preimage contDiff_proj2.continuous).mem_nhds ?_
    have hqp : proj2 (q τ) = x' := by ext α; fin_cases α <;> simp [q, p, pt3, proj2, b3, e2]
    change proj2 (q τ) ∈ Metric.ball x₀ δ
    rwa [hqp]
  have hnb2 : {y : R3 | |y 2 + L / 2| < r_z / 2} ∈ 𝓝 (q τ) := by
    refine (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.add
      continuous_const).abs) continuous_const).mem_nhds ?_
    have hq2 : q τ 2 + L / 2 = τ := by simp [q, p, pt3, b3]; ring
    change |q τ 2 + L / 2| < r_z / 2
    rwa [hq2]
  filter_upwards [Filter.inter_mem hnb1 hnb2] with y ⟨hy1, hy2⟩
  have hβ1 : β (proj2 y) = 1 := β.one_of_mem_closedBall (Metric.ball_subset_closedBall hy1)
  have hχ1 : χ₀ ((y 2 + L / 2) / r_z) = 1 := χ₀.one_of_mem_closedBall (by
    change |y 2 + L / 2| < r_z / 2 at hy2
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, χ₀, abs_div,
      abs_of_pos hrz]
    rw [div_le_iff₀ hrz]; linarith)
  simp [F, φ_rz, B, hβ1, hχ1]

/-- Exact order-`m` (`m ≤ k`) normal-derivative shift formula for the adjugate pushforward under a
local monomial patch diffeomorphism `Ψ(y) = y + (z^(k+1)/(k+1)!) • cVec(proj2 y)`. -/
private lemma monomial_diffeo_adjugate_deriv_shift {L r_z : ℝ} {x' : R2} {k : ℕ} (hk1 : 1 ≤ k)
    (hrz : 0 < r_z) {Φ Ψ : R3 → R3} (hD : IsGlobalBoxDiffeo L Φ Ψ)
    {cVec : R2 → R3} (hcVec : ContDiff ℝ (⊤ : ℕ∞) cVec)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hΨ_near : ∀ τ : ℝ, |τ| < r_z / 2 →
      Ψ =ᶠ[𝓝 (pt3 x' (-L / 2) + τ • b3 2)] fun y : R3 =>
        y + ((y 2 + L / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) • cVec (proj2 y)) :
    let p := pt3 x' (-L / 2)
    let M₁ : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if j = 2 then cVec x' i else 0
    ∀ i j : Fin 3, ∀ m ≤ k,
      iterDirDerivR 2 m (fun x => (boxDiffeoPush Φ Ψ A x).adjugate i j) p =
        iterDirDerivR 2 m (fun x => (A x).adjugate i j) p +
          if m = k then (M₁ᵀ * (A p).adjugate + (A p).adjugate * M₁) i j else 0 := by
  intro p M₁
  let q : ℝ → R3 := fun τ => p + τ • b3 2
  have hq_sm : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hAt : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => boxDiffeoPush Φ Ψ A x i j) :=
    contDiff_boxDiffeoPush hD hA
  let M₂ : Matrix (Fin 3) (Fin 3) ℝ := clmToMat (fderiv ℝ (fun y : R3 => cVec (proj2 y)) p)
  have hΨ_q : ∀ τ : ℝ, |τ| ≤ r_z / 4 →
      Ψ (q τ) = q τ + (τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) • cVec x' := fun τ hτ => by
    have h1 : Ψ (q τ) = q τ +
        ((q τ 2 + L / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) • cVec (proj2 (q τ)) :=
      (hΨ_near τ (by linarith)).eq_of_nhds
    have hq2 : q τ 2 + L / 2 = τ := by simp [q, p, pt3, b3]; ring
    have hqp : proj2 (q τ) = x' := by ext α; fin_cases α <;> simp [q, p, pt3, proj2, b3, e2]
    rwa [hq2, hqp] at h1
  have hK_q : ∀ τ : ℝ, |τ| ≤ r_z / 4 →
      clmToMat (fderiv ℝ Ψ (q τ)) =
        1 + (τ ^ k / (Nat.factorial k : ℝ)) • M₁ +
          (τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) • M₂ := fun τ hτ => by
    have hev := hΨ_near τ (by linarith)
    have hq2 : q τ 2 + L / 2 = τ := by simp [q, p, pt3, b3]; ring
    have hqp : proj2 (q τ) = x' := by ext α; fin_cases α <;> simp [q, p, pt3, proj2, b3, e2]
    have hfd_c : fderiv ℝ (fun y : R3 => cVec (proj2 y)) (q τ) =
        fderiv ℝ (fun y : R3 => cVec (proj2 y)) p := by
      have hshift : (fun y : R3 => cVec (proj2 y)) =
          (fun y : R3 => cVec (proj2 y)) ∘ (fun y : R3 => y - τ • b3 2) := by
        funext y
        have hpy : proj2 (y - τ • b3 2) = proj2 y := by
          ext α; fin_cases α <;> simp [proj2, b3, e2]
        dsimp only [Function.comp_apply]
        rw [hpy]
      conv_lhs => rw [hshift]
      have hd1 : DifferentiableAt ℝ (fun y : R3 => cVec (proj2 y)) (q τ - τ • b3 2) :=
        (hcVec.comp contDiff_proj2).differentiable (by simp) _
      have hd2 : HasFDerivAt (fun y : R3 => y - τ • b3 2) (ContinuousLinearMap.id ℝ R3) (q τ) :=
        (hasFDerivAt_id (q τ)).sub_const _
      rw [fderiv_comp (q τ) hd1 hd2.differentiableAt, hd2.fderiv, ContinuousLinearMap.comp_id]
      have : q τ - τ • b3 2 = p := by simp [q]
      rw [this]
    have hfd_pow : HasFDerivAt
        (fun y : R3 => (y 2 + L / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
        ((τ ^ k / (Nat.factorial k : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (q τ) := by
      have hz : HasFDerivAt (fun y : R3 => y 2 + L / 2)
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) (q τ) := by
        simpa using (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.add_const (L / 2)
      have h1 : HasDerivAt (fun u : ℝ => u ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          (τ ^ k / (Nat.factorial k : ℝ)) (q τ 2 + L / 2) := by
        rw [hq2]
        have h2 := (hasDerivAt_pow (k + 1) τ).div_const (Nat.factorial (k + 1) : ℝ)
        refine h2.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]
      exact h1.comp_hasFDerivAt (q τ) hz
    have hfd_rhs : HasFDerivAt
        (fun y : R3 => y + ((y 2 + L / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) •
          cVec (proj2 y))
        (ContinuousLinearMap.id ℝ R3 +
          (((τ ^ k / (Nat.factorial k : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
              (cVec x') +
            (τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) •
              fderiv ℝ (fun y : R3 => cVec (proj2 y)) p)) (q τ) := by
      have hsm : HasFDerivAt
          (fun y : R3 => ((y 2 + L / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) • cVec (proj2 y))
          (((q τ 2 + L / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) •
              fderiv ℝ (fun y : R3 => cVec (proj2 y)) (q τ) +
            ((τ ^ k / (Nat.factorial k : ℝ)) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
              (cVec (proj2 (q τ)))) (q τ) :=
        hfd_pow.smul
          ((hcVec.comp contDiff_proj2).differentiable (by simp) (q τ)).hasFDerivAt
      rw [hq2, hqp, hfd_c] at hsm
      exact (hasFDerivAt_id (q τ)).add (by simpa [add_comm] using hsm)
    rw [hev.fderiv_eq, hfd_rhs.fderiv]
    ext i j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
    simp only [clmToMat, smul_eq_mul, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, M₁, M₂]
    fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.proj]; ring
  set r₄ : ℝ := min (r_z / 4) 1
  have hr₄ : 0 < r₄ := lt_min (by positivity) one_pos
  have hr₄_1 : r₄ ≤ 1 := min_le_right _ _
  have hr₄_z : r₄ ≤ r_z / 4 := min_le_left _ _
  set R_g : ℝ := 1 + ‖cVec x'‖
  have hLg : ∃ L_g : ℝ, 0 ≤ L_g ∧ ∀ i j : Fin 3,
      ∀ y ∈ Metric.closedBall p R_g, ∀ z ∈ Metric.closedBall p R_g,
        |(A y).adjugate i j| ≤ L_g ∧ |(A y).adjugate i j - (A z).adjugate i j| ≤ L_g * ‖y - z‖ := by
    have hpt_g : ∀ i j : Fin 3, ∃ m : ℝ, 0 ≤ m ∧
        ∀ y ∈ Metric.closedBall p R_g, ∀ z ∈ Metric.closedBall p R_g,
          |(A y).adjugate i j| ≤ m ∧ |(A y).adjugate i j - (A z).adjugate i j| ≤ m * ‖y - z‖ :=
      fun i j => by
        obtain ⟨m1, hm1⟩ := (isCompact_closedBall p R_g).exists_bound_of_continuousOn
          (contDiff_adjugate3 hA i j).continuous.continuousOn
        obtain ⟨m2, hm2⟩ := (isCompact_closedBall p R_g).exists_bound_of_continuousOn
          ((contDiff_adjugate3 hA i j).continuous_fderiv (by simp)).continuousOn
        refine ⟨max (max m1 m2) 0, le_max_right _ _, fun y hy z hz => ⟨?_, ?_⟩⟩
        · exact (by simpa [Real.norm_eq_abs] using hm1 y hy : |_| ≤ m1).trans
            ((le_max_left _ _).trans (le_max_left _ _))
        · have hlip := (convex_closedBall p R_g).norm_image_sub_le_of_norm_fderiv_le
            (fun u _ => (contDiff_adjugate3 hA i j).differentiable (by simp) u)
            (fun u hu => (hm2 u hu).trans
              ((le_max_right m1 m2).trans (le_max_left (max m1 m2) (0 : ℝ)))) hz hy
          simpa [Real.norm_eq_abs] using hlip
    choose m hm_nn hm using hpt_g
    refine ⟨∑ i : Fin 3, ∑ j : Fin 3, m i j,
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hm_nn i j,
      fun i j y hy z hz => ?_⟩
    have hle : m i j ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, m i' j' :=
      (Finset.single_le_sum (fun j' _ => hm_nn i j') (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hm_nn i' j')
          (Finset.mem_univ i))
    exact ⟨(hm i j y hy z hz).1.trans hle,
      (hm i j y hy z hz).2.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩
  obtain ⟨L_g, hLg_nn, hLg_bd⟩ := hLg
  set D_m : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, (|M₁ i j| + |M₂ i j|)
  have hDm_ge1 : 1 ≤ D_m := by
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, (|M₁ i j| + |M₂ i j|) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    linarith
  have hDm_pos : 0 < D_m := lt_of_lt_of_le one_pos hDm_ge1
  have hM1_le : ∀ i j : Fin 3, |M₁ i j| ≤ D_m := fun i j => by
    have h1 : |M₁ i j| ≤ |M₁ i j| + |M₂ i j| := le_add_of_nonneg_right (abs_nonneg _)
    have h2 : |M₁ i j| + |M₂ i j| ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, (|M₁ i' j'| + |M₂ i' j'|) :=
      (Finset.single_le_sum (f := fun j' => |M₁ i j'| + |M₂ i j'|)
          (fun j' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j' : Fin 3, (|M₁ i' j'| + |M₂ i' j'|))
          (fun i' _ => Finset.sum_nonneg fun j' _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i))
    linarith
  have hM2_le : ∀ i j : Fin 3, |M₂ i j| ≤ D_m := fun i j => by
    have h1 : |M₂ i j| ≤ |M₁ i j| + |M₂ i j| := le_add_of_nonneg_left (abs_nonneg _)
    have h2 : |M₁ i j| + |M₂ i j| ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, (|M₁ i' j'| + |M₂ i' j'|) :=
      (Finset.single_le_sum (f := fun j' => |M₁ i j'| + |M₂ i j'|)
          (fun j' _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j' : Fin 3, (|M₁ i' j'| + |M₂ i' j'|))
          (fun i' _ => Finset.sum_nonneg fun j' _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ i))
    linarith
  have hdiff_O : ∀ i j : Fin 3, ∃ C_d : ℝ, 0 ≤ C_d ∧ ∀ τ : ℝ, |τ| ≤ r₄ →
      |(boxDiffeoPush Φ Ψ A (q τ)).adjugate i j - (A (q τ)).adjugate i j -
          (τ ^ k / (Nat.factorial k : ℝ)) *
            ((M₁ᵀ * (A p).adjugate + (A p).adjugate * M₁) i j)| ≤
        C_d * |τ| ^ (k + 1) := by
    intro i j
    set C_d : ℝ := 9 * (9 * D_m ^ 2 * L_g * (‖cVec x'‖ + 1) + 6 * D_m ^ 2 * L_g)
    refine ⟨C_d, by positivity, fun τ hτ => ?_⟩
    have hτ1 : |τ| ≤ 1 := hτ.trans hr₄_1
    have hτz : |τ| ≤ r_z / 4 := hτ.trans hr₄_z
    have hq_mem : q τ ∈ Metric.closedBall p R_g := by
      simp only [Metric.mem_closedBall, dist_eq_norm, q, add_sub_cancel_left, norm_smul,
        b3.norm_eq_one 2, mul_one, Real.norm_eq_abs]
      dsimp [R_g]; linarith [norm_nonneg (cVec x')]
    have hΨq_eq := hΨ_q τ hτz
    have hΨ_sub : ‖Ψ (q τ) - q τ‖ ≤ ‖cVec x'‖ * |τ| ^ (k + 1) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
      rw [hΨq_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos hfac_pos]
      have hfac : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos (k + 1))
      have h1 : |τ| ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ |τ| ^ (k + 1) := by
        simpa using div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg τ) (k + 1)) one_pos hfac
      nlinarith [norm_nonneg (cVec x')]
    have hΨ_mem : Ψ (q τ) ∈ Metric.closedBall p R_g := by
      simp only [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖Ψ (q τ) - p‖ ≤ ‖Ψ (q τ) - q τ‖ + ‖q τ - p‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (Ψ (q τ) - q τ) (q τ - p)
      have h2 : |τ| ^ (k + 1) ≤ 1 := pow_le_one₀ (abs_nonneg _) hτ1
      have h3 : ‖q τ - p‖ = |τ| := by
        simp [q, norm_smul, Real.norm_eq_abs]
      have h4 : ‖cVec x'‖ * |τ| ^ (k + 1) ≤ ‖cVec x'‖ := by nlinarith [norm_nonneg (cVec x')]
      dsimp [R_g]; linarith
    have hp_mem : p ∈ Metric.closedBall p R_g :=
      Metric.mem_closedBall_self (by dsimp [R_g]; positivity)
    set α1 : ℝ := τ ^ k / (Nat.factorial k : ℝ)
    set α2 : ℝ := τ ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)
    have hα1 : |α1| ≤ |τ| ^ k := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      dsimp only [α1]; rw [abs_div, abs_pow, abs_of_pos hfac_pos]
      simpa using div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg τ) k) one_pos
        (Nat.one_le_cast.mpr (Nat.factorial_pos k))
    have hα1_1 : |α1| ≤ 1 := hα1.trans (pow_le_one₀ (abs_nonneg _) hτ1)
    have hα2 : |α2| ≤ |τ| ^ (k + 1) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
      dsimp only [α2]; rw [abs_div, abs_pow, abs_of_pos hfac_pos]
      simpa using div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg τ) (k + 1)) one_pos
        (Nat.one_le_cast.mpr (Nat.factorial_pos (k + 1)))
    have hα2_1 : |α2| ≤ 1 := hα2.trans (pow_le_one₀ (abs_nonneg _) hτ1)
    have hK := hK_q τ hτz
    set K := clmToMat (fderiv ℝ Ψ (q τ))
    set K0 : Matrix (Fin 3) (Fin 3) ℝ := 1 + α1 • M₁
    have hK_eq : K = K0 + α2 • M₂ := hK
    have hK_bd : ∀ a b : Fin 3, |K a b| ≤ 3 * D_m := fun a b => by
      rw [hK_eq]
      simp only [K0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) a b| ≤ 1 := by
        by_cases h : a = b <;> simp [Matrix.one_apply, h]
      have h2 : |α1 * M₁ a b| ≤ D_m := by
        rw [abs_mul]; exact (mul_le_mul hα1_1 (hM1_le a b) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have h3 : |α2 * M₂ a b| ≤ D_m := by
        rw [abs_mul]; exact (mul_le_mul hα2_1 (hM2_le a b) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have h4 := (abs_add_le ((1 : Matrix (Fin 3) (Fin 3) ℝ) a b + α1 * M₁ a b)
        (α2 * M₂ a b)).trans (add_le_add (abs_add_le ((1 : Matrix (Fin 3) (Fin 3) ℝ) a b)
          (α1 * M₁ a b)) h3)
      linarith
    have hK0_bd : ∀ a b : Fin 3, |K0 a b| ≤ 2 * D_m := fun a b => by
      simp only [K0, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have h1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) a b| ≤ 1 := by
        by_cases h : a = b <;> simp [Matrix.one_apply, h]
      have h2 : |α1 * M₁ a b| ≤ D_m := by
        rw [abs_mul]; exact (mul_le_mul hα1_1 (hM1_le a b) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      linarith [abs_add_le ((1 : Matrix (Fin 3) (Fin 3) ℝ) a b) (α1 * M₁ a b)]
    have hadj_push := congrFun (congrFun (adjugate_boxDiffeoPush hD A (q τ)) i) j
    rw [hadj_push]
    set gΨ := (A (Ψ (q τ))).adjugate
    set gq := (A (q τ)).adjugate
    set gp := (A p).adjugate
    have hterm_eq : (Kᵀ * gΨ * K) i j - gq i j - α1 * ((M₁ᵀ * gp + gp * M₁) i j) =
        ∑ a : Fin 3, ∑ b : Fin 3,
          (K a i * gΨ a b * K b j - K0 a i * gq a b * K0 b j +
            α1 ^ 2 * (M₁ a i * gq a b * M₁ b j) +
            α1 * (M₁ a i * (gq a b - gp a b) * (1 : Matrix (Fin 3) (Fin 3) ℝ) b j +
              (1 : Matrix (Fin 3) (Fin 3) ℝ) a i * (gq a b - gp a b) * M₁ b j)) := by
      have h1 : (Kᵀ * gΨ * K) i j = ∑ a : Fin 3, ∑ b : Fin 3, K a i * gΨ a b * K b j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have h2 : (K0ᵀ * gq * K0) i j = ∑ a : Fin 3, ∑ b : Fin 3, K0 a i * gq a b * K0 b j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have h3 : (K0ᵀ * gq * K0) i j =
          gq i j + α1 * ((M₁ᵀ * gq + gq * M₁) i j) + α1 ^ 2 * ((M₁ᵀ * gq * M₁) i j) := by
        have hm : K0ᵀ * gq * K0 =
            gq + α1 • (M₁ᵀ * gq + gq * M₁) + (α1 ^ 2) • (M₁ᵀ * gq * M₁) := by
          simp only [K0, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
            Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
            Matrix.mul_smul, smul_add, smul_smul, sq]
          abel
        have := congrFun (congrFun hm i) j
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
        linarith
      have h4 : (M₁ᵀ * gq * M₁) i j = ∑ a : Fin 3, ∑ b : Fin 3, M₁ a i * gq a b * M₁ b j := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have h5 : (M₁ᵀ * gq + gq * M₁) i j - (M₁ᵀ * gp + gp * M₁) i j =
          ∑ a : Fin 3, ∑ b : Fin 3,
            (M₁ a i * (gq a b - gp a b) * (1 : Matrix (Fin 3) (Fin 3) ℝ) b j +
              (1 : Matrix (Fin 3) (Fin 3) ℝ) a i * (gq a b - gp a b) * M₁ b j) := by
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three] <;> ring
      rw [h1]
      have hsub : (∑ a : Fin 3, ∑ b : Fin 3, K a i * gΨ a b * K b j) - gq i j -
          α1 * ((M₁ᵀ * gp + gp * M₁) i j) =
          ((∑ a : Fin 3, ∑ b : Fin 3, K a i * gΨ a b * K b j) - (K0ᵀ * gq * K0) i j) +
          α1 ^ 2 * ((M₁ᵀ * gq * M₁) i j) +
          α1 * ((M₁ᵀ * gq + gq * M₁) i j - (M₁ᵀ * gp + gp * M₁) i j) := by linarith [h3]
      rw [hsub, h2, h4, h5]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hterm_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ a b : Fin 3,
        |K a i * gΨ a b * K b j - K0 a i * gq a b * K0 b j +
          α1 ^ 2 * (M₁ a i * gq a b * M₁ b j) +
          α1 * (M₁ a i * (gq a b - gp a b) * (1 : Matrix (Fin 3) (Fin 3) ℝ) b j +
            (1 : Matrix (Fin 3) (Fin 3) ℝ) a i * (gq a b - gp a b) * M₁ b j)| ≤
        (9 * D_m ^ 2 * L_g * (‖cVec x'‖ + 1) + 6 * D_m ^ 2 * L_g) * |τ| ^ (k + 1) := fun a b => by
      have hgΨ_le : |gΨ a b| ≤ L_g := (hLg_bd a b _ hΨ_mem _ hp_mem).1
      have hgq_le : |gq a b| ≤ L_g := (hLg_bd a b _ hq_mem _ hp_mem).1
      have hgΨ_sub : |gΨ a b - gq a b| ≤ L_g * (‖cVec x'‖ * |τ| ^ (k + 1)) :=
        (hLg_bd a b _ hΨ_mem _ hq_mem).2.trans (mul_le_mul_of_nonneg_left hΨ_sub hLg_nn)
      have hgq_sub : |gq a b - gp a b| ≤ L_g * |τ| := by
        have := (hLg_bd a b _ hq_mem _ hp_mem).2
        have hqsub : ‖q τ - p‖ = |τ| := by
          simp [q, norm_smul, Real.norm_eq_abs]
        rwa [hqsub] at this
      have hK_diff : ∀ u v : Fin 3, |K u v - K0 u v| ≤ D_m * |τ| ^ (k + 1) := fun u v => by
        rw [hK_eq]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_mul]
        calc |α2| * |M₂ u v| ≤ |τ| ^ (k + 1) * D_m :=
              mul_le_mul hα2 (hM2_le u v) (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)
          _ = D_m * |τ| ^ (k + 1) := mul_comm _ _
      have hp1 : |K a i * gΨ a b * K b j - K0 a i * gq a b * K0 b j| ≤
          9 * D_m ^ 2 * L_g * (‖cVec x'‖ + 1) * |τ| ^ (k + 1) := by
        have hsplit : K a i * gΨ a b * K b j - K0 a i * gq a b * K0 b j =
            (K a i - K0 a i) * gΨ a b * K b j +
            K0 a i * (gΨ a b - gq a b) * K b j +
            K0 a i * gq a b * (K b j - K0 b j) := by ring
        rw [hsplit]
        have s1 : |(K a i - K0 a i) * gΨ a b * K b j| ≤
            3 * D_m ^ 2 * L_g * |τ| ^ (k + 1) := by
          rw [abs_mul, abs_mul]
          calc |K a i - K0 a i| * |gΨ a b| * |K b j|
              ≤ (D_m * |τ| ^ (k + 1)) * L_g * (3 * D_m) :=
                mul_le_mul (mul_le_mul (hK_diff a i) hgΨ_le (abs_nonneg _) (by positivity))
                  (hK_bd b j) (abs_nonneg _) (by positivity)
            _ = 3 * D_m ^ 2 * L_g * |τ| ^ (k + 1) := by ring
        have s2 : |K0 a i * (gΨ a b - gq a b) * K b j| ≤
            6 * D_m ^ 2 * L_g * ‖cVec x'‖ * |τ| ^ (k + 1) := by
          rw [abs_mul, abs_mul]
          calc |K0 a i| * |gΨ a b - gq a b| * |K b j|
              ≤ (2 * D_m) * (L_g * (‖cVec x'‖ * |τ| ^ (k + 1))) * (3 * D_m) :=
                mul_le_mul (mul_le_mul (hK0_bd a i) hgΨ_sub (abs_nonneg _) (by positivity))
                  (hK_bd b j) (abs_nonneg _) (by positivity)
            _ = 6 * D_m ^ 2 * L_g * ‖cVec x'‖ * |τ| ^ (k + 1) := by ring
        have s3 : |K0 a i * gq a b * (K b j - K0 b j)| ≤
            2 * D_m ^ 2 * L_g * |τ| ^ (k + 1) := by
          rw [abs_mul, abs_mul]
          calc |K0 a i| * |gq a b| * |K b j - K0 b j|
              ≤ (2 * D_m) * L_g * (D_m * |τ| ^ (k + 1)) :=
                mul_le_mul (mul_le_mul (hK0_bd a i) hgq_le (abs_nonneg _) (by positivity))
                  (hK_diff b j) (abs_nonneg _) (by positivity)
            _ = 2 * D_m ^ 2 * L_g * |τ| ^ (k + 1) := by ring
        have htri : |(K a i - K0 a i) * gΨ a b * K b j + K0 a i * (gΨ a b - gq a b) * K b j +
            K0 a i * gq a b * (K b j - K0 b j)| ≤
            |(K a i - K0 a i) * gΨ a b * K b j| + |K0 a i * (gΨ a b - gq a b) * K b j| +
            |K0 a i * gq a b * (K b j - K0 b j)| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        have hnn : 0 ≤ D_m ^ 2 * L_g * |τ| ^ (k + 1) := by positivity
        have hnn2 : 0 ≤ D_m ^ 2 * L_g * ‖cVec x'‖ * |τ| ^ (k + 1) := by positivity
        linarith
      have hp2 : |α1 ^ 2 * (M₁ a i * gq a b * M₁ b j)| ≤ D_m ^ 2 * L_g * |τ| ^ (k + 1) := by
        rw [abs_mul, abs_pow, abs_mul, abs_mul]
        have h2k : |α1| ^ 2 ≤ |τ| ^ (k + 1) := by
          calc |α1| ^ 2 ≤ (|τ| ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα1 2
            _ = |τ| ^ (k * 2) := (pow_mul _ _ _).symm
            _ ≤ |τ| ^ (k + 1) := pow_le_pow_of_le_one (abs_nonneg _) hτ1 (by omega)
        calc |α1| ^ 2 * (|M₁ a i| * |gq a b| * |M₁ b j|)
            ≤ |τ| ^ (k + 1) * (D_m * L_g * D_m) :=
              mul_le_mul h2k (mul_le_mul (mul_le_mul (hM1_le a i) hgq_le (abs_nonneg _) hDm_pos.le)
                (hM1_le b j) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
          _ = D_m ^ 2 * L_g * |τ| ^ (k + 1) := by ring
      have hp3 : |α1 * (M₁ a i * (gq a b - gp a b) * (1 : Matrix (Fin 3) (Fin 3) ℝ) b j +
            (1 : Matrix (Fin 3) (Fin 3) ℝ) a i * (gq a b - gp a b) * M₁ b j)| ≤
          2 * D_m ^ 2 * L_g * |τ| ^ (k + 1) := by
        rw [abs_mul]
        have h1b : |(1 : Matrix (Fin 3) (Fin 3) ℝ) b j| ≤ D_m := by
          have h1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) b j| ≤ 1 := by
            by_cases h : b = j <;> simp [Matrix.one_apply, h]
          linarith
        have h1a : |(1 : Matrix (Fin 3) (Fin 3) ℝ) a i| ≤ D_m := by
          have h1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) a i| ≤ 1 := by
            by_cases h : a = i <;> simp [Matrix.one_apply, h]
          linarith
        have ht1 : |M₁ a i * (gq a b - gp a b) * (1 : Matrix (Fin 3) (Fin 3) ℝ) b j| ≤
            D_m ^ 2 * L_g * |τ| := by
          rw [abs_mul, abs_mul]
          calc |M₁ a i| * |gq a b - gp a b| * |(1 : Matrix (Fin 3) (Fin 3) ℝ) b j|
              ≤ D_m * (L_g * |τ|) * D_m :=
                mul_le_mul (mul_le_mul (hM1_le a i) hgq_sub (abs_nonneg _) hDm_pos.le)
                  h1b (abs_nonneg _) (by positivity)
            _ = D_m ^ 2 * L_g * |τ| := by ring
        have ht2 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) a i * (gq a b - gp a b) * M₁ b j| ≤
            D_m ^ 2 * L_g * |τ| := by
          rw [abs_mul, abs_mul]
          calc |(1 : Matrix (Fin 3) (Fin 3) ℝ) a i| * |gq a b - gp a b| * |M₁ b j|
              ≤ D_m * (L_g * |τ|) * D_m :=
                mul_le_mul (mul_le_mul h1a hgq_sub (abs_nonneg _) hDm_pos.le)
                  (hM1_le b j) (abs_nonneg _) (by positivity)
            _ = D_m ^ 2 * L_g * |τ| := by ring
        calc |α1| * |M₁ a i * (gq a b - gp a b) * (1 : Matrix (Fin 3) (Fin 3) ℝ) b j +
              (1 : Matrix (Fin 3) (Fin 3) ℝ) a i * (gq a b - gp a b) * M₁ b j|
            ≤ |τ| ^ k * (2 * D_m ^ 2 * L_g * |τ|) :=
              mul_le_mul hα1 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
          _ = 2 * D_m ^ 2 * L_g * |τ| ^ (k + 1) := by rw [pow_succ]; ring
      have hnn : 0 ≤ D_m ^ 2 * L_g * |τ| ^ (k + 1) := by positivity
      exact (abs_add_le _ _).trans
        ((add_le_add ((abs_add_le _ _).trans (add_le_add hp1 hp2)) hp3).trans (by linarith))
    calc ∑ a : Fin 3, |∑ b : Fin 3, _|
        ≤ ∑ a : Fin 3, ∑ b : Fin 3,
            (9 * D_m ^ 2 * L_g * (‖cVec x'‖ + 1) + 6 * D_m ^ 2 * L_g) * |τ| ^ (k + 1) :=
          Finset.sum_le_sum fun a _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => hper a b)
      _ = C_d * |τ| ^ (k + 1) := by simp [C_d]; ring
  intro i j m hm
  obtain ⟨C_d, hCd_nn, hCd⟩ := hdiff_O i j
  set c_ij := (M₁ᵀ * (A p).adjugate + (A p).adjugate * M₁) i j
  have hsm1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => (boxDiffeoPush Φ Ψ A (q τ)).adjugate i j) :=
    (contDiff_adjugate3 hAt i j).comp hq_sm
  have hsm2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => (A (q τ)).adjugate i j) :=
    (contDiff_adjugate3 hA i j).comp hq_sm
  have hsm3 : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => (τ ^ k / (Nat.factorial k : ℝ)) * c_ij) :=
    ((contDiff_id.pow k).div_const _).mul contDiff_const
  have hvan := iteratedDeriv_eq_zero_of_abs_le_mul_pow ((hsm1.sub hsm2).sub hsm3) hr₄ hCd_nn
    hCd m hm
  have hsub1 : iteratedDeriv m (fun τ => ((boxDiffeoPush Φ Ψ A (q τ)).adjugate i j -
      (A (q τ)).adjugate i j) - (τ ^ k / (Nat.factorial k : ℝ)) * c_ij) 0 =
      iteratedDeriv m (fun τ => (boxDiffeoPush Φ Ψ A (q τ)).adjugate i j) 0 -
      iteratedDeriv m (fun τ => (A (q τ)).adjugate i j) 0 -
      iteratedDeriv m (fun τ => (τ ^ k / (Nat.factorial k : ℝ)) * c_ij) 0 := by
    rw [iteratedDeriv_fun_sub ((hsm1.sub hsm2).contDiffAt.of_le (by simp))
          (hsm3.contDiffAt.of_le (by simp)),
        iteratedDeriv_fun_sub (hsm1.contDiffAt.of_le (by simp))
          (hsm2.contDiffAt.of_le (by simp))]
  have hterm3 : iteratedDeriv m (fun τ => (τ ^ k / (Nat.factorial k : ℝ)) * c_ij) 0 =
      if m = k then c_ij else 0 := by
    have hcomm : (fun τ : ℝ => (τ ^ k / (Nat.factorial k : ℝ)) * c_ij) =
        fun τ => c_ij * (τ ^ k / (Nat.factorial k : ℝ)) := funext fun τ => mul_comm _ _
    rw [hcomm, iteratedDeriv_const_mul_field, iteratedDeriv_pow_div_factorial_zero k m]
    split_ifs <;> simp
  have h1 := iteratedDeriv_comp_line 2 m (contDiff_adjugate3 hAt i j) p 0
  have h2 := iteratedDeriv_comp_line 2 m (contDiff_adjugate3 hA i j) p 0
  simp only [zero_smul, add_zero] at h1 h2
  rw [← h1, ← h2]
  change iteratedDeriv m (fun τ => (boxDiffeoPush Φ Ψ A (q τ)).adjugate i j) 0 =
    iteratedDeriv m (fun τ => (A (q τ)).adjugate i j) 0 + if m = k then c_ij else 0
  linarith [hvan, hsub1, hterm3]

/-- **Order `k - 1 → k` Inductive Diffeomorphism (`exists_step_bdryNormal_diffeo_3D`):**
given any smooth uniformly elliptic conductivity `A` already in order-`(k - 1)` boundary-normal
gauge on `B(x₀, δ) × {-L/2}` (`k ≥ 1`), constructs a single monomial global `C^∞` boundary-fixing
box diffeomorphism `(Φ, Ψ)` making `Φ_* A` satisfy order-`k` boundary-normal gauge on
`B(x₀, δ) × {-L/2}` while preserving orders `0, ..., k - 1`. -/
theorem exists_step_bdryNormal_diffeo_3D {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A)
    {k : ℕ} (hk1 : 1 ≤ k) (hprev : IsOrderNBdryNormalGauge L x₀ δ (k - 1) A) :
    ∃ Φ Ψ : R3 → R3, IsGlobalBoxDiffeo L Φ Ψ ∧
      IsOrderNBdryNormalGauge L x₀ δ k (boxDiffeoPush Φ Ψ A) := by
  have hpt : ContDiff ℝ (⊤ : ℕ∞) (fun y : R2 => pt3 y (-L / 2)) := by
    unfold pt3
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.smul contDiff_const).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.smul contDiff_const)).add
        contDiff_const
  let r0 : R2 → ℝ := fun y => iterDirDerivR 2 k (fun x => (A x).adjugate 0 2) (pt3 y (-L / 2))
  let r1 : R2 → ℝ := fun y => iterDirDerivR 2 k (fun x => (A x).adjugate 1 2) (pt3 y (-L / 2))
  let r2 : R2 → ℝ := fun y =>
    (1 / 2 : ℝ) * iterDirDerivR 2 k (fun x => (A x).adjugate 2 2 - 1) (pt3 y (-L / 2))
  have hr0 : ContDiff ℝ (⊤ : ℕ∞) r0 :=
    (contDiff_iterDirDerivR 2 k (contDiff_adjugate3 hA 0 2)).comp hpt
  have hr1 : ContDiff ℝ (⊤ : ℕ∞) r1 :=
    (contDiff_iterDirDerivR 2 k (contDiff_adjugate3 hA 1 2)).comp hpt
  have hr2 : ContDiff ℝ (⊤ : ℕ∞) r2 :=
    contDiff_const.mul
      ((contDiff_iterDirDerivR 2 k ((contDiff_adjugate3 hA 2 2).sub contDiff_const)).comp hpt)
  let rVec : R2 → Fin 3 → ℝ := fun y i =>
    match i with
    | 0 => r0 y
    | 1 => r1 y
    | 2 => r2 y
  have hrVec : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y => rVec y i) := fun i => by
    fin_cases i
    · exact hr0
    · exact hr1
    · exact hr2
  let cVec : R2 → R3 := fun y =>
    ∑ i : Fin 3, (-((A (pt3 y (-L / 2))).det)⁻¹ *
      ∑ j : Fin 3, A (pt3 y (-L / 2)) i j * rVec y j) • b3 i
  have hcVec : ContDiff ℝ (⊤ : ℕ∞) cVec := by
    refine ContDiff.sum fun i _ => ?_
    have hdet_inv : ContDiff ℝ (⊤ : ℕ∞) (fun y => -((A (pt3 y (-L / 2))).det)⁻¹) :=
      (((contDiff_det3 hA).comp hpt).inv fun y => (elliptic_det_pos hc hE _).ne').neg
    exact (hdet_inv.mul (ContDiff.sum fun j _ =>
      ((hA i j).comp hpt).mul (hrVec j))).smul contDiff_const
  obtain ⟨Φ, Ψ, r_z, hD, hrz, hΨ_near⟩ :=
    exists_monomial_patch_diffeo hL hδ hx0 hx1 hcVec hk1
  have hAt : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => boxDiffeoPush Φ Ψ A x i j) :=
    contDiff_boxDiffeoPush hD hA
  refine ⟨Φ, Ψ, hD, fun x' hx' => ?_⟩
  set p := pt3 x' (-L / 2)
  let q : ℝ → R3 := fun τ => p + τ • b3 2
  have hq_sm : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.add (contDiff_id.smul contDiff_const)
  let M₁ : Matrix (Fin 3) (Fin 3) ℝ := fun i j => if j = 2 then cVec x' i else 0
  have hderiv_shift := monomial_diffeo_adjugate_deriv_shift hk1 hrz hD hcVec hA (hΨ_near x' hx')
  have hg_cVec : ∀ i : Fin 3, ∑ a : Fin 3, (A p).adjugate i a * cVec x' a = -rVec x' i := by
    intro i
    have hc_entry : ∀ a : Fin 3, cVec x' a =
        -((A p).det)⁻¹ * ∑ j : Fin 3, A p a j * rVec x' j := fun a => by
      have h1 : (∑ l : Fin 3, (-((A p).det)⁻¹ * ∑ j : Fin 3, A p l j * rVec x' j) • b3 l) a =
          ∑ l : Fin 3, ((-((A p).det)⁻¹ * ∑ j : Fin 3, A p l j * rVec x' j) • b3 l) a := by
        simp only [Fin.sum_univ_three, PiLp.add_apply]
      change (∑ l : Fin 3, (-((A p).det)⁻¹ * ∑ j : Fin 3, A p l j * rVec x' j) • b3 l) a = _
      rw [h1]
      fin_cases a <;> simp [Fin.sum_univ_three, b3]
    simp_rw [hc_entry]
    have hrearr : ∑ a : Fin 3, (A p).adjugate i a *
          (-((A p).det)⁻¹ * ∑ j : Fin 3, A p a j * rVec x' j) =
        -((A p).det)⁻¹ * ∑ j : Fin 3,
          ((∑ a : Fin 3, (A p).adjugate i a * A p a j) * rVec x' j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hrearr]
    have hmul : ∀ j : Fin 3, ∑ a : Fin 3, (A p).adjugate i a * A p a j =
        if i = j then (A p).det else 0 := fun j => by
      have := congrFun (congrFun (Matrix.adjugate_mul (A p)) i) j
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using this
    simp_rw [hmul]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hne : (A p).det ≠ 0 := (elliptic_det_pos hc hE p).ne'
    field_simp [hne]
  have hM1_cancel : ∀ i : Fin 3,
      (M₁ᵀ * (A p).adjugate + (A p).adjugate * M₁) i 2 =
        if i = 2 then -2 * rVec x' 2 else -rVec x' i := fun i => by
    have hsym_g : ∀ a : Fin 3, (A p).adjugate a 2 = (A p).adjugate 2 a := fun a => by
      have hs : (A p).adjugate.IsSymm := by
        rw [Matrix.IsSymm, Matrix.adjugate_transpose, (hE p).1.eq]
      simpa [Matrix.transpose_apply] using congrFun (congrFun hs 2) a
    have hpart2 : ((A p).adjugate * M₁) i 2 = -rVec x' i := by
      rw [Matrix.mul_apply]
      simpa [M₁] using hg_cVec i
    have hpart1 : (M₁ᵀ * (A p).adjugate) i 2 = if i = 2 then -rVec x' 2 else 0 := by
      rw [Matrix.mul_apply]
      by_cases hi : i = 2
      · subst hi
        simp only [↓reduceIte, Matrix.transpose_apply]
        have hM : ∀ a : Fin 3, M₁ a 2 = cVec x' a := fun a => by simp [M₁]
        simp_rw [hM]
        have : ∑ a : Fin 3, cVec x' a * (A p).adjugate a 2 =
            ∑ a : Fin 3, (A p).adjugate 2 a * cVec x' a :=
          Finset.sum_congr rfl fun a _ => by rw [hsym_g a, mul_comm]
        rw [this, hg_cVec 2]
      · simp only [hi, ↓reduceIte, Matrix.transpose_apply]
        have hM : ∀ a : Fin 3, M₁ a i = 0 := fun a => by simp [M₁, hi]
        simp [hM]
    rw [Matrix.add_apply, hpart1, hpart2]
    by_cases hi : i = 2
    · subst hi; simp only [↓reduceIte]; ring
    · simp [hi]
  intro m hm
  have hsub1_iter : ∀ (F : R3 → ℝ), ContDiff ℝ (⊤ : ℕ∞) F →
      iterDirDerivR 2 m (fun x => F x - 1) p =
        iterDirDerivR 2 m F p - (if m = 0 then 1 else 0) := fun F hF_s => by
    have h1 := iteratedDeriv_comp_line 2 m (hF_s.sub (contDiff_const (c := (1 : ℝ)))) p 0
    have h2 := iteratedDeriv_comp_line 2 m hF_s p 0
    simp only [zero_smul, add_zero] at h1 h2
    rw [← h1, ← h2]
    change iteratedDeriv m (fun τ => (F ∘ q) τ - 1) 0 =
      iteratedDeriv m (fun τ => F (q τ)) 0 - (if m = 0 then 1 else 0)
    rw [iteratedDeriv_fun_sub ((hF_s.comp hq_sm).contDiffAt.of_le (by simp))
      contDiffAt_const]
    cases m with
    | zero => simp
    | succ n =>
      have hc0 : iteratedDeriv (n + 1) (fun _ : ℝ => (1 : ℝ)) 0 = 0 := by
        rw [iteratedDeriv_succ']
        have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = 0 := by funext τ; simp
        rw [h0, iteratedDeriv_zero_fn]; rfl
      simp [hc0]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hderiv_shift 0 2 m hm, hM1_cancel 0]
    by_cases hmk : m = k
    · subst hmk; simp [rVec, r0]
    · simp only [hmk, ↓reduceIte, add_zero]; exact (hprev x' hx' m (by omega)).1
  · rw [hderiv_shift 1 2 m hm, hM1_cancel 1]
    by_cases hmk : m = k
    · subst hmk; simp [rVec, r1]
    · simp only [hmk, ↓reduceIte, add_zero]; exact (hprev x' hx' m (by omega)).2.1
  · rw [hsub1_iter _ (contDiff_adjugate3 hAt 2 2), hderiv_shift 2 2 m hm, hM1_cancel 2]
    have hsubA := hsub1_iter _ (contDiff_adjugate3 hA 2 2)
    by_cases hmk : m = k
    · subst hmk
      have hkne0 : m ≠ 0 := by omega
      simp only [↓reduceIte, hkne0, sub_zero] at hsubA ⊢
      have hr2_eq : rVec x' 2 = (1 / 2) * iterDirDerivR 2 m (fun x => (A x).adjugate 2 2) p := by
        simp [rVec, r2, p, hsubA]
      rw [hr2_eq]; ring
    · simp only [hmk, ↓reduceIte, add_zero]
      rw [← hsubA]
      exact (hprev x' hx' m (by omega)).2.2

/-- **Arbitrary-Order `C^∞` Boundary-Normal Coordinates (`exists_orderN_bdryNormal_diffeo_3D`):**
for ANY smooth uniformly elliptic 3D conductivity `A`, ANY order `N : ℕ`, and ANY open patch
`B(x₀, δ) ⊂ (-L/2, L/2)²` of the bottom face, constructs an explicit global `C^∞` boundary-fixing
diffeomorphism `(Φ, Ψ)` of `Q_L` such that `Φ_* A` satisfies `IsOrderNBdryNormalGauge L x₀ δ N`. -/
theorem exists_orderN_bdryNormal_diffeo_3D {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (N : ℕ) :
    ∃ Φ Ψ : R3 → R3, IsGlobalBoxDiffeo L Φ Ψ ∧
      IsOrderNBdryNormalGauge L x₀ δ N (boxDiffeoPush Φ Ψ A) := by
  induction N with
  | zero => exact exists_order0_bdryNormal_diffeo_3D hL hc hδ hx0 hx1 hA hE
  | succ N ih =>
    obtain ⟨Φ₁, Ψ₁, hD₁, hBNG₁⟩ := ih
    obtain ⟨c₁, C₁, hc₁, _, hE₁⟩ := exists_isAnisoElliptic_boxDiffeoPush hc hD₁ hE
    obtain ⟨Φ₂, Ψ₂, hD₂, hBNG₂⟩ := exists_step_bdryNormal_diffeo_3D hL hc₁ hδ hx0 hx1
      (contDiff_boxDiffeoPush hD₁ hA) hE₁ (Nat.succ_pos N) hBNG₁
    refine ⟨Φ₂ ∘ Φ₁, Ψ₁ ∘ Ψ₂, hD₂.comp hD₁, ?_⟩
    rw [boxDiffeoPush_comp hD₂ hD₁]
    exact hBNG₂

end OrderNBdryNormalCoordinates

/-! ## Section 3: Gauge-Free Lee–Uhlmann Arbitrary-Order Boundary Jet Determination in `H¹(Q_L)` -/

section GaugeFreeLeeUhlmannBdryJet

/-- Smooth exact-boundary-normal-gauge projection of a uniformly elliptic 3D conductivity:
zeros the mixed `(α, 2)` and `(2, α)` entries and scales the `2×2` tangential block by
`(A₀₀ A₁₁ - A₀₁²)^{-1/2}` so that `IsBdryNormalGauge Set.univ (bngProj A)` holds globally. -/
noncomputable def bngProj (A : AnisoMatR 3) (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let σ : ℝ := (Real.sqrt (A x 0 0 * A x 1 1 - A x 0 1 ^ 2))⁻¹
  fun i j =>
    match i, j with
    | 0, 0 => σ * A x 0 0
    | 0, 1 => σ * A x 0 1
    | 1, 0 => σ * A x 1 0
    | 1, 1 => σ * A x 1 1
    | 2, 2 => A x 2 2
    | _, _ => 0

private lemma contDiff_bngProj {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => bngProj A x i j) := by
  have hd_pos : ∀ x : R3, 0 < A x 0 0 * A x 1 1 - A x 0 1 ^ 2 := fun x =>
    (pow_pos hc 2).trans_le (elliptic_tanDet_ge hc hE x)
  have hσ : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : R3 => (Real.sqrt (A x 0 0 * A x 1 1 - A x 0 1 ^ 2))⁻¹) :=
    ((((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).pow 2)).sqrt fun x => (hd_pos x).ne').inv
      fun x => (Real.sqrt_pos.mpr (hd_pos x)).ne'
  fin_cases i <;> fin_cases j <;> dsimp only [bngProj]
  · exact hσ.mul (hA 0 0)
  · exact hσ.mul (hA 0 1)
  · exact contDiff_const
  · exact hσ.mul (hA 1 0)
  · exact hσ.mul (hA 1 1)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact hA 2 2

private lemma isBdryNormalGauge_bngProj {c C : ℝ} (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsAnisoElliptic c C A) : IsBdryNormalGauge Set.univ (bngProj A) := by
  intro x _
  have hd_pos : 0 < A x 0 0 * A x 1 1 - A x 0 1 ^ 2 :=
    (pow_pos hc 2).trans_le (elliptic_tanDet_ge hc hE x)
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [bngProj]
  have hsq : Real.sqrt (A x 0 0 * A x 1 1 - A x 0 1 ^ 2) ^ 2 =
      A x 0 0 * A x 1 1 - A x 0 1 ^ 2 := Real.sq_sqrt hd_pos.le
  calc (Real.sqrt (A x 0 0 * A x 1 1 - A x 0 1 ^ 2))⁻¹ * A x 0 0 *
        ((Real.sqrt (A x 0 0 * A x 1 1 - A x 0 1 ^ 2))⁻¹ * A x 1 1) -
        ((Real.sqrt (A x 0 0 * A x 1 1 - A x 0 1 ^ 2))⁻¹ * A x 0 1) ^ 2
      = (A x 0 0 * A x 1 1 - A x 0 1 ^ 2) /
          Real.sqrt (A x 0 0 * A x 1 1 - A x 0 1 ^ 2) ^ 2 := by ring
    _ = (A x 0 0 * A x 1 1 - A x 0 1 ^ 2) / (A x 0 0 * A x 1 1 - A x 0 1 ^ 2) := by rw [hsq]
    _ = 1 := div_self hd_pos.ne'

private lemma iterDirDerivR_sub_bngProj_eq_zero {L c C δ : ℝ} (hc : 0 < c) {x₀ : R2} {M : ℕ}
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (hBNG : IsOrderNBdryNormalGauge L x₀ δ M A) :
    ∀ x' ∈ Metric.ball x₀ δ, ∀ k ≤ M, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => A x i j - bngProj A x i j) (pt3 x' (-L / 2)) = 0 := by
  have hent := isOrderNBdryNormalGauge_entries hA hE hBNG
  intro x' hx'
  set p := pt3 x' (-L / 2)
  let φ : ℝ → R3 := fun τ => p + τ • b3 2
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hd_sm : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A (φ τ) 0 0 * A (φ τ) 1 1 - A (φ τ) 0 1 ^ 2 - 1) :=
    ((((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).pow 2)).sub contDiff_const).comp hφ
  have hd_van : ∀ k ≤ M,
      iteratedDeriv k (fun τ => A (φ τ) 0 0 * A (φ τ) 1 1 - A (φ τ) 0 1 ^ 2 - 1) 0 = 0 := by
    intro k hk
    have h1 := iteratedDeriv_comp_line 2 k
      ((((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).pow 2)).sub (contDiff_const (c := (1 : ℝ)))) p 0
    simp only [zero_smul, add_zero] at h1
    rw [h1]; exact (hent x' hx' k hk).2.2.2.2
  obtain ⟨Cd, hCd_nn, hCd⟩ := exists_abs_le_mul_pow_of_iteratedDeriv_zero hd_sm hd_van one_pos
  have htan_van : ∀ (i j : Fin 3),
      (∀ x : R3, bngProj A x i j =
        (Real.sqrt (A x 0 0 * A x 1 1 - A x 0 1 ^ 2))⁻¹ * A x i j) →
      ∀ k ≤ M, iterDirDerivR 2 k (fun x => A x i j - bngProj A x i j) p = 0 := by
    intro i j hproj k hk
    obtain ⟨MA, hMA⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      ((hA i j).comp hφ).continuous.continuousOn
    set M_A : ℝ := max MA 0
    have hMA_nn : 0 ≤ M_A := le_max_right _ _
    have hdiff_sm : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A (φ τ) i j - bngProj A (φ τ) i j) :=
      ((hA i j).sub (contDiff_bngProj hc hA hE i j)).comp hφ
    have hvan := iteratedDeriv_eq_zero_of_abs_le_mul_pow hdiff_sm one_pos
      (by positivity : 0 ≤ c⁻¹ * Cd * M_A) (fun τ hτ => by
        set d := A (φ τ) 0 0 * A (φ τ) 1 1 - A (φ τ) 0 1 ^ 2
        have hd_ge : c ^ 2 ≤ d := elliptic_tanDet_ge hc hE (φ τ)
        have hsd_ge : c ≤ Real.sqrt d := by
          have := Real.sqrt_le_sqrt hd_ge; rwa [Real.sqrt_sq hc.le] at this
        have hsd_pos : 0 < Real.sqrt d := hc.trans_le hsd_ge
        have h1_sub : 1 - (Real.sqrt d)⁻¹ = (d - 1) / (Real.sqrt d * (Real.sqrt d + 1)) := by
          have hne1 : Real.sqrt d ≠ 0 := hsd_pos.ne'
          have hne2 : Real.sqrt d + 1 ≠ 0 := by positivity
          have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (by linarith [sq_nonneg c])
          field_simp [hne1, hne2]
          nlinarith [hsq]
        have hσ_bd : |1 - (Real.sqrt d)⁻¹| ≤ c⁻¹ * (Cd * |τ| ^ (M + 1)) := by
          rw [h1_sub, abs_div, abs_of_pos (by positivity : 0 < Real.sqrt d * (Real.sqrt d + 1))]
          have hden : c ≤ Real.sqrt d * (Real.sqrt d + 1) := by nlinarith
          calc |d - 1| / (Real.sqrt d * (Real.sqrt d + 1))
              ≤ (Cd * |τ| ^ (M + 1)) / c :=
                div_le_div₀ (by positivity) (hCd τ hτ) hc hden
            _ = c⁻¹ * (Cd * |τ| ^ (M + 1)) := by ring
        have hA_bd : |A (φ τ) i j| ≤ M_A :=
          (by simpa [Real.norm_eq_abs] using hMA τ (abs_le.mp hτ) : |_| ≤ MA).trans
            (le_max_left _ _)
        have hrew : A (φ τ) i j - bngProj A (φ τ) i j =
            (1 - (Real.sqrt d)⁻¹) * A (φ τ) i j := by
          rw [hproj (φ τ)]; ring
        change |A (φ τ) i j - bngProj A (φ τ) i j| ≤ c⁻¹ * Cd * M_A * |τ| ^ (M + 1)
        rw [hrew, abs_mul]
        calc |1 - (Real.sqrt d)⁻¹| * |A (φ τ) i j|
            ≤ (c⁻¹ * (Cd * |τ| ^ (M + 1))) * M_A :=
              mul_le_mul hσ_bd hA_bd (abs_nonneg _) (by positivity)
          _ = c⁻¹ * Cd * M_A * |τ| ^ (M + 1) := by ring) k hk
    have h1 := iteratedDeriv_comp_line 2 k ((hA i j).sub (contDiff_bngProj hc hA hE i j)) p 0
    simp only [zero_smul, add_zero] at h1
    rw [← h1]; exact hvan
  intro k hk i j
  fin_cases i <;> fin_cases j
  · exact htan_van 0 0 (fun _ => rfl) k hk
  · exact htan_van 0 1 (fun _ => rfl) k hk
  · simpa [bngProj] using (hent x' hx' k hk).1
  · exact htan_van 1 0 (fun _ => rfl) k hk
  · exact htan_van 1 1 (fun _ => rfl) k hk
  · simpa [bngProj] using (hent x' hx' k hk).2.1
  · simpa [bngProj] using (hent x' hx' k hk).2.2.1
  · simpa [bngProj] using (hent x' hx' k hk).2.2.2.1
  · change iterDirDerivR 2 k (fun x => A x 2 2 - bngProj A x 2 2) p = 0
    have hz : (fun x : R3 => A x 2 2 - bngProj A x 2 2) = fun _ => (0 : ℝ) := funext fun x => by
      simp [bngProj]
    rw [hz]
    have h1 := iteratedDeriv_comp_line 2 k (contDiff_const (c := (0 : ℝ))) p 0
    simp only [zero_smul, add_zero] at h1
    rw [← h1]
    exact congrFun (iteratedDeriv_zero_fn k) 0

private lemma iterDirDerivR_bngProj_eq {L c C δ : ℝ} (hc : 0 < c) {x₀ : R2} {M : ℕ}
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (hBNG : IsOrderNBdryNormalGauge L x₀ δ M A)
    {x' : R2} (hx' : x' ∈ Metric.ball x₀ δ) {k : ℕ} (hk : k ≤ M) (i j : Fin 3) :
    iterDirDerivR 2 k (fun x => bngProj A x i j) (pt3 x' (-L / 2)) =
      iterDirDerivR 2 k (fun x => A x i j) (pt3 x' (-L / 2)) := by
  set p := pt3 x' (-L / 2)
  let φ : ℝ → R3 := fun τ => p + τ • b3 2
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hsub0 := iterDirDerivR_sub_bngProj_eq_zero hc hA hE hBNG x' hx' k hk i j
  have h1 := iteratedDeriv_comp_line 2 k ((hA i j).sub (contDiff_bngProj hc hA hE i j)) p 0
  have h2 := iteratedDeriv_comp_line 2 k (hA i j) p 0
  have h3 := iteratedDeriv_comp_line 2 k (contDiff_bngProj hc hA hE i j) p 0
  simp only [zero_smul, add_zero] at h1 h2 h3
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A (p + τ • b3 2) i j) := (hA i j).comp hφ
  have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => bngProj A (p + τ • b3 2) i j) :=
    (contDiff_bngProj hc hA hE i j).comp hφ
  rw [← h1, iteratedDeriv_fun_sub (hf1.contDiffAt.of_le (by simp))
    (hf2.contDiffAt.of_le (by simp)), h2, h3] at hsub0
  linarith

private lemma pt3_proj2_eq (x : R3) : pt3 (proj2 x) (x 2) = x := by
  ext i; fin_cases i <;> simp [pt3, proj2, b3, e2]

/-- Uniform 1D Taylor bound on `|F(pt3 y' (-L/2 + w))| ≤ C |w|^{N+1}` for both signs of `w`,
whenever all normal derivatives `0 ≤ k ≤ N` of `F` vanish on `B(x₀, δ) × {-L/2}`. -/
theorem uniform_taylor_vanish_abs {L δ δ' r : ℝ} {x₀ : R2} {N : ℕ}
    (hδ' : δ' < δ) (_hr : 0 < r) {F : R3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hvan : ∀ y' ∈ Metric.ball x₀ δ, ∀ k ≤ N, iterDirDerivR 2 k F (pt3 y' (-L / 2)) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y' ∈ Metric.closedBall x₀ δ', ∀ w : ℝ, |w| ≤ r →
      |F (pt3 y' (-L / 2 + w))| ≤ C * |w| ^ (N + 1) := by
  set p₀ := pt3 x₀ (-L / 2)
  set R_K : ℝ := max δ' 0 + r + 1
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall p₀ R_K).exists_bound_of_continuousOn
    (contDiff_iterDirDerivR 2 (N + 1) hF).continuous.continuousOn
  set M : ℝ := max M0 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨M / (Nat.factorial N : ℝ), by positivity, fun y' hy' w hw => ?_⟩
  have hy'_ball : y' ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy'; linarith
  set q : ℝ → R3 := fun τ => pt3 y' (-L / 2) + τ • b3 2
  have hq_sm : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hq_eq : ∀ τ : ℝ, q τ = pt3 y' (-L / 2 + τ) := fun τ => by
    ext i; fin_cases i <;> simp [q, pt3, b3]
  have hq_mem : ∀ τ : ℝ, |τ| ≤ |w| → q τ ∈ Metric.closedBall p₀ R_K := fun τ hτ => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : q τ - p₀ = ((y' 0 - x₀ 0) • b3 0 + (y' 1 - x₀ 1) • b3 1) + τ • b3 2 := by
      ext i; fin_cases i <;> simp [q, p₀, pt3, b3]
    have htan : ‖(y' 0 - x₀ 0) • b3 0 + (y' 1 - x₀ 1) • b3 1‖ = ‖y' - x₀‖ := by
      have hsq : ‖(y' 0 - x₀ 0) • b3 0 + (y' 1 - x₀ 1) • b3 1‖ ^ 2 = ‖y' - x₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, Fin.sum_univ_two, b3]
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    have h1 : ‖q τ - p₀‖ ≤ ‖y' - x₀‖ + |τ| := by
      rw [hsub]
      refine (norm_add_le _ _).trans ?_
      rw [htan, norm_smul, b3.norm_eq_one 2, mul_one, Real.norm_eq_abs]
    have hy'_d : ‖y' - x₀‖ ≤ δ' := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy'
    have hle : δ' ≤ max δ' 0 := le_max_left _ _
    dsimp [R_K]; linarith
  have hFq : ContDiff ℝ (⊤ : ℕ∞) (fun s => F (q s)) := hF.comp hq_sm
  have hbd : ∀ τ : ℝ, |τ| ≤ |w| → |iteratedDeriv (N + 1) (fun s => F (q s)) τ| ≤ M := fun τ hτ => by
    rw [iteratedDeriv_comp_line 2 (N + 1) hF (pt3 y' (-L / 2)) τ]
    have h0 : |iterDirDerivR 2 (N + 1) F (q τ)| ≤ M0 := by
      simpa [Real.norm_eq_abs] using hM0 (q τ) (hq_mem τ hτ)
    exact h0.trans (le_max_left _ _)
  have htay := taylor1D_abs_bound hFq N hbd
  have hsum0 : ∑ k ∈ Finset.range (N + 1),
      ((Nat.factorial k : ℝ)⁻¹ * w ^ k) * iteratedDeriv k (fun s => F (q s)) 0 = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hk0 := iteratedDeriv_comp_line 2 k hF (pt3 y' (-L / 2)) 0
      simp only [zero_smul, add_zero] at hk0
      rw [hk0, hvan y' hy'_ball k hkle, mul_zero]
  rw [hsum0, sub_zero, hq_eq w] at htay
  calc |F (pt3 y' (-L / 2 + w))| ≤ M * |w| ^ (N + 1) / (Nat.factorial N : ℝ) := htay
    _ = M / (Nat.factorial N : ℝ) * |w| ^ (N + 1) := by ring

/-- **Unified Zero-Schwarz Value + First-Derivative Boundary Vanishing Bound:**
if `F : R3 → ℝ` is `C^∞` and `∂_z^k F = 0` on `B(x₀, δ) × {-L/2}` for all `k ≤ 2 * P - 1`
(`P ≥ 1`), then on `closedBall x₀ (δ / 2) × [0, r]` (`0 < r ≤ min 1 (δ / 4)`), uniformly:
`|F| ≤ C * z ^ (2 * P)` AND `|∂_l F| ≤ C * z ^ P` for ALL three directions `l : Fin 3`! -/
private lemma uniform_taylor_vanish_and_deriv_bound {L δ r : ℝ} {x₀ : R2} {P : ℕ}
    (_hδ : 0 < δ) (hr : 0 < r) (hr1 : r ≤ 1) (hrδ : r ≤ δ / 4) (hP : 1 ≤ P)
    {F : R3 → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hvan : ∀ y' ∈ Metric.ball x₀ δ, ∀ k ≤ 2 * P - 1,
      iterDirDerivR 2 k F (pt3 y' (-L / 2)) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x' ∈ Metric.closedBall x₀ (δ / 2), ∀ z : ℝ, 0 ≤ z → z ≤ r →
      |F (pt3 x' (-L / 2 + z))| ≤ C * z ^ (2 * P) ∧
      ∀ l : Fin 3, |iterDirDerivR l 1 F (pt3 x' (-L / 2 + z))| ≤ C * z ^ P := by
  have h2P_eq : 2 * P - 1 + 1 = 2 * P := by omega
  obtain ⟨C0, hC0_nn, hC0⟩ := uniform_taylor_vanish_abs (L := L) (δ := δ) (δ' := 3 * δ / 4)
    (r := 2 * r) (x₀ := x₀) (N := 2 * P - 1) (by linarith) (by positivity) hF hvan
  set p₀ := pt3 x₀ (-L / 2)
  set R_K : ℝ := δ + 3 * r + 1
  have hM2_ex : ∃ M2 : ℝ, 0 ≤ M2 ∧ ∀ l : Fin 3, ∀ y ∈ Metric.closedBall p₀ R_K,
      |iterDirDerivR l 2 F y| ≤ M2 := by
    have hpt : ∀ l : Fin 3, ∃ m : ℝ, 0 ≤ m ∧ ∀ y ∈ Metric.closedBall p₀ R_K,
        |iterDirDerivR l 2 F y| ≤ m := fun l => by
      obtain ⟨m, hm⟩ := (isCompact_closedBall p₀ R_K).exists_bound_of_continuousOn
        (contDiff_iterDirDerivR l 2 hF).continuous.continuousOn
      refine ⟨max m 0, le_max_right _ _, fun y hy => ?_⟩
      have hm' : |iterDirDerivR l 2 F y| ≤ m := by simpa [Real.norm_eq_abs] using hm y hy
      exact hm'.trans (le_max_left _ _)
    choose m hm_nn hm using hpt
    refine ⟨∑ l : Fin 3, m l, Finset.sum_nonneg fun l _ => hm_nn l, fun l y hy =>
      (hm l y hy).trans (Finset.single_le_sum (fun l' _ => hm_nn l') (Finset.mem_univ l))⟩
  obtain ⟨M2, hM2_nn, hM2⟩ := hM2_ex
  set C : ℝ := C0 * ((2 : ℝ) ^ (2 * P) + 1) + M2
  have hC_nn : 0 ≤ C := by positivity
  have hval_bd : ∀ x' ∈ Metric.closedBall x₀ (δ / 2), ∀ z : ℝ, 0 ≤ z → z ≤ r →
      |F (pt3 x' (-L / 2 + z))| ≤ C0 * z ^ (2 * P) := fun x' hx' z hz hzr => by
    have hx'_34 : x' ∈ Metric.closedBall x₀ (3 * δ / 4) := by
      rw [Metric.mem_closedBall] at hx' ⊢; linarith
    have h1 := hC0 x' hx'_34 z (by rw [abs_of_nonneg hz]; linarith)
    rwa [abs_of_nonneg hz, h2P_eq] at h1
  have hpos_deriv : ∀ x' ∈ Metric.closedBall x₀ (δ / 2), ∀ z : ℝ, 0 < z → z ≤ r →
      ∀ l : Fin 3, |iterDirDerivR l 1 F (pt3 x' (-L / 2 + z))| ≤ C * z ^ P := by
    intro x' hx' z hz hzr l
    set x := pt3 x' (-L / 2 + z)
    set h : ℝ := z ^ P
    have hh_pos : 0 < h := pow_pos hz P
    have hz1 : z ≤ 1 := hzr.trans hr1
    have hh_lez : h ≤ z := (pow_le_pow_of_le_one hz.le hz1 hP).trans_eq (pow_one z)
    have hh_ler : h ≤ r := hh_lez.trans hzr
    have hh_δ4 : h ≤ δ / 4 := hh_ler.trans hrδ
    let g : ℝ → R3 := fun τ => x + τ • b3 l
    have hg_sm : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hx_d : ‖x - p₀‖ ≤ δ / 2 + r := by
      have hsub : x - p₀ = ((x' 0 - x₀ 0) • b3 0 + (x' 1 - x₀ 1) • b3 1) + z • b3 2 := by
        ext i; fin_cases i <;> simp [x, p₀, pt3, b3]
      have htan : ‖(x' 0 - x₀ 0) • b3 0 + (x' 1 - x₀ 1) • b3 1‖ = ‖x' - x₀‖ := by
        have hsq : ‖(x' 0 - x₀ 0) • b3 0 + (x' 1 - x₀ 1) • b3 1‖ ^ 2 = ‖x' - x₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three, Fin.sum_univ_two, b3]
        have := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
      have h1 : ‖x - p₀‖ ≤ ‖x' - x₀‖ + |z| := by
        rw [hsub]; refine (norm_add_le _ _).trans ?_
        rw [htan, norm_smul, b3.norm_eq_one 2, mul_one, Real.norm_eq_abs]
      have hx'd : ‖x' - x₀‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'
      rw [abs_of_pos hz] at h1; linarith
    have hg_mem : ∀ τ : ℝ, |τ| ≤ |h| → g τ ∈ Metric.closedBall p₀ R_K := fun τ hτ => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖g τ - p₀‖ ≤ ‖x - p₀‖ + |τ| := by
        have : g τ - p₀ = (x - p₀) + τ • b3 l := by simp [g]; abel
        rw [this]; refine (norm_add_le _ _).trans ?_
        rw [norm_smul, b3.norm_eq_one l, mul_one, Real.norm_eq_abs]
      rw [abs_of_pos hh_pos] at hτ
      dsimp [R_K]; linarith
    have hFg : ContDiff ℝ (⊤ : ℕ∞) (fun s => F (g s)) := hF.comp hg_sm
    have htay := taylor1D_abs_bound hFg 1 (h := h) (M := M2) (fun τ hτ => by
      rw [iteratedDeriv_comp_line l 2 hF x τ]
      exact hM2 l (g τ) (hg_mem τ hτ))
    have hsum : ∑ k ∈ Finset.range 2,
        ((Nat.factorial k : ℝ)⁻¹ * h ^ k) * iteratedDeriv k (fun s => F (g s)) 0 =
        F x + h * iterDirDerivR l 1 F x := by
      have hd1 := iteratedDeriv_comp_line l 1 hF x 0
      simp only [zero_smul, add_zero] at hd1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
        one_mul, iteratedDeriv_zero, hd1, g, zero_smul, add_zero]
    rw [hsum, abs_of_pos hh_pos] at htay
    have hfac1 : (Nat.factorial 1 : ℝ) = 1 := by norm_num
    rw [hfac1, div_one] at htay
    have hgh_bd : |F (g h)| ≤ C0 * (2 : ℝ) ^ (2 * P) * z ^ (2 * P) := by
      set y := g h
      have hy_proj : proj2 y ∈ Metric.closedBall x₀ (3 * δ / 4) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : proj2 y - x₀ = (x' - x₀) + h • proj2 (b3 l) := by
          ext α; fin_cases α <;> fin_cases l <;>
            simp [y, g, x, pt3, proj2, b3, e2] <;> ring
        have hpb : ‖proj2 (b3 l)‖ ≤ 1 := by
          fin_cases l
          · change ‖proj2 (b3 0)‖ ≤ 1
            have : proj2 (b3 0) = e2 0 := by ext α; fin_cases α <;> simp [proj2, b3, e2]
            rw [this]; simp [e2]
          · change ‖proj2 (b3 1)‖ ≤ 1
            have : proj2 (b3 1) = e2 1 := by ext α; fin_cases α <;> simp [proj2, b3, e2]
            rw [this]; simp [e2]
          · change ‖proj2 (b3 2)‖ ≤ 1
            have : proj2 (b3 2) = 0 := by ext α; fin_cases α <;> simp [proj2, b3, e2]
            rw [this, norm_zero]; norm_num
        have hx'd : ‖x' - x₀‖ ≤ δ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'
        rw [hdiff]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
        have : h * ‖proj2 (b3 l)‖ ≤ h := by nlinarith
        linarith
      set w : ℝ := y 2 + L / 2
      have hw_eq : w = z + if l = 2 then h else 0 := by
        fin_cases l <;> simp [w, y, g, x, pt3, b3] <;> ring
      have hw_nn : 0 ≤ w := by rw [hw_eq]; split_ifs <;> linarith
      have hw_le2z : w ≤ 2 * z := by rw [hw_eq]; split_ifs <;> linarith
      have hw_le2r : |w| ≤ 2 * r := by rw [abs_of_nonneg hw_nn]; linarith
      have hy_pt : pt3 (proj2 y) (-L / 2 + w) = y := by
        have : -L / 2 + w = y 2 := by dsimp [w]; ring
        rw [this, pt3_proj2_eq]
      have h1 := hC0 (proj2 y) hy_proj w hw_le2r
      rw [hy_pt, abs_of_nonneg hw_nn, h2P_eq] at h1
      calc |F y| ≤ C0 * w ^ (2 * P) := h1
        _ ≤ C0 * (2 * z) ^ (2 * P) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw_nn hw_le2z _) hC0_nn
        _ = C0 * (2 : ℝ) ^ (2 * P) * z ^ (2 * P) := by rw [mul_pow]; ring
    have hfx_bd : |F x| ≤ C0 * z ^ (2 * P) := hval_bd x' hx' z hz.le hzr
    have hh_sq : h ^ 2 = z ^ (2 * P) := by
      dsimp only [h]; rw [← pow_mul, mul_comm P 2]
    have hprod : h * |iterDirDerivR l 1 F x| ≤ C * z ^ (2 * P) := by
      have htri : |h * iterDirDerivR l 1 F x| ≤
          |F (g h) - (F x + h * iterDirDerivR l 1 F x)| + |F (g h)| + |F x| := by
        have hEq : h * iterDirDerivR l 1 F x =
            -(F (g h) - (F x + h * iterDirDerivR l 1 F x)) + F (g h) + (-F x) := by ring
        conv_lhs => rw [hEq]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        refine add_le_add ((abs_add_le _ _).trans ?_) le_rfl
        rw [abs_neg]
      rw [abs_mul, abs_of_pos hh_pos] at htri
      rw [hh_sq] at htay
      dsimp only [C]; linarith
    have hzP_sq : z ^ (2 * P) = h * z ^ P := by
      dsimp only [h]; rw [two_mul, pow_add]
    rw [hzP_sq] at hprod
    exact le_of_mul_le_mul_left (by linarith) hh_pos
  refine ⟨C, hC_nn, fun x' hx' z hz hzr => ⟨?_, fun l => ?_⟩⟩
  · refine (hval_bd x' hx' z hz hzr).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz _)
    have : 0 ≤ C0 * (2 : ℝ) ^ (2 * P) := by positivity
    dsimp only [C]; linarith
  · rcases eq_or_lt_of_le hz with rfl | hz_pos
    · have hcont : Continuous (fun w : ℝ => |iterDirDerivR l 1 F (pt3 x' (-L / 2 + w))|) :=
        ((contDiff_iterDirDerivR l 1 hF).continuous.comp
          (by
            have hpt_c : Continuous (fun w : ℝ => pt3 x' (-L / 2 + w)) := by
              unfold pt3
              exact continuous_const.add
                ((continuous_const.add continuous_id).smul continuous_const)
            exact hpt_c)).abs
      have hlim1 : Tendsto (fun w : ℝ => |iterDirDerivR l 1 F (pt3 x' (-L / 2 + w))|)
          (𝓝[>] 0) (𝓝 |iterDirDerivR l 1 F (pt3 x' (-L / 2 + 0))|) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hlim2 : Tendsto (fun w : ℝ => C * w ^ P) (𝓝[>] 0) (𝓝 (C * (0 : ℝ) ^ P)) :=
        ((continuous_pow P).continuousAt.tendsto.const_mul C).mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ w in 𝓝[>] (0 : ℝ),
          |iterDirDerivR l 1 F (pt3 x' (-L / 2 + w))| ≤ C * w ^ P := by
        filter_upwards [Ioo_mem_nhdsGT hr] with w hw
        exact hpos_deriv x' hx' w hw.1 hw.2.le l
      exact le_of_tendsto_of_tendsto hlim1 hlim2 hev
    · exact hpos_deriv x' hx' z hz_pos hzr l

private lemma etaBump_deriv012_bounds (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ,
      |etaBump r₀ hr₀ z| ≤ M ∧ |deriv (etaBump r₀ hr₀) z| ≤ M ∧
      |deriv (deriv (etaBump r₀ hr₀)) z| ≤ M ∧
      (r₀ < z → etaBump r₀ hr₀ z = 0 ∧ deriv (etaBump r₀ hr₀) z = 0 ∧
        deriv (deriv (etaBump r₀ hr₀)) z = 0) := by
  let η := etaBump r₀ hr₀
  have hη_sm : ContDiff ℝ (⊤ : ℕ∞) (η : ℝ → ℝ) := η.contDiff
  have hd0 : deriv (0 : ℝ → ℝ) = 0 := by funext u; exact deriv_const u (0 : ℝ)
  have hzero : ∀ z : ℝ, r₀ < z →
      η z = 0 ∧ deriv η z = 0 ∧ deriv (deriv η) z = 0 := fun z hz => by
    have hev : (η : ℝ → ℝ) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hz] with u hu
      exact η.zero_of_le_dist (by
        simp only [η, etaBump, dist_zero_right, Real.norm_eq_abs]
        exact (le_abs_self u).trans' hu.le)
    have h0 : η z = 0 := hev.eq_of_nhds
    have hev1 : deriv (η : ℝ → ℝ) =ᶠ[𝓝 z] 0 := by
      simpa [hd0] using hev.deriv
    have h1 : deriv η z = 0 := hev1.eq_of_nhds
    have h2 : deriv (deriv η) z = 0 := by
      rw [hev1.deriv_eq]; exact deriv_const z (0 : ℝ)
    exact ⟨h0, h1, h2⟩
  have hzero_neg : ∀ z : ℝ, z < -r₀ →
      η z = 0 ∧ deriv η z = 0 ∧ deriv (deriv η) z = 0 := fun z hz => by
    have hev : (η : ℝ → ℝ) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hz] with u hu
      have hu' : u < -r₀ := hu
      exact η.zero_of_le_dist (by
        simp only [η, etaBump, dist_zero_right, Real.norm_eq_abs]
        have := neg_le_abs u; linarith)
    have h0 : η z = 0 := hev.eq_of_nhds
    have hev1 : deriv (η : ℝ → ℝ) =ᶠ[𝓝 z] 0 := by
      simpa [hd0] using hev.deriv
    have h1 : deriv η z = 0 := hev1.eq_of_nhds
    have h2 : deriv (deriv η) z = 0 := by
      rw [hev1.deriv_eq]; exact deriv_const z (0 : ℝ)
    exact ⟨h0, h1, h2⟩
  have hη'_sm : ContDiff ℝ (⊤ : ℕ∞) (deriv (η : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp hη_sm).2
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := -(r₀ + 1)) (b := r₀ + 1)).exists_bound_of_continuousOn
    hη_sm.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -(r₀ + 1)) (b := r₀ + 1)).exists_bound_of_continuousOn
    hη'_sm.continuous.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -(r₀ + 1)) (b := r₀ + 1)).exists_bound_of_continuousOn
    (hη'_sm.continuous_deriv (by simp)).continuousOn
  set M : ℝ := max (max M0 M1) (max M2 1)
  have hM_nn : 0 ≤ M := le_trans zero_le_one ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨M, hM_nn, fun z => ?_⟩
  refine ⟨?_, ?_, ?_, hzero z⟩
  · by_cases hz : |z| ≤ r₀ + 1
    · exact (by simpa [Real.norm_eq_abs] using hM0 z (abs_le.mp hz) : |_| ≤ M0).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at hz
      rcases le_or_gt 0 z with h0 | h0
      · rw [abs_of_nonneg h0] at hz; rw [(hzero z (by linarith)).1, abs_zero]; exact hM_nn
      · rw [abs_of_neg h0] at hz; rw [(hzero_neg z (by linarith)).1, abs_zero]; exact hM_nn
  · by_cases hz : |z| ≤ r₀ + 1
    · exact (by simpa [Real.norm_eq_abs] using hM1 z (abs_le.mp hz) : |_| ≤ M1).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · push Not at hz
      rcases le_or_gt 0 z with h0 | h0
      · rw [abs_of_nonneg h0] at hz; rw [(hzero z (by linarith)).2.1, abs_zero]; exact hM_nn
      · rw [abs_of_neg h0] at hz; rw [(hzero_neg z (by linarith)).2.1, abs_zero]; exact hM_nn
  · by_cases hz : |z| ≤ r₀ + 1
    · exact (by simpa [Real.norm_eq_abs] using hM2 z (abs_le.mp hz) : |_| ≤ M2).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · push Not at hz
      rcases le_or_gt 0 z with h0 | h0
      · rw [abs_of_nonneg h0] at hz; rw [(hzero z (by linarith)).2.2, abs_zero]; exact hM_nn
      · rw [abs_of_neg h0] at hz; rw [(hzero_neg z (by linarith)).2.2, abs_zero]; exact hM_nn

private lemma wkbMode_norm_bound (L : ℝ) (x₀ ξ : R2) (ρ₀ : ℝ) (p : WkbPoly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → ∀ x : R3, 0 ≤ x 2 + L / 2 →
      ‖wkbMode L x₀ ξ ρ₀ s p x‖ ≤
        C * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
          (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ p.deg ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ → wkbMode L x₀ ξ ρ₀ s p x = 0) := by
  obtain ⟨Cp, hCp_nn, hCp⟩ := p.exists_norm_eval_le
  refine ⟨Cp, hCp_nn, fun s hs x hx => ⟨?_, fun hy => ?_⟩⟩
  · unfold wkbMode
    rw [norm_mul, Complex.norm_exp]
    have hre : (wkbPhase L x₀ ξ ρ₀ s x).re = -ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2)) := by
      unfold wkbPhase
      rw [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]
      ring
    have ht_nn : 0 ≤ (s ^ 2)⁻¹ * (x 2 + L / 2) := by positivity
    rw [hre]
    calc Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
          ‖p.eval (s⁻¹ • (proj2 x - x₀)) ((s ^ 2)⁻¹ * (x 2 + L / 2))‖
        ≤ Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (Cp * (1 + |(s ^ 2)⁻¹ * (x 2 + L / 2)|) ^ p.deg) :=
          mul_le_mul_of_nonneg_left (hCp _ _) (Real.exp_pos _).le
      _ = Cp * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ p.deg := by rw [abs_of_nonneg ht_nn]; ring
  · unfold wkbMode; rw [p.eval_zero_of_norm_ge hy, mul_zero]

private lemma wkbMode_deriv1_bound (L : ℝ) (x₀ ξ : R2) (ρ₀ : ℝ) (p : WkbPoly) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ x : R3, 0 ≤ x 2 + L / 2 →
      ∀ j : Fin 3,
        ‖dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s p) x‖ ≤
          C * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D ∧
        ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
          dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s p) x = 0) := by
  obtain ⟨C0, hC0_nn, hC0⟩ := wkbMode_norm_bound L x₀ ξ ρ₀ p
  obtain ⟨Cy0, hCy0_nn, hCy0⟩ := wkbMode_norm_bound L x₀ ξ ρ₀ (p.derivY 0)
  obtain ⟨Cy1, hCy1_nn, hCy1⟩ := wkbMode_norm_bound L x₀ ξ ρ₀ (p.derivY 1)
  obtain ⟨Ct, hCt_nn, hCt⟩ := wkbMode_norm_bound L x₀ ξ ρ₀ p.derivT
  set D : ℕ := max (max p.deg (p.derivY 0).deg) (max (p.derivY 1).deg p.derivT.deg)
  set C : ℝ := (|ξ 0| + |ξ 1| + |ρ₀| + 1) * (C0 + Cy0 + Cy1 + Ct)
  refine ⟨C, D, by positivity, fun s hs hs1 x hx j => ?_⟩
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  have ht_nn : 0 ≤ t := by positivity
  have h1t : 1 ≤ 1 + t := by linarith
  have hs_inv_le : s⁻¹ ≤ (s ^ 2)⁻¹ := by
    rw [inv_le_inv₀ hs (pow_pos hs 2)]; nlinarith
  have hpow_le : ∀ d ≤ D, (1 + t) ^ d ≤ (1 + t) ^ D := fun d hd => pow_le_pow_right₀ h1t hd
  have hC0' := (hC0 s hs x hx).1.trans (mul_le_mul_of_nonneg_left
    (hpow_le p.deg ((le_max_left _ _).trans (le_max_left _ _))) (by positivity))
  have hCy0' := (hCy0 s hs x hx).1.trans (mul_le_mul_of_nonneg_left
    (hpow_le (p.derivY 0).deg ((le_max_right _ _).trans (le_max_left _ _))) (by positivity))
  have hCy1' := (hCy1 s hs x hx).1.trans (mul_le_mul_of_nonneg_left
    (hpow_le (p.derivY 1).deg ((le_max_left _ _).trans (le_max_right _ _))) (by positivity))
  have hCt' := (hCt s hs x hx).1.trans (mul_le_mul_of_nonneg_left
    (hpow_le p.derivT.deg ((le_max_right _ _).trans (le_max_right _ _))) (by positivity))
  have hE_nn : 0 ≤ Real.exp (-ρ₀ * t) * (1 + t) ^ D := by positivity
  fin_cases j
  · change ‖dirDeriv b3 (0 : Fin 2).castSucc (wkbMode L x₀ ξ ρ₀ s p) x‖ ≤ _ ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
        dirDeriv b3 (0 : Fin 2).castSucc (wkbMode L x₀ ξ ρ₀ s p) x = 0)
    rw [dirDeriv_wkbMode_tan]
    refine ⟨(norm_add_le _ _).trans ?_, fun hy => by
      rw [(hC0 s hs x hx).2 hy, (hCy0 s hs x hx).2 hy, mul_zero, mul_zero, add_zero]⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos (pow_pos hs 2), abs_inv, abs_of_pos hs]
    have h1 : (s ^ 2)⁻¹ * |ξ 0| * ‖wkbMode L x₀ ξ ρ₀ s p x‖ ≤
        |ξ 0| * C0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      calc _ ≤ (s ^ 2)⁻¹ * |ξ 0| * (C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
            mul_le_mul_of_nonneg_left hC0' (by positivity)
        _ = _ := by ring
    have h2 : s⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s (p.derivY 0) x‖ ≤
        Cy0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      calc _ ≤ (s ^ 2)⁻¹ * (Cy0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
            mul_le_mul hs_inv_le hCy0' (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h3 : (|ξ 0| * C0 + Cy0) ≤ C := by
      dsimp [C]
      nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), abs_nonneg ρ₀,
        hC0_nn, hCy0_nn, hCy1_nn, hCt_nn]
    have h4 : (|ξ 0| * C0 + Cy0) * ((s ^ 2)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) ≤
        C * ((s ^ 2)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  · change ‖dirDeriv b3 (1 : Fin 2).castSucc (wkbMode L x₀ ξ ρ₀ s p) x‖ ≤ _ ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
        dirDeriv b3 (1 : Fin 2).castSucc (wkbMode L x₀ ξ ρ₀ s p) x = 0)
    rw [dirDeriv_wkbMode_tan]
    refine ⟨(norm_add_le _ _).trans ?_, fun hy => by
      rw [(hC0 s hs x hx).2 hy, (hCy1 s hs x hx).2 hy, mul_zero, mul_zero, add_zero]⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos (pow_pos hs 2), abs_inv, abs_of_pos hs]
    have h1 : (s ^ 2)⁻¹ * |ξ 1| * ‖wkbMode L x₀ ξ ρ₀ s p x‖ ≤
        |ξ 1| * C0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      calc _ ≤ (s ^ 2)⁻¹ * |ξ 1| * (C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
            mul_le_mul_of_nonneg_left hC0' (by positivity)
        _ = _ := by ring
    have h2 : s⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s (p.derivY 1) x‖ ≤
        Cy1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      calc _ ≤ (s ^ 2)⁻¹ * (Cy1 * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
            mul_le_mul hs_inv_le hCy1' (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have h3 : (|ξ 1| * C0 + Cy1) ≤ C := by
      dsimp [C]
      nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), abs_nonneg ρ₀,
        hC0_nn, hCy0_nn, hCy1_nn, hCt_nn]
    have h4 : (|ξ 1| * C0 + Cy1) * ((s ^ 2)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) ≤
        C * ((s ^ 2)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  · change ‖dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s p) x‖ ≤ _ ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
        dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s p) x = 0)
    rw [dirDeriv_wkbMode_norm]
    refine ⟨?_, fun hy => by
      rw [(hCt s hs x hx).2 hy, (hC0 s hs x hx).2 hy, mul_zero, sub_self, mul_zero]⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hs 2)]
    have hsub : ‖wkbMode L x₀ ξ ρ₀ s p.derivT x - ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p x‖ ≤
        (Ct + |ρ₀| * C0) * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |ρ₀| * ‖wkbMode L x₀ ξ ρ₀ s p x‖ ≤
          |ρ₀| * C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
        calc _ ≤ |ρ₀| * (C0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
              mul_le_mul_of_nonneg_left hC0' (abs_nonneg _)
          _ = _ := by ring
      linarith
    have h3 : Ct + |ρ₀| * C0 ≤ C := by
      dsimp [C]
      nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), abs_nonneg ρ₀,
        hC0_nn, hCy0_nn, hCy1_nn, hCt_nn]
    calc (s ^ 2)⁻¹ * ‖wkbMode L x₀ ξ ρ₀ s p.derivT x - ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p x‖
        ≤ (s ^ 2)⁻¹ * ((Ct + |ρ₀| * C0) * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ C * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
          have := mul_le_mul_of_nonneg_right h3
            (by positivity : 0 ≤ (s ^ 2)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D))
          linarith

private lemma dirDeriv_const_mul_C {i : Fin 3} (c : ℂ) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (x : R3) : dirDeriv b3 i (fun y => c * f y) x = c * dirDeriv b3 i f x := by
  unfold dirDeriv
  have h1 := ((hf.differentiable (by norm_num) x).hasFDerivAt.const_mul c).fderiv
  have h2 : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x := h1
  rw [h2]; simp

private lemma dirDeriv_add_C {i : Fin 3} {f g : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (x : R3) :
    dirDeriv b3 i (fun y => f y + g y) x = dirDeriv b3 i f x + dirDeriv b3 i g x := by
  unfold dirDeriv
  have h1 := ((hf.differentiable (by norm_num) x).hasFDerivAt.add
    (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x := h1
  rw [h2]; simp

private lemma dirDeriv_sub_C {i : Fin 3} {f g : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (x : R3) :
    dirDeriv b3 i (fun y => f y - g y) x = dirDeriv b3 i f x - dirDeriv b3 i g x := by
  unfold dirDeriv
  have h1 := ((hf.differentiable (by norm_num) x).hasFDerivAt.sub
    (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := h1
  rw [h2]; simp

private lemma dirDeriv_mul_C {i : Fin 3} {f g : R3 → ℂ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (x : R3) :
    dirDeriv b3 i (fun y => f y * g y) x =
      dirDeriv b3 i f x * g x + f x * dirDeriv b3 i g x := by
  unfold dirDeriv
  have h1 := ((hf.differentiable (by norm_num) x).hasFDerivAt.mul
    (hg.differentiable (by norm_num) x).hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x := h1
  rw [h2]; simp [mul_comm, add_comm]

private lemma dirDeriv_sum_C {ι : Type*} (S : Finset ι) {i : Fin 3} (f : ι → R3 → ℂ)
    (hf : ∀ a ∈ S, ContDiff ℝ 1 (f a)) (x : R3) :
    dirDeriv b3 i (fun y => ∑ a ∈ S, f a y) x = ∑ a ∈ S, dirDeriv b3 i (f a) x := by
  unfold dirDeriv
  have h1 := (HasFDerivAt.fun_sum fun a ha =>
    ((hf a ha).differentiable (by norm_num) x).hasFDerivAt).fderiv
  rw [h1, sum_apply]

private lemma wkbMode_deriv2_bound (L : ℝ) (x₀ ξ : R2) (ρ₀ : ℝ) (p : WkbPoly) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ x : R3, 0 ≤ x 2 + L / 2 →
      ∀ i j : Fin 3,
        ‖dirDeriv b3 i (dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s p)) x‖ ≤
          C * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D ∧
        ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
          dirDeriv b3 i (dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s p)) x = 0) := by
  obtain ⟨C0, D0, hC0_nn, hC0⟩ := wkbMode_deriv1_bound L x₀ ξ ρ₀ p
  obtain ⟨Cy0, Dy0, hCy0_nn, hCy0⟩ := wkbMode_deriv1_bound L x₀ ξ ρ₀ (p.derivY 0)
  obtain ⟨Cy1, Dy1, hCy1_nn, hCy1⟩ := wkbMode_deriv1_bound L x₀ ξ ρ₀ (p.derivY 1)
  obtain ⟨Ct, Dt, hCt_nn, hCt⟩ := wkbMode_deriv1_bound L x₀ ξ ρ₀ p.derivT
  set D : ℕ := max (max D0 Dy0) (max Dy1 Dt)
  set C : ℝ := (|ξ 0| + |ξ 1| + |ρ₀| + 1) * (C0 + Cy0 + Cy1 + Ct)
  refine ⟨C, D, by positivity, fun s hs hs1 x hx i j => ?_⟩
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  have ht_nn : 0 ≤ t := by positivity
  have h1t : 1 ≤ 1 + t := by linarith
  have hs_inv_le : s⁻¹ ≤ (s ^ 2)⁻¹ := by rw [inv_le_inv₀ hs (pow_pos hs 2)]; nlinarith
  have hs2_sq : (s ^ 2)⁻¹ * (s ^ 2)⁻¹ = (s ^ 4)⁻¹ := by
    have h0 : s ≠ 0 := hs.ne'; field_simp [h0]
  have hpow_le : ∀ d ≤ D, (1 + t) ^ d ≤ (1 + t) ^ D := fun d hd => pow_le_pow_right₀ h1t hd
  have hC0' := (hC0 s hs hs1 x hx i).1.trans (mul_le_mul_of_nonneg_left
    (hpow_le D0 ((le_max_left _ _).trans (le_max_left _ _))) (by positivity))
  have hCy0' := (hCy0 s hs hs1 x hx i).1.trans (mul_le_mul_of_nonneg_left
    (hpow_le Dy0 ((le_max_right _ _).trans (le_max_left _ _))) (by positivity))
  have hCy1' := (hCy1 s hs hs1 x hx i).1.trans (mul_le_mul_of_nonneg_left
    (hpow_le Dy1 ((le_max_left _ _).trans (le_max_right _ _))) (by positivity))
  have hCt' := (hCt s hs hs1 x hx i).1.trans (mul_le_mul_of_nonneg_left
    (hpow_le Dt ((le_max_right _ _).trans (le_max_right _ _))) (by positivity))
  have hsm : ∀ q : WkbPoly, ContDiff ℝ 1 (wkbMode L x₀ ξ ρ₀ s q) := fun q =>
    (contDiff_wkbMode L x₀ ξ ρ₀ s q).of_le (by simp)
  fin_cases j
  · have hfn : dirDeriv b3 (0 : Fin 3) (wkbMode L x₀ ξ ρ₀ s p) =
        fun y => (Complex.I * (((s ^ 2)⁻¹ * ξ 0 : ℝ) : ℂ)) * wkbMode L x₀ ξ ρ₀ s p y +
          ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY 0) y :=
      funext fun y => dirDeriv_wkbMode_tan L x₀ ξ ρ₀ s p 0 y
    change ‖dirDeriv b3 i (dirDeriv b3 0 (wkbMode L x₀ ξ ρ₀ s p)) x‖ ≤ _ ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
        dirDeriv b3 i (dirDeriv b3 0 (wkbMode L x₀ ξ ρ₀ s p)) x = 0)
    rw [hfn, dirDeriv_add_C (contDiff_const.mul (hsm p)) (contDiff_const.mul (hsm (p.derivY 0))),
      dirDeriv_const_mul_C _ (hsm p), dirDeriv_const_mul_C _ (hsm (p.derivY 0))]
    refine ⟨(norm_add_le _ _).trans ?_, fun hy => by
      rw [(hC0 s hs hs1 x hx i).2 hy, (hCy0 s hs hs1 x hx i).2 hy, mul_zero, mul_zero, add_zero]⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos (pow_pos hs 2), abs_inv, abs_of_pos hs]
    have h1 : (s ^ 2)⁻¹ * |ξ 0| * ‖dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s p) x‖ ≤
        |ξ 0| * C0 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      calc _ ≤ (s ^ 2)⁻¹ * |ξ 0| * (C0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
            mul_le_mul_of_nonneg_left hC0' (by positivity)
        _ = |ξ 0| * C0 * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹) * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
        _ = _ := by rw [hs2_sq]
    have h2 : s⁻¹ * ‖dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s (p.derivY 0)) x‖ ≤
        Cy0 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      calc _ ≤ (s ^ 2)⁻¹ * (Cy0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
            mul_le_mul hs_inv_le hCy0' (norm_nonneg _) (by positivity)
        _ = Cy0 * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹) * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
        _ = _ := by rw [hs2_sq]
    have h3 : (|ξ 0| * C0 + Cy0) ≤ C := by
      dsimp [C]
      nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), abs_nonneg ρ₀,
        hC0_nn, hCy0_nn, hCy1_nn, hCt_nn]
    have h4 := mul_le_mul_of_nonneg_right h3
      (by positivity : 0 ≤ (s ^ 4)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D))
    linarith
  · have hfn : dirDeriv b3 (1 : Fin 3) (wkbMode L x₀ ξ ρ₀ s p) =
        fun y => (Complex.I * (((s ^ 2)⁻¹ * ξ 1 : ℝ) : ℂ)) * wkbMode L x₀ ξ ρ₀ s p y +
          ((s⁻¹ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (p.derivY 1) y :=
      funext fun y => dirDeriv_wkbMode_tan L x₀ ξ ρ₀ s p 1 y
    change ‖dirDeriv b3 i (dirDeriv b3 1 (wkbMode L x₀ ξ ρ₀ s p)) x‖ ≤ _ ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
        dirDeriv b3 i (dirDeriv b3 1 (wkbMode L x₀ ξ ρ₀ s p)) x = 0)
    rw [hfn, dirDeriv_add_C (contDiff_const.mul (hsm p)) (contDiff_const.mul (hsm (p.derivY 1))),
      dirDeriv_const_mul_C _ (hsm p), dirDeriv_const_mul_C _ (hsm (p.derivY 1))]
    refine ⟨(norm_add_le _ _).trans ?_, fun hy => by
      rw [(hC0 s hs hs1 x hx i).2 hy, (hCy1 s hs hs1 x hx i).2 hy, mul_zero, mul_zero, add_zero]⟩
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_of_pos (pow_pos hs 2), abs_inv, abs_of_pos hs]
    have h1 : (s ^ 2)⁻¹ * |ξ 1| * ‖dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s p) x‖ ≤
        |ξ 1| * C0 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      calc _ ≤ (s ^ 2)⁻¹ * |ξ 1| * (C0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
            mul_le_mul_of_nonneg_left hC0' (by positivity)
        _ = |ξ 1| * C0 * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹) * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
        _ = _ := by rw [hs2_sq]
    have h2 : s⁻¹ * ‖dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s (p.derivY 1)) x‖ ≤
        Cy1 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      calc _ ≤ (s ^ 2)⁻¹ * (Cy1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
            mul_le_mul hs_inv_le hCy1' (norm_nonneg _) (by positivity)
        _ = Cy1 * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹) * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
        _ = _ := by rw [hs2_sq]
    have h3 : (|ξ 1| * C0 + Cy1) ≤ C := by
      dsimp [C]
      nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), abs_nonneg ρ₀,
        hC0_nn, hCy0_nn, hCy1_nn, hCt_nn]
    have h4 := mul_le_mul_of_nonneg_right h3
      (by positivity : 0 ≤ (s ^ 4)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D))
    linarith
  · have hfn : dirDeriv b3 (2 : Fin 3) (wkbMode L x₀ ξ ρ₀ s p) =
        fun y => (((s ^ 2)⁻¹ : ℝ) : ℂ) *
          (wkbMode L x₀ ξ ρ₀ s p.derivT y - ((ρ₀ : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s p y) :=
      funext fun y => dirDeriv_wkbMode_norm L x₀ ξ ρ₀ s p y
    change ‖dirDeriv b3 i (dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s p)) x‖ ≤ _ ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ →
        dirDeriv b3 i (dirDeriv b3 2 (wkbMode L x₀ ξ ρ₀ s p)) x = 0)
    rw [hfn, dirDeriv_const_mul_C _ ((hsm p.derivT).sub (contDiff_const.mul (hsm p))),
      dirDeriv_sub_C (hsm p.derivT) (contDiff_const.mul (hsm p)), dirDeriv_const_mul_C _ (hsm p)]
    refine ⟨?_, fun hy => by
      rw [(hCt s hs hs1 x hx i).2 hy, (hC0 s hs hs1 x hx i).2 hy, mul_zero, sub_self, mul_zero]⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hs 2)]
    have hsub : ‖dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s p.derivT) x -
        ((ρ₀ : ℝ) : ℂ) * dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s p) x‖ ≤
        (Ct + |ρ₀| * C0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |ρ₀| * ‖dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s p) x‖ ≤
          |ρ₀| * C0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
        calc _ ≤ |ρ₀| * (C0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
              mul_le_mul_of_nonneg_left hC0' (abs_nonneg _)
          _ = _ := by ring
      linarith
    have h3 : Ct + |ρ₀| * C0 ≤ C := by
      dsimp [C]
      nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), abs_nonneg ρ₀,
        hC0_nn, hCy0_nn, hCy1_nn, hCt_nn]
    calc (s ^ 2)⁻¹ * ‖dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s p.derivT) x -
          ((ρ₀ : ℝ) : ℂ) * dirDeriv b3 i (wkbMode L x₀ ξ ρ₀ s p) x‖
        ≤ (s ^ 2)⁻¹ * ((Ct + |ρ₀| * C0) * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
      _ = (Ct + |ρ₀| * C0) * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹) * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
      _ = (Ct + |ρ₀| * C0) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by rw [hs2_sq]
      _ ≤ C * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
          have := mul_le_mul_of_nonneg_right h3
            (by positivity : 0 ≤ (s ^ 4)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D))
          linarith

private lemma dirDeriv_eta_C {L r₀ : ℝ} (hr₀ : 0 < r₀) (i : Fin 3) (x : R3) :
    dirDeriv b3 i (fun y : R3 => ((etaBump r₀ hr₀ (y 2 + L / 2) : ℝ) : ℂ)) x =
      if i = 2 then ((deriv (etaBump r₀ hr₀) (x 2 + L / 2) : ℝ) : ℂ) else 0 := by
  let η := etaBump r₀ hr₀
  have hη_sm : ContDiff ℝ (⊤ : ℕ∞) (η : ℝ → ℝ) := η.contDiff
  have hφ : HasDerivAt (fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) (if i = 2 then 1 else 0) 0 := by
    have h1 : (fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) =
        fun τ => (x 2 + L / 2) + (if i = 2 then 1 else 0) * τ := by
      funext τ; fin_cases i <;> simp [b3]; ring
    rw [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (if i = 2 then (1 : ℝ) else 0)).const_add
      (x 2 + L / 2)
  have hdir : dirDeriv b3 i (fun y : R3 => ((η (y 2 + L / 2) : ℝ) : ℂ)) x =
      deriv (fun τ : ℝ => ((η ((x + τ • b3 i) 2 + L / 2) : ℝ) : ℂ)) 0 := by
    unfold dirDeriv
    have hf : ContDiff ℝ 1 (fun y : R3 => ((η (y 2 + L / 2) : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hη_sm.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const))).of_le (by simp)
    have hline : HasDerivAt (fun τ : ℝ => x + τ • b3 i) (b3 i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 i)).const_add x
    have hfx : HasFDerivAt (fun y : R3 => ((η (y 2 + L / 2) : ℝ) : ℂ))
        (fderiv ℝ (fun y : R3 => ((η (y 2 + L / 2) : ℝ) : ℂ)) x)
        ((fun τ : ℝ => x + τ • b3 i) 0) := by
      simpa using (hf.differentiable (by norm_num) x).hasFDerivAt
    exact (hfx.comp_hasDerivAt (0 : ℝ) hline).deriv.symm
  rw [hdir]
  have harg0 : (fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) 0 = x 2 + L / 2 := by simp
  have hηx : HasDerivAt (η : ℝ → ℝ) (deriv η (x 2 + L / 2))
      ((fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) 0) := by
    rw [harg0]; exact (hη_sm.differentiable (by simp) (x 2 + L / 2)).hasDerivAt
  have h1 := HasDerivAt.comp (0 : ℝ) hηx hφ
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  change deriv (Complex.ofRealCLM ∘ (η : ℝ → ℝ) ∘ fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) 0 = _
  rw [hd.deriv]; split_ifs <;> simp [η, Complex.ofRealCLM_apply]

private lemma dirDeriv_deriv_eta_C {L r₀ : ℝ} (hr₀ : 0 < r₀) (i : Fin 3) (x : R3) :
    dirDeriv b3 i (fun y : R3 => ((deriv (etaBump r₀ hr₀) (y 2 + L / 2) : ℝ) : ℂ)) x =
      if i = 2 then ((deriv (deriv (etaBump r₀ hr₀)) (x 2 + L / 2) : ℝ) : ℂ) else 0 := by
  let η' : ℝ → ℝ := deriv (etaBump r₀ hr₀)
  have hη'_sm : ContDiff ℝ (⊤ : ℕ∞) η' :=
    (contDiff_infty_iff_deriv.mp (etaBump r₀ hr₀).contDiff).2
  have hφ : HasDerivAt (fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) (if i = 2 then 1 else 0) 0 := by
    have h1 : (fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) =
        fun τ => (x 2 + L / 2) + (if i = 2 then 1 else 0) * τ := by
      funext τ; fin_cases i <;> simp [b3]; ring
    rw [h1]
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (if i = 2 then (1 : ℝ) else 0)).const_add
      (x 2 + L / 2)
  have hdir : dirDeriv b3 i (fun y : R3 => ((η' (y 2 + L / 2) : ℝ) : ℂ)) x =
      deriv (fun τ : ℝ => ((η' ((x + τ • b3 i) 2 + L / 2) : ℝ) : ℂ)) 0 := by
    unfold dirDeriv
    have hf : ContDiff ℝ 1 (fun y : R3 => ((η' (y 2 + L / 2) : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.contDiff.comp (hη'_sm.comp
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const))).of_le (by simp)
    have hline : HasDerivAt (fun τ : ℝ => x + τ • b3 i) (b3 i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 i)).const_add x
    have hfx : HasFDerivAt (fun y : R3 => ((η' (y 2 + L / 2) : ℝ) : ℂ))
        (fderiv ℝ (fun y : R3 => ((η' (y 2 + L / 2) : ℝ) : ℂ)) x)
        ((fun τ : ℝ => x + τ • b3 i) 0) := by
      simpa using (hf.differentiable (by norm_num) x).hasFDerivAt
    exact (hfx.comp_hasDerivAt (0 : ℝ) hline).deriv.symm
  rw [hdir]
  have harg0 : (fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) 0 = x 2 + L / 2 := by simp
  have hη'x : HasDerivAt η' (deriv η' (x 2 + L / 2))
      ((fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) 0) := by
    rw [harg0]; exact (hη'_sm.differentiable (by simp) (x 2 + L / 2)).hasDerivAt
  have h1 := HasDerivAt.comp (0 : ℝ) hη'x hφ
  have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  change deriv (Complex.ofRealCLM ∘ η' ∘ fun τ : ℝ => (x + τ • b3 i) 2 + L / 2) 0 = _
  rw [hd.deriv]; split_ifs <;> simp [η', Complex.ofRealCLM_apply]

/-- Uniform 1st- and 2nd-derivative pointwise bounds (plus exact vanishing outside the support
`0 ≤ z ≤ r₀`, `‖proj2 x - x₀‖ < s / 2`) for any WKB quasimode `wkbQuasimode`. -/
private lemma wkbQuasimode_deriv12_bound (A : AnisoMatR 3) (L : ℝ) (x₀ ξ : R2) (ρ₀ r₀ : ℝ)
    (hr₀ : 0 < r₀) (K : ℕ) :
    ∃ (C : ℝ) (D : ℕ), 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ 1 → ∀ x : R3, 0 ≤ x 2 + L / 2 →
      let v := wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s
      (∀ j : Fin 3,
        ‖dirDeriv b3 j v x‖ ≤
          C * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D ∧
        ((r₀ < x 2 + L / 2 ∨ (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖) → dirDeriv b3 j v x = 0)) ∧
      (∀ i j : Fin 3,
        ‖dirDeriv b3 i (dirDeriv b3 j v) x‖ ≤
          C * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * ((s ^ 2)⁻¹ * (x 2 + L / 2))) *
            (1 + (s ^ 2)⁻¹ * (x 2 + L / 2)) ^ D ∧
        ((r₀ < x 2 + L / 2 ∨ (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖) →
          dirDeriv b3 i (dirDeriv b3 j v) x = 0)) := by
  obtain ⟨Mη, hMη_nn, hMη⟩ := etaBump_deriv012_bounds r₀ hr₀
  let wn : ℕ → WkbPoly := fun n => wkbSeq A (pt3 x₀ (-L / 2)) ξ ρ₀ n
  choose C0 hC0_nn hC0 using fun n => wkbMode_norm_bound L x₀ ξ ρ₀ (wn n)
  choose C1 D1 hC1_nn hC1 using fun n => wkbMode_deriv1_bound L x₀ ξ ρ₀ (wn n)
  choose C2 D2 hC2_nn hC2 using fun n => wkbMode_deriv2_bound L x₀ ξ ρ₀ (wn n)
  set D : ℕ := (Finset.range (K + 1)).sup fun n => max (wn n).deg (max (D1 n) (D2 n))
  set S0 : ℝ := ∑ n ∈ Finset.range (K + 1), C0 n
  set S1 : ℝ := ∑ n ∈ Finset.range (K + 1), C1 n
  set S2 : ℝ := ∑ n ∈ Finset.range (K + 1), C2 n
  have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun n _ => hC0_nn n
  have hS1_nn : 0 ≤ S1 := Finset.sum_nonneg fun n _ => hC1_nn n
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun n _ => hC2_nn n
  set C : ℝ := Mη * (S0 + 2 * S1 + S2)
  refine ⟨C, D, by positivity, fun s hs hs1 x hx => ?_⟩
  set t : ℝ := (s ^ 2)⁻¹ * (x 2 + L / 2)
  have ht_nn : 0 ≤ t := by positivity
  have h1t : 1 ≤ 1 + t := by linarith
  have hs2_ge1 : 1 ≤ (s ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hs 2)).mpr (pow_le_one₀ hs.le hs1)
  have hs4_ge1 : 1 ≤ (s ^ 4)⁻¹ := (one_le_inv₀ (pow_pos hs 4)).mpr (pow_le_one₀ hs.le hs1)
  have hs2_le4 : (s ^ 2)⁻¹ ≤ (s ^ 4)⁻¹ := by
    rw [inv_le_inv₀ (pow_pos hs 2) (pow_pos hs 4)]
    exact pow_le_pow_of_le_one hs.le hs1 (by omega)
  let ηf : R3 → ℂ := fun y => ((etaBump r₀ hr₀ (y 2 + L / 2) : ℝ) : ℂ)
  let η'f : R3 → ℂ := fun y => ((deriv (etaBump r₀ hr₀) (y 2 + L / 2) : ℝ) : ℂ)
  have hcoord2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : R3 => y 2 + L / 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const
  have hηf_sm : ContDiff ℝ 1 ηf :=
    (Complex.ofRealCLM.contDiff.comp ((etaBump r₀ hr₀).contDiff.comp hcoord2)).of_le (by simp)
  have hη'f_sm : ContDiff ℝ 1 η'f :=
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_infty_iff_deriv.mp (etaBump r₀ hr₀).contDiff).2.comp hcoord2)).of_le (by simp)
  let U : R3 → ℂ := fun y => ∑ n ∈ Finset.range (K + 1),
    ((s ^ n : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wn n) y
  have hU_sm : ContDiff ℝ 2 U :=
    (ContDiff.sum fun n _ => contDiff_const.mul (contDiff_wkbMode L x₀ ξ ρ₀ s (wn n))).of_le
      (by simp)
  have hU1_sm : ∀ j : Fin 3, ContDiff ℝ 1 (dirDeriv b3 j U) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).contDiff.comp
      (hU_sm.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  have hU0_bd : ‖U x‖ ≤ S0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ → U x = 0) := by
    refine ⟨(norm_sum_le _ _).trans ?_, fun hy => Finset.sum_eq_zero fun n _ => by
      rw [(hC0 n s hs x hx).2 hy, mul_zero]⟩
    calc ∑ n ∈ Finset.range (K + 1), ‖((s ^ n : ℝ) : ℂ) * wkbMode L x₀ ξ ρ₀ s (wn n) x‖
        ≤ ∑ n ∈ Finset.range (K + 1), C0 n * Real.exp (-ρ₀ * t) * (1 + t) ^ D :=
          Finset.sum_le_sum fun n hn => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs n)]
            have hsn : s ^ n ≤ 1 := pow_le_one₀ hs.le hs1
            have hd : (wn n).deg ≤ D :=
              (le_max_left _ _).trans (Finset.le_sup (f := fun m =>
                max (wn m).deg (max (D1 m) (D2 m))) hn)
            calc s ^ n * ‖wkbMode L x₀ ξ ρ₀ s (wn n) x‖
                ≤ 1 * (C0 n * Real.exp (-ρ₀ * t) * (1 + t) ^ (wn n).deg) :=
                  mul_le_mul hsn (hC0 n s hs x hx).1 (norm_nonneg _) zero_le_one
              _ ≤ C0 n * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t hd)
                    (by have := hC0_nn n; positivity)
      _ = S0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
          simp only [S0, Finset.sum_mul]
  have hU1_eq : ∀ (j : Fin 3) (y : R3), dirDeriv b3 j U y =
      ∑ n ∈ Finset.range (K + 1),
        ((s ^ n : ℝ) : ℂ) * dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n)) y := fun j y => by
    rw [dirDeriv_sum_C _ _ (fun n _ => contDiff_const.mul
      ((contDiff_wkbMode L x₀ ξ ρ₀ s (wn n)).of_le (by simp)))]
    exact Finset.sum_congr rfl fun n _ =>
      dirDeriv_const_mul_C _ ((contDiff_wkbMode L x₀ ξ ρ₀ s (wn n)).of_le (by simp)) y
  have hU1_bd : ∀ j : Fin 3, ‖dirDeriv b3 j U x‖ ≤ S1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) *
      (1 + t) ^ D ∧ ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ → dirDeriv b3 j U x = 0) := fun j => by
    rw [hU1_eq j x]
    refine ⟨(norm_sum_le _ _).trans ?_, fun hy => Finset.sum_eq_zero fun n _ => by
      rw [(hC1 n s hs hs1 x hx j).2 hy, mul_zero]⟩
    calc ∑ n ∈ Finset.range (K + 1),
          ‖((s ^ n : ℝ) : ℂ) * dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n)) x‖
        ≤ ∑ n ∈ Finset.range (K + 1), C1 n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D :=
          Finset.sum_le_sum fun n hn => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs n)]
            have hd : D1 n ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans
              (Finset.le_sup (f := fun m => max (wn m).deg (max (D1 m) (D2 m))) hn)
            calc s ^ n * ‖dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n)) x‖
                ≤ 1 * (C1 n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D1 n) :=
                  mul_le_mul (pow_le_one₀ hs.le hs1) (hC1 n s hs hs1 x hx j).1 (norm_nonneg _)
                    zero_le_one
              _ ≤ C1 n * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t hd)
                    (by have := hC1_nn n; positivity)
      _ = S1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by simp only [S1, Finset.sum_mul]
  have hU2_bd : ∀ i j : Fin 3, ‖dirDeriv b3 i (dirDeriv b3 j U) x‖ ≤
      S2 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D ∧
      ((1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖ → dirDeriv b3 i (dirDeriv b3 j U) x = 0) :=
    fun i j => by
    have heq : dirDeriv b3 j U = fun y => ∑ n ∈ Finset.range (K + 1),
        ((s ^ n : ℝ) : ℂ) * dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n)) y := funext (hU1_eq j)
    have hsm_d : ∀ n : ℕ, ContDiff ℝ 1 (dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n))) := fun n =>
      (ContinuousLinearMap.apply ℝ ℂ (b3 j)).contDiff.comp
        (((contDiff_wkbMode L x₀ ξ ρ₀ s (wn n)).of_le (by simp)).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hterm_sm : ∀ n : ℕ, ContDiff ℝ 1
        (fun y => ((s ^ n : ℝ) : ℂ) * dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n)) y) :=
      fun n => contDiff_const.mul (hsm_d n)
    rw [heq, dirDeriv_sum_C _ _ fun n _ => hterm_sm n]
    have hsum_eq : (∑ n ∈ Finset.range (K + 1),
        dirDeriv b3 i (fun y => ((s ^ n : ℝ) : ℂ) *
          dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n)) y) x) =
        ∑ n ∈ Finset.range (K + 1),
          ((s ^ n : ℝ) : ℂ) * dirDeriv b3 i (dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n))) x :=
      Finset.sum_congr rfl fun n _ => dirDeriv_const_mul_C _ (hsm_d n) x
    rw [hsum_eq]
    refine ⟨(norm_sum_le _ _).trans ?_, fun hy => Finset.sum_eq_zero fun n _ => by
      rw [(hC2 n s hs hs1 x hx i j).2 hy, mul_zero]⟩
    calc ∑ n ∈ Finset.range (K + 1),
          ‖((s ^ n : ℝ) : ℂ) * dirDeriv b3 i (dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n))) x‖
        ≤ ∑ n ∈ Finset.range (K + 1), C2 n * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D :=
          Finset.sum_le_sum fun n hn => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs n)]
            have hd : D2 n ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans
              (Finset.le_sup (f := fun m => max (wn m).deg (max (D1 m) (D2 m))) hn)
            calc s ^ n * ‖dirDeriv b3 i (dirDeriv b3 j (wkbMode L x₀ ξ ρ₀ s (wn n))) x‖
                ≤ 1 * (C2 n * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D2 n) :=
                  mul_le_mul (pow_le_one₀ hs.le hs1) (hC2 n s hs hs1 x hx i j).1 (norm_nonneg _)
                    zero_le_one
              _ ≤ C2 n * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1t hd)
                    (by have := hC2_nn n; positivity)
      _ = S2 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by simp only [S2, Finset.sum_mul]
  have hv_eq : wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s = fun y => ηf y * U y := rfl
  have hdv_eq : ∀ (j : Fin 3) (y : R3),
      dirDeriv b3 j (wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s) y =
        (if j = 2 then η'f y * U y else 0) + ηf y * dirDeriv b3 j U y := fun j y => by
    rw [hv_eq, dirDeriv_mul_C hηf_sm (hU_sm.of_le (by norm_num)), dirDeriv_eta_C hr₀ j y]
    split_ifs <;> simp [η'f]
  have hη0_bd : ‖ηf x‖ ≤ Mη := by
    simpa [ηf, Complex.norm_real, Real.norm_eq_abs] using (hMη (x 2 + L / 2)).1
  have hη1_bd : ‖η'f x‖ ≤ Mη := by
    simpa [η'f, Complex.norm_real, Real.norm_eq_abs] using (hMη (x 2 + L / 2)).2.1
  have hη2_bd : ‖((deriv (deriv (etaBump r₀ hr₀)) (x 2 + L / 2) : ℝ) : ℂ)‖ ≤ Mη := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using (hMη (x 2 + L / 2)).2.2.1
  have hE_nn : 0 ≤ Real.exp (-ρ₀ * t) * (1 + t) ^ D := by positivity
  refine ⟨fun j => ?_, fun i j => ?_⟩
  · dsimp only
    rw [hdv_eq j x]
    refine ⟨(norm_add_le _ _).trans ?_, fun hsup => ?_⟩
    · have ht1 : ‖if j = 2 then η'f x * U x else 0‖ ≤
          Mη * S0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
        split_ifs
        · rw [norm_mul]
          calc ‖η'f x‖ * ‖U x‖ ≤ Mη * (S0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
                mul_le_mul hη1_bd hU0_bd.1 (norm_nonneg _) hMη_nn
            _ = (Mη * S0 * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) * 1 := by ring
            _ ≤ (Mη * S0 * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) * (s ^ 2)⁻¹ :=
                mul_le_mul_of_nonneg_left hs2_ge1 (by positivity)
            _ = Mη * S0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
        · rw [norm_zero]; positivity
      have ht2 : ‖ηf x * dirDeriv b3 j U x‖ ≤
          Mη * S1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
        rw [norm_mul]
        calc ‖ηf x‖ * ‖dirDeriv b3 j U x‖
            ≤ Mη * (S1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
              mul_le_mul hη0_bd (hU1_bd j).1 (norm_nonneg _) hMη_nn
          _ = Mη * S1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
      calc _ ≤ Mη * S0 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D +
            Mη * S1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := add_le_add ht1 ht2
        _ = (Mη * S0 + Mη * S1) * ((s ^ 2)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) := by ring
        _ ≤ C * ((s ^ 2)⁻¹ * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) :=
            mul_le_mul_of_nonneg_right (by dsimp only [C]; nlinarith) (by positivity)
        _ = C * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
    · rcases hsup with hz | hy
      · obtain ⟨hz0, hz1, _⟩ := (hMη (x 2 + L / 2)).2.2.2 hz
        split_ifs <;> simp [ηf, η'f, hz0, hz1]
      · rw [hU0_bd.2 hy, (hU1_bd j).2 hy]; split_ifs <;> simp
  · dsimp only
    have hdv_fn : dirDeriv b3 j (wkbQuasimode A L x₀ ξ ρ₀ r₀ hr₀ K s) =
        fun y => (if j = 2 then η'f y * U y else 0) + ηf y * dirDeriv b3 j U y :=
      funext (hdv_eq j)
    rw [hdv_fn]
    have hfirst_sm : ContDiff ℝ 1 (fun y => if j = 2 then η'f y * U y else 0) := by
      split_ifs
      · exact hη'f_sm.mul (hU_sm.of_le (by norm_num))
      · exact contDiff_const
    rw [dirDeriv_add_C hfirst_sm (hηf_sm.mul (hU1_sm j)),
      dirDeriv_mul_C hηf_sm (hU1_sm j), dirDeriv_eta_C hr₀ i x]
    have hfirst_val : dirDeriv b3 i (fun y => if j = 2 then η'f y * U y else 0) x =
        if j = 2 then
          ((if i = 2 then ((deriv (deriv (etaBump r₀ hr₀)) (x 2 + L / 2) : ℝ) : ℂ) else 0) * U x +
            η'f x * dirDeriv b3 i U x)
        else 0 := by
      by_cases hj : j = 2
      · simp only [hj, ↓reduceIte]
        rw [dirDeriv_mul_C hη'f_sm (hU_sm.of_le (by norm_num)), dirDeriv_deriv_eta_C hr₀ i x]
      · simp only [hj, ↓reduceIte]
        change (fderiv ℝ (Function.const R3 (0 : ℂ)) x) (b3 i) = 0
        rw [fderiv_const]; simp
    rw [hfirst_val]
    refine ⟨(norm_add_le _ _).trans ?_, fun hsup => ?_⟩
    · have ht1 : ‖if j = 2 then
          ((if i = 2 then ((deriv (deriv (etaBump r₀ hr₀)) (x 2 + L / 2) : ℝ) : ℂ) else 0) * U x +
            η'f x * dirDeriv b3 i U x) else 0‖ ≤
          Mη * (S0 + S1) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
        by_cases hj : j = 2
        · simp only [hj, ↓reduceIte]
          refine (norm_add_le _ _).trans ?_
          have ha : ‖(if i = 2 then ((deriv (deriv (etaBump r₀ hr₀)) (x 2 + L / 2) : ℝ) : ℂ)
              else 0) * U x‖ ≤ Mη * S0 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
            split_ifs
            · rw [norm_mul]
              calc _ ≤ Mη * (S0 * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
                    mul_le_mul hη2_bd hU0_bd.1 (norm_nonneg _) hMη_nn
                _ = (Mη * S0 * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) * 1 := by ring
                _ ≤ (Mη * S0 * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) * (s ^ 4)⁻¹ :=
                    mul_le_mul_of_nonneg_left hs4_ge1 (by positivity)
                _ = Mη * S0 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
            · rw [zero_mul, norm_zero]; positivity
          have hb : ‖η'f x * dirDeriv b3 i U x‖ ≤
              Mη * S1 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
            rw [norm_mul]
            calc _ ≤ Mη * (S1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
                  mul_le_mul hη1_bd (hU1_bd i).1 (norm_nonneg _) hMη_nn
              _ = (Mη * S1 * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) * (s ^ 2)⁻¹ := by ring
              _ ≤ (Mη * S1 * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) * (s ^ 4)⁻¹ :=
                  mul_le_mul_of_nonneg_left hs2_le4 (by positivity)
              _ = Mη * S1 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
          calc _ ≤ Mη * S0 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D +
                Mη * S1 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := add_le_add ha hb
            _ = Mη * (S0 + S1) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
        · simp only [hj, ↓reduceIte, norm_zero]; positivity
      have ht2 : ‖(if i = 2 then ((deriv (etaBump r₀ hr₀) (x 2 + L / 2) : ℝ) : ℂ) else 0) *
            dirDeriv b3 j U x + ηf x * dirDeriv b3 i (dirDeriv b3 j U) x‖ ≤
          Mη * (S1 + S2) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
        refine (norm_add_le _ _).trans ?_
        have ha : ‖(if i = 2 then ((deriv (etaBump r₀ hr₀) (x 2 + L / 2) : ℝ) : ℂ) else 0) *
            dirDeriv b3 j U x‖ ≤ Mη * S1 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
          split_ifs
          · rw [norm_mul]
            calc _ ≤ Mη * (S1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
                  mul_le_mul hη1_bd (hU1_bd j).1 (norm_nonneg _) hMη_nn
              _ = (Mη * S1 * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) * (s ^ 2)⁻¹ := by ring
              _ ≤ (Mη * S1 * (Real.exp (-ρ₀ * t) * (1 + t) ^ D)) * (s ^ 4)⁻¹ :=
                  mul_le_mul_of_nonneg_left hs2_le4 (by positivity)
              _ = Mη * S1 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
          · rw [zero_mul, norm_zero]; positivity
        have hb : ‖ηf x * dirDeriv b3 i (dirDeriv b3 j U) x‖ ≤
            Mη * S2 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by
          rw [norm_mul]
          calc _ ≤ Mη * (S2 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D) :=
                mul_le_mul hη0_bd (hU2_bd i j).1 (norm_nonneg _) hMη_nn
            _ = Mη * S2 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
        calc _ ≤ Mη * S1 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D +
              Mη * S2 * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := add_le_add ha hb
          _ = Mη * (S1 + S2) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by ring
      calc _ ≤ Mη * (S0 + S1) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D +
            Mη * (S1 + S2) * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := add_le_add ht1 ht2
        _ = C * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ D := by dsimp only [C]; ring
    · rcases hsup with hz | hy
      · obtain ⟨hz0, hz1, hz2⟩ := (hMη (x 2 + L / 2)).2.2.2 hz
        split_ifs <;> simp [ηf, η'f, hz0, hz1, hz2]
      · rw [hU0_bd.2 hy, (hU1_bd i).2 hy, (hU1_bd j).2 hy, (hU2_bd i j).2 hy]
        split_ifs <;> simp

private lemma divAnisoOpND_add_real {A E : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => E x i j))
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    divAnisoOpND b3 (anisoRealToC (fun y => A y + E y)) u x =
      divAnisoOpND b3 (anisoRealToC A) u x + divAnisoOpND b3 (anisoRealToC E) u x := by
  have hdu : ∀ j : Fin 3, ContDiff ℝ 1 (dirDeriv b3 j u) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).contDiff.comp
      (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  unfold divAnisoOpND
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfn : (fun y => ∑ j : Fin 3, anisoRealToC (fun z => A z + E z) y i j * dirDeriv b3 j u y) =
      fun y => (∑ j : Fin 3, anisoRealToC A y i j * dirDeriv b3 j u y) +
        (∑ j : Fin 3, anisoRealToC E y i j * dirDeriv b3 j u y) := funext fun y => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp [anisoRealToC, add_mul]
  rw [hfn]
  exact dirDeriv_add_C
    (ContDiff.sum fun j _ => (Complex.ofRealCLM.contDiff.comp ((hA i j).of_le (by simp))).mul
      (hdu j))
    (ContDiff.sum fun j _ => (Complex.ofRealCLM.contDiff.comp ((hE i j).of_le (by simp))).mul
      (hdu j)) x

private lemma divAnisoOpND_expand_real {E : AnisoMatR 3}
    (hE : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => E x i j))
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    divAnisoOpND b3 (anisoRealToC E) u x =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (((iterDirDerivR i 1 (fun y => E y i j) x : ℝ) : ℂ) * dirDeriv b3 j u x +
          ((E x i j : ℝ) : ℂ) * dirDeriv b3 i (dirDeriv b3 j u) x) := by
  have hdu : ∀ j : Fin 3, ContDiff ℝ 1 (dirDeriv b3 j u) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).contDiff.comp
      (hu.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
  unfold divAnisoOpND
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm_sm : ∀ j : Fin 3,
      ContDiff ℝ 1 (fun y => anisoRealToC E y i j * dirDeriv b3 j u y) := fun j =>
    (Complex.ofRealCLM.contDiff.comp ((hE i j).of_le (by simp))).mul (hdu j)
  rw [dirDeriv_sum_C _ _ fun j _ => hterm_sm j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hEj : ContDiff ℝ 1 (fun y => anisoRealToC E y i j) :=
    Complex.ofRealCLM.contDiff.comp ((hE i j).of_le (by simp))
  rw [dirDeriv_mul_C hEj (hdu j)]
  have hdE : dirDeriv b3 i (fun y => anisoRealToC E y i j) x =
      ((iterDirDerivR i 1 (fun y => E y i j) x : ℝ) : ℂ) := by
    have h1 := ((hE i j).differentiable (by simp) x).hasFDerivAt
    have h2 : HasFDerivAt (fun y => anisoRealToC E y i j)
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y => E y i j) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x h1
    unfold dirDeriv iterDirDerivR
    rw [h2.fderiv]; rfl
  rw [hdE]; rfl

/-- **Order-`N` Boundary-Normal-Gauge `L²(Q_L)` WKB Residual (`O(s^{2(K-1)})`):**
if `A` is in order-`(2 * P - 1)` boundary-normal gauge on `B(x₀, δ) × {-L/2}` with `P ≥ 2` and
`K - 1 ≤ 2 * P - 4`, then the WKB quasimode built from the exact-normal-gauge projection
`bngProj A` satisfies `∫_{Q_L} ‖div(A ∇v_K)‖² ≤ C * s ^ (2 * (K - 1))`. -/
theorem wkbQuasimode_L2_residual_of_orderN_bng {L c C_max δ ρ₀ r₀ s_max : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ) (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀δ : r₀ ≤ δ / 4)
    {x₀ ξ : R2} {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C_max A)
    {P K : ℕ} (hP : 2 ≤ P) (hK : 1 ≤ K) (hKP : K - 1 ≤ 2 * P - 4)
    (hBNG : IsOrderNBdryNormalGauge L x₀ δ (2 * P - 1) A)
    (heik : A (pt3 x₀ (-L / 2)) 2 2 * ρ₀ ^ 2 =
      ∑ α : Fin 2, ∑ β : Fin 2, A (pt3 x₀ (-L / 2)) α.castSucc β.castSucc * ξ α * ξ β)
    (hs_le1 : s_max ≤ 1) (hs_δ : s_max ≤ δ)
    (hs_box0 : s_max / 2 < L / 2 - |x₀ 0|) (hs_box1 : s_max / 2 < L / 2 - |x₀ 1|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ s_max →
      ∫ x in boxSetND b3 L,
        ‖divAnisoOpND b3 (anisoRealToC A)
          (wkbQuasimode (bngProj A) L x₀ ξ ρ₀ r₀ hr₀ K s) x‖ ^ 2 ≤
        C * s ^ (2 * (K - 1)) := by
  set Ap := bngProj A
  have hAp_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => Ap x i j) :=
    contDiff_bngProj hc hA hE
  have hAp_eq_p0 : Ap (pt3 x₀ (-L / 2)) = A (pt3 x₀ (-L / 2)) := by
    ext i j
    exact iterDirDerivR_bngProj_eq hc hA hE hBNG (Metric.mem_ball_self hδ) (Nat.zero_le _) i j
  have hAp22_ne : Ap (pt3 x₀ (-L / 2)) 2 2 ≠ 0 := by
    rw [hAp_eq_p0]; exact (hc.trans_le (elliptic_diag_ge hE _ 2)).ne'
  have heik_p : Ap (pt3 x₀ (-L / 2)) 2 2 * ρ₀ ^ 2 =
      ∑ α : Fin 2, ∑ β : Fin 2, Ap (pt3 x₀ (-L / 2)) α.castSucc β.castSucc * ξ α * ξ β := by
    simpa only [hAp_eq_p0] using heik
  set r_g : ℝ := s_max / 2 + r₀ + 1
  have hAp_bng : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) Ap := fun x _ =>
    isBdryNormalGauge_bngProj hc hE x trivial
  obtain ⟨CR, hCR_nn, hCR⟩ := wkbQuasimode_L2_residual hAp_sm hL hρ₀ hr₀ hAp22_ne hAp_bng heik_p
    hK hs_le1 (by dsimp [r_g]; linarith) hs_box0 hs_box1
  let E : AnisoMatR 3 := fun x => A x - Ap x
  have hE_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => E x i j) := fun i j =>
    (hA i j).sub (hAp_sm i j)
  have hE_bd : ∃ CE : ℝ, 0 ≤ CE ∧ ∀ x' ∈ Metric.closedBall x₀ (δ / 2), ∀ z : ℝ, 0 ≤ z → z ≤ r₀ →
      ∀ i j : Fin 3,
        |E (pt3 x' (-L / 2 + z)) i j| ≤ CE * z ^ (2 * P) ∧
        ∀ l : Fin 3, |iterDirDerivR l 1 (fun y => E y i j) (pt3 x' (-L / 2 + z))| ≤ CE * z ^ P := by
    have hpt : ∀ i j : Fin 3, ∃ m : ℝ, 0 ≤ m ∧ ∀ x' ∈ Metric.closedBall x₀ (δ / 2),
        ∀ z : ℝ, 0 ≤ z → z ≤ r₀ →
          |E (pt3 x' (-L / 2 + z)) i j| ≤ m * z ^ (2 * P) ∧
          ∀ l : Fin 3, |iterDirDerivR l 1 (fun y => E y i j) (pt3 x' (-L / 2 + z))| ≤ m * z ^ P :=
      fun i j => uniform_taylor_vanish_and_deriv_bound hδ hr₀ hr₀1 hr₀δ (by omega) (hE_sm i j)
        (fun y' hy' k hk => iterDirDerivR_sub_bngProj_eq_zero hc hA hE hBNG y' hy' k hk i j)
    choose m hm_nn hm using hpt
    refine ⟨∑ i : Fin 3, ∑ j : Fin 3, m i j,
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hm_nn i j,
      fun x' hx' z hz hzr i j => ?_⟩
    have hle : m i j ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, m i' j' :=
      (Finset.single_le_sum (fun j' _ => hm_nn i j') (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hm_nn i' j')
          (Finset.mem_univ i))
    exact ⟨(hm i j x' hx' z hz hzr).1.trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hz _)),
      fun l => (hm i j x' hx' z hz hzr).2 l |>.trans
        (mul_le_mul_of_nonneg_right hle (pow_nonneg hz _))⟩
  obtain ⟨CE, hCE_nn, hCE⟩ := hE_bd
  obtain ⟨Cv, Dv, hCv_nn, hCv⟩ := wkbQuasimode_deriv12_bound Ap L x₀ ξ ρ₀ r₀ hr₀ K
  obtain ⟨Cexp, hCexp_nn, hCexp⟩ := exp_poly_bound hρ₀ (Dv + 2 * P)
  set Cpt : ℝ := 18 * CE * Cv * Cexp
  have hCpt_nn : 0 ≤ Cpt := by positivity
  set V : ℝ := (μBox3 L).real Set.univ
  have hV_nn : 0 ≤ V := MeasureTheory.measureReal_nonneg
  refine ⟨2 * CR + 2 * (Cpt ^ 2 * V), by positivity, fun s hs hss => ?_⟩
  have hs1 : s ≤ 1 := hss.trans hs_le1
  set v := wkbQuasimode Ap L x₀ ξ ρ₀ r₀ hr₀ K s
  have hv_sm : ContDiff ℝ 2 v := (contDiff_wkbQuasimode Ap L x₀ ξ ρ₀ r₀ hr₀ K s).of_le (by simp)
  have hpt_E : ∀ x ∈ boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC E) v x‖ ≤ Cpt * s ^ (2 * P - 4) := fun x hx => by
    have hz_nn : 0 ≤ x 2 + L / 2 := by
      have h2 := hx 2; rw [inner_b3_eq] at h2; linarith [h2.1]
    rw [divAnisoOpND_expand_real hE_sm hv_sm x]
    by_cases hsup : r₀ < x 2 + L / 2 ∨ (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖
    · have h0 : ∑ i : Fin 3, ∑ j : Fin 3,
          (((iterDirDerivR i 1 (fun y => E y i j) x : ℝ) : ℂ) * dirDeriv b3 j v x +
            ((E x i j : ℝ) : ℂ) * dirDeriv b3 i (dirDeriv b3 j v) x) = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [((hCv s hs hs1 x hz_nn).1 j).2 hsup, ((hCv s hs hs1 x hz_nn).2 i j).2 hsup,
            mul_zero, mul_zero, add_zero]
      rw [h0, norm_zero]; positivity
    · push Not at hsup
      have hz_ler : x 2 + L / 2 ≤ r₀ := hsup.1
      have hx'_mem : proj2 x ∈ Metric.closedBall x₀ (δ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := hsup.2
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div,
          div_lt_iff₀ hs] at h1
        linarith
      set z := x 2 + L / 2
      set t := (s ^ 2)⁻¹ * z
      have ht_nn : 0 ≤ t := by positivity
      have hz_eq : z = s ^ 2 * t := by
        dsimp only [t]; have h0 : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'; field_simp [h0]
      have hx_pt : pt3 (proj2 x) (-L / 2 + z) = x := by
        have : -L / 2 + z = x 2 := by dsimp [z]; ring
        rw [this, pt3_proj2_eq]
      have hterm : ∀ i j : Fin 3,
          ‖((iterDirDerivR i 1 (fun y => E y i j) x : ℝ) : ℂ) * dirDeriv b3 j v x +
            ((E x i j : ℝ) : ℂ) * dirDeriv b3 i (dirDeriv b3 j v) x‖ ≤
          2 * CE * Cv * Cexp * s ^ (2 * P - 4) := fun i j => by
        obtain ⟨hE0, hE1⟩ := hCE (proj2 x) hx'_mem z hz_nn hz_ler i j
        rw [hx_pt] at hE0 hE1
        have hexp_le : (1 + t) ^ (Dv + 2 * P) * Real.exp (-ρ₀ * t) ≤ Cexp :=
          (hCexp t ht_nn).trans (by
            have : Real.exp (-(ρ₀ / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
            nlinarith)
        have h1t : 1 ≤ 1 + t := by linarith
        have ha : ‖((iterDirDerivR i 1 (fun y => E y i j) x : ℝ) : ℂ) * dirDeriv b3 j v x‖ ≤
            CE * Cv * Cexp * s ^ (2 * P - 4) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have htP : t ^ P * (1 + t) ^ Dv ≤ (1 + t) ^ (Dv + 2 * P) := by
            calc t ^ P * (1 + t) ^ Dv ≤ (1 + t) ^ P * (1 + t) ^ Dv :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht_nn (by linarith) P)
                    (by positivity)
              _ = (1 + t) ^ (Dv + P) := by rw [← pow_add, add_comm P Dv]
              _ ≤ (1 + t) ^ (Dv + 2 * P) := pow_le_pow_right₀ h1t (by omega)
          have hspow : s ^ (2 * P) * (s ^ 2)⁻¹ ≤ s ^ (2 * P - 4) := by
            have h1 : s ^ (2 * P) * (s ^ 2)⁻¹ = s ^ (2 * P - 2) := by
              have h0 : s ≠ 0 := hs.ne'
              have he : 2 * P = (2 * P - 2) + 2 := by omega
              conv_lhs => rw [he, pow_add]
              field_simp [h0]
            rw [h1]; exact pow_le_pow_of_le_one hs.le hs1 (by omega)
          calc |iterDirDerivR i 1 (fun y => E y i j) x| * ‖dirDeriv b3 j v x‖
              ≤ (CE * z ^ P) * (Cv * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dv) :=
                mul_le_mul (hE1 i) ((hCv s hs hs1 x hz_nn).1 j).1 (norm_nonneg _) (by positivity)
            _ = CE * Cv * ((s ^ 2) ^ P * (s ^ 2)⁻¹) *
                  (t ^ P * (1 + t) ^ Dv * Real.exp (-ρ₀ * t)) := by
                rw [hz_eq, mul_pow]; ring
            _ = CE * Cv * (s ^ (2 * P) * (s ^ 2)⁻¹) *
                  (t ^ P * (1 + t) ^ Dv * Real.exp (-ρ₀ * t)) := by rw [← pow_mul]
            _ ≤ CE * Cv * s ^ (2 * P - 4) * Cexp := by
                have h2 : t ^ P * (1 + t) ^ Dv * Real.exp (-ρ₀ * t) ≤ Cexp :=
                  (mul_le_mul_of_nonneg_right htP (Real.exp_pos _).le).trans hexp_le
                exact mul_le_mul (mul_le_mul_of_nonneg_left hspow (by positivity)) h2
                  (by positivity) (by positivity)
            _ = CE * Cv * Cexp * s ^ (2 * P - 4) := by ring
        have hb : ‖((E x i j : ℝ) : ℂ) * dirDeriv b3 i (dirDeriv b3 j v) x‖ ≤
            CE * Cv * Cexp * s ^ (2 * P - 4) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have ht2P : t ^ (2 * P) * (1 + t) ^ Dv ≤ (1 + t) ^ (Dv + 2 * P) := by
            calc t ^ (2 * P) * (1 + t) ^ Dv ≤ (1 + t) ^ (2 * P) * (1 + t) ^ Dv :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht_nn (by linarith) _)
                    (by positivity)
              _ = (1 + t) ^ (Dv + 2 * P) := by rw [← pow_add, add_comm (2 * P) Dv]
          have hspow : s ^ (4 * P) * (s ^ 4)⁻¹ ≤ s ^ (2 * P - 4) := by
            have h1 : s ^ (4 * P) * (s ^ 4)⁻¹ = s ^ (4 * P - 4) := by
              have h0 : s ≠ 0 := hs.ne'
              have he : 4 * P = (4 * P - 4) + 4 := by omega
              conv_lhs => rw [he, pow_add]
              field_simp [h0]
            rw [h1]; exact pow_le_pow_of_le_one hs.le hs1 (by omega)
          calc |E x i j| * ‖dirDeriv b3 i (dirDeriv b3 j v) x‖
              ≤ (CE * z ^ (2 * P)) * (Cv * (s ^ 4)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dv) :=
                mul_le_mul hE0 ((hCv s hs hs1 x hz_nn).2 i j).1 (norm_nonneg _) (by positivity)
            _ = CE * Cv * ((s ^ 2) ^ (2 * P) * (s ^ 4)⁻¹) *
                  (t ^ (2 * P) * (1 + t) ^ Dv * Real.exp (-ρ₀ * t)) := by
                rw [hz_eq, mul_pow]; ring
            _ = CE * Cv * (s ^ (4 * P) * (s ^ 4)⁻¹) *
                  (t ^ (2 * P) * (1 + t) ^ Dv * Real.exp (-ρ₀ * t)) := by
                rw [← pow_mul, show 2 * (2 * P) = 4 * P by omega]
            _ ≤ CE * Cv * s ^ (2 * P - 4) * Cexp := by
                have h2 : t ^ (2 * P) * (1 + t) ^ Dv * Real.exp (-ρ₀ * t) ≤ Cexp :=
                  (mul_le_mul_of_nonneg_right ht2P (Real.exp_pos _).le).trans hexp_le
                exact mul_le_mul (mul_le_mul_of_nonneg_left hspow (by positivity)) h2
                  (by positivity) (by positivity)
            _ = CE * Cv * Cexp * s ^ (2 * P - 4) := by ring
        exact (norm_add_le _ _).trans (by linarith)
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin 3, ‖∑ j : Fin 3, _‖
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, 2 * CE * Cv * Cexp * s ^ (2 * P - 4) :=
            Finset.sum_le_sum fun i _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
        _ = Cpt * s ^ (2 * P - 4) := by simp [Cpt]; ring
  have hcont_div : ∀ {M : AnisoMatR 3}, (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => M x i j)) →
      Continuous (fun x => ‖divAnisoOpND b3 (anisoRealToC M) v x‖ ^ 2) := fun {M} hM => by
    have hdu : ∀ j : Fin 3, ContDiff ℝ 1 (dirDeriv b3 j v) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (b3 j)).contDiff.comp
        (hv_sm.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hc : Continuous (divAnisoOpND b3 (anisoRealToC M) v) := by
      have hfn : divAnisoOpND b3 (anisoRealToC M) v = fun x =>
          ∑ i : Fin 3, ∑ j : Fin 3,
            (((iterDirDerivR i 1 (fun y => M y i j) x : ℝ) : ℂ) * dirDeriv b3 j v x +
              ((M x i j : ℝ) : ℂ) * dirDeriv b3 i (dirDeriv b3 j v) x) :=
        funext (divAnisoOpND_expand_real hM hv_sm)
      rw [hfn]
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((Complex.continuous_ofReal.comp (contDiff_iterDirDerivR i 1 (hM i j)).continuous).mul
          (hdu j).continuous).add
          ((Complex.continuous_ofReal.comp (hM i j).continuous).mul
            ((ContinuousLinearMap.apply ℝ ℂ (b3 i)).continuous.comp
              ((hdu j).continuous_fderiv (by norm_num))))
    exact (hc.norm).pow 2
  have hint_of_cont : ∀ {f : R3 → ℝ}, Continuous f → Integrable f (μBox3 L) := fun hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hA_eq : A = fun y => Ap y + E y := funext fun y => by simp [E]
  have hsplit_pt : ∀ x : R3,
      ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 ≤
        2 * ‖divAnisoOpND b3 (anisoRealToC Ap) v x‖ ^ 2 +
        2 * ‖divAnisoOpND b3 (anisoRealToC E) v x‖ ^ 2 := fun x => by
    conv_lhs => rw [hA_eq]
    rw [divAnisoOpND_add_real hAp_sm hE_sm hv_sm x]
    have htri := norm_add_le (divAnisoOpND b3 (anisoRealToC Ap) v x)
      (divAnisoOpND b3 (anisoRealToC E) v x)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖divAnisoOpND b3 (anisoRealToC Ap) v x‖ -
      ‖divAnisoOpND b3 (anisoRealToC E) v x‖)]
  have hE_int : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC E) v x‖ ^ 2 ≤
      Cpt ^ 2 * V * s ^ (2 * (K - 1)) := by
    have hconst : ∫ _ in boxSetND b3 L, (Cpt * s ^ (2 * P - 4)) ^ 2 =
        (Cpt * s ^ (2 * P - 4)) ^ 2 * V := by
      simp [V]; ring
    have hmono : ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC E) v x‖ ^ 2 ≤
        ∫ _ in boxSetND b3 L, (Cpt * s ^ (2 * P - 4)) ^ 2 :=
      setIntegral_mono_on (hint_of_cont (hcont_div hE_sm)) (integrable_const _)
        (measurableSet_boxSetND b3 L) fun x hx => by
          exact pow_le_pow_left₀ (norm_nonneg _) (hpt_E x hx) 2
    rw [hconst] at hmono
    have hpow : (s ^ (2 * P - 4)) ^ 2 ≤ s ^ (2 * (K - 1)) := by
      rw [← pow_mul, mul_comm (2 * P - 4) 2]
      exact pow_le_pow_of_le_one hs.le hs1 (by omega)
    calc ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC E) v x‖ ^ 2
        ≤ Cpt ^ 2 * V * (s ^ (2 * P - 4)) ^ 2 := by linarith [mul_pow Cpt (s ^ (2 * P - 4)) 2]
      _ ≤ Cpt ^ 2 * V * s ^ (2 * (K - 1)) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have htot := integral_mono (hint_of_cont (hcont_div hA))
    (((hint_of_cont (hcont_div hAp_sm)).const_mul 2).add
      ((hint_of_cont (hcont_div hE_sm)).const_mul 2)) hsplit_pt
  simp only [Pi.add_apply] at htot
  rw [integral_add ((hint_of_cont (hcont_div hAp_sm)).const_mul 2)
    ((hint_of_cont (hcont_div hE_sm)).const_mul 2),
    integral_const_mul, integral_const_mul] at htot
  have h1 := hCR s hs hss
  change ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 ≤ _
  change ∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC A) v x‖ ^ 2 ≤
    2 * (∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC Ap) v x‖ ^ 2) +
    2 * (∫ x in boxSetND b3 L, ‖divAnisoOpND b3 (anisoRealToC E) v x‖ ^ 2) at htot
  linarith

/-- **Order-`N` Boundary-Normal-Gauge `O(s)` Bilinear WKB Asymptotic Expansion:**
upgrades `wkb_bilinear_asymptotic_bound` from exact `IsBdryNormalGauge` to finite-order
`IsOrderNBdryNormalGauge L x₀ δ (2 * P - 1)` (`P ≥ m + 3`), using `wkbQuasimode (bngProj Aᵢ)`. -/
theorem wkb_bilinear_asymptotic_bound_of_orderN_bng {L c C_max δ ρ₀ r₀ s_max : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ) (hρ₀ : 0 < ρ₀) (hr₀ : 0 < r₀)
    (hr₀1 : r₀ ≤ 1) (hr₀δ : r₀ ≤ δ / 4) (hr₀L : r₀ < L)
    {x₀ ξ : R2} {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C_max A₁) (hE₂ : IsAnisoElliptic c C_max A₂)
    {P m K : ℕ} (hPm : m + 3 ≤ P)
    (hBNG₁ : IsOrderNBdryNormalGauge L x₀ δ (2 * P - 1) A₁)
    (hBNG₂ : IsOrderNBdryNormalGauge L x₀ δ (2 * P - 1) A₂)
    (hB_van : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => A₁ x i j - A₂ x i j) (pt3 x' (-L / 2)) = 0)
    (hs_le1 : s_max ≤ 1) (hs_δ : s_max ≤ δ)
    (hs_box0 : s_max / 2 < L / 2 - |x₀ 0|) (hs_box1 : s_max / 2 < L / 2 - |x₀ 1|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ), 0 < s → s ≤ s_max →
      ‖(((s ^ (2 * m) : ℝ) : ℂ))⁻¹ *
          (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC (fun y => A₁ y - A₂ y) x i j *
              dirDeriv b3 i (wkbQuasimode (bngProj A₂) L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
              dirDeriv b3 j (wkbQuasimode (bngProj A₁) L x₀ ξ ρ₀ r₀ hr₀ K s) x) -
        (((chiIntegral2D / (2 * ρ₀) ^ (m + 1) *
          ((∑ α : Fin 2, ∑ β : Fin 2,
              iterDirDerivR 2 m (fun x => A₁ x α.castSucc β.castSucc - A₂ x α.castSucc β.castSucc)
                (pt3 x₀ (-L / 2)) * ξ α * ξ β) +
            iterDirDerivR 2 m (fun x => A₁ x 2 2 - A₂ x 2 2)
              (pt3 x₀ (-L / 2)) * ρ₀ ^ 2) : ℝ) : ℂ))‖ ≤
        C * s := by
  set Ap₁ := bngProj A₁
  set Ap₂ := bngProj A₂
  let Bp : AnisoMatR 3 := fun x => Ap₁ x - Ap₂ x
  let Be : AnisoMatR 3 := fun x => (A₁ x - Ap₁ x) - (A₂ x - Ap₂ x)
  have hAp₁_sm := contDiff_bngProj hc hA₁ hE₁
  have hAp₂_sm := contDiff_bngProj hc hA₂ hE₂
  have hBp_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => Bp x i j) := fun i j =>
    (hAp₁_sm i j).sub (hAp₂_sm i j)
  have hBe_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => Be x i j) := fun i j =>
    ((hA₁ i j).sub (hAp₁_sm i j)).sub ((hA₂ i j).sub (hAp₂_sm i j))
  have hBe_van : ∀ y' ∈ Metric.ball x₀ δ, ∀ k ≤ 2 * P - 1, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => Be x i j) (pt3 y' (-L / 2)) = 0 := by
    intro y' hy' k hk i j
    set p := pt3 y' (-L / 2)
    let φ : ℝ → R3 := fun τ => p + τ • b3 2
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have h1 := iteratedDeriv_comp_line 2 k (hBe_sm i j) p 0
    have h2 := iteratedDeriv_comp_line 2 k ((hA₁ i j).sub (hAp₁_sm i j)) p 0
    have h3 := iteratedDeriv_comp_line 2 k ((hA₂ i j).sub (hAp₂_sm i j)) p 0
    simp only [zero_smul, add_zero] at h1 h2 h3
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (p + τ • b3 2) i j - Ap₁ (p + τ • b3 2) i j) :=
      ((hA₁ i j).sub (hAp₁_sm i j)).comp hφ
    have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (p + τ • b3 2) i j - Ap₂ (p + τ • b3 2) i j) :=
      ((hA₂ i j).sub (hAp₂_sm i j)).comp hφ
    rw [← h1]
    change iteratedDeriv k
      (fun τ => (A₁ (p + τ • b3 2) i j - Ap₁ (p + τ • b3 2) i j) -
        (A₂ (p + τ • b3 2) i j - Ap₂ (p + τ • b3 2) i j)) 0 = 0
    rw [iteratedDeriv_fun_sub (hf1.contDiffAt.of_le (by simp))
      (hf2.contDiffAt.of_le (by simp)), h2, h3,
      iterDirDerivR_sub_bngProj_eq_zero hc hA₁ hE₁ hBNG₁ y' hy' k hk i j,
      iterDirDerivR_sub_bngProj_eq_zero hc hA₂ hE₂ hBNG₂ y' hy' k hk i j, sub_self]
  have hBp_eq : ∀ y' ∈ Metric.ball x₀ δ, ∀ k ≤ 2 * P - 1, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => Bp x i j) (pt3 y' (-L / 2)) =
        iterDirDerivR 2 k (fun x => A₁ x i j - A₂ x i j) (pt3 y' (-L / 2)) := by
    intro y' hy' k hk i j
    set p := pt3 y' (-L / 2)
    let φ : ℝ → R3 := fun τ => p + τ • b3 2
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hsub : (fun x : R3 => (A₁ x i j - A₂ x i j) - Bp x i j) = fun x => Be x i j :=
      funext fun x => by simp [Bp, Be]; ring
    have h1 := iteratedDeriv_comp_line 2 k (((hA₁ i j).sub (hA₂ i j)).sub (hBp_sm i j)) p 0
    have h2 := iteratedDeriv_comp_line 2 k ((hA₁ i j).sub (hA₂ i j)) p 0
    have h3 := iteratedDeriv_comp_line 2 k (hBp_sm i j) p 0
    simp only [zero_smul, add_zero] at h1 h2 h3
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (p + τ • b3 2) i j - A₂ (p + τ • b3 2) i j) :=
      ((hA₁ i j).sub (hA₂ i j)).comp hφ
    have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => Bp (p + τ • b3 2) i j) := (hBp_sm i j).comp hφ
    have hz := hBe_van y' hy' k hk i j
    rw [← hsub, ← h1, iteratedDeriv_fun_sub (hf1.contDiffAt.of_le (by simp))
      (hf2.contDiffAt.of_le (by simp)), h2, h3] at hz
    linarith
  have hBp_van : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => Bp x i j) (pt3 x' (-L / 2)) = 0 := fun x' hx' k hk i j => by
    rw [hBp_eq x' hx' k (by omega) i j]; exact hB_van x' hx' k hk i j
  obtain ⟨Cas, hCas_nn, hCas⟩ := wkb_bilinear_asymptotic_bound (A₁ := Ap₁) (A₂ := Ap₂) (B := Bp)
    (r_g := s_max / 2 + r₀ + 1)
    hBp_sm hL hρ₀ hr₀ hδ hr₀L (fun x _ => by
      obtain ⟨a1, b1, c1, d1, _⟩ := isBdryNormalGauge_bngProj hc hE₁ x trivial
      obtain ⟨a2, b2, c2, d2, _⟩ := isBdryNormalGauge_bngProj hc hE₂ x trivial
      exact ⟨by simp [Bp, Ap₁, Ap₂, Matrix.sub_apply, a1, a2],
        by simp [Bp, Ap₁, Ap₂, Matrix.sub_apply, b1, b2],
        by simp [Bp, Ap₁, Ap₂, Matrix.sub_apply, c1, c2],
        by simp [Bp, Ap₁, Ap₂, Matrix.sub_apply, d1, d2]⟩)
    m K hBp_van hs_le1 (by linarith) (by linarith) hs_box0 hs_box1
  have hBe_bd : ∃ CBe : ℝ, 0 ≤ CBe ∧ ∀ x' ∈ Metric.closedBall x₀ (δ / 2), ∀ z : ℝ, 0 ≤ z → z ≤ r₀ →
      ∀ i j : Fin 3, |Be (pt3 x' (-L / 2 + z)) i j| ≤ CBe * z ^ (2 * P) := by
    have hpt : ∀ i j : Fin 3, ∃ c0 : ℝ, 0 ≤ c0 ∧ ∀ x' ∈ Metric.closedBall x₀ (δ / 2),
        ∀ z : ℝ, 0 ≤ z → z ≤ r₀ → |Be (pt3 x' (-L / 2 + z)) i j| ≤ c0 * z ^ (2 * P) :=
      fun i j => by
        obtain ⟨c0, hc0_nn, hc0⟩ := uniform_taylor_vanish_and_deriv_bound hδ hr₀ hr₀1 hr₀δ
          (by omega) (hBe_sm i j) (fun y' hy' k hk => hBe_van y' hy' k hk i j)
        exact ⟨c0, hc0_nn, fun x' hx' z hz hzr => (hc0 x' hx' z hz hzr).1⟩
    choose c0 hc0_nn hc0 using hpt
    refine ⟨∑ i : Fin 3, ∑ j : Fin 3, c0 i j,
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hc0_nn i j,
      fun x' hx' z hz hzr i j => ?_⟩
    have hle : c0 i j ≤ ∑ i' : Fin 3, ∑ j' : Fin 3, c0 i' j' :=
      (Finset.single_le_sum (fun j' _ => hc0_nn i j') (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => hc0_nn i' j')
          (Finset.mem_univ i))
    exact (hc0 i j x' hx' z hz hzr).trans (mul_le_mul_of_nonneg_right hle (pow_nonneg hz _))
  obtain ⟨CBe, hCBe_nn, hCBe⟩ := hBe_bd
  obtain ⟨Cv1, Dv1, hCv1_nn, hCv1⟩ := wkbQuasimode_deriv12_bound Ap₁ L x₀ ξ ρ₀ r₀ hr₀ K
  obtain ⟨Cv2, Dv2, hCv2_nn, hCv2⟩ := wkbQuasimode_deriv12_bound Ap₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K
  obtain ⟨Cexp, hCexp_nn, hCexp⟩ := exp_poly_bound (by positivity : 0 < 2 * ρ₀) (Dv1 + Dv2 + 2 * P)
  set V : ℝ := (μBox3 L).real Set.univ
  have hV_nn : 0 ≤ V := MeasureTheory.measureReal_nonneg
  set Cerr : ℝ := 9 * CBe * Cv2 * Cv1 * Cexp * V
  refine ⟨Cas + Cerr, by positivity, fun s hs hss => ?_⟩
  have hs1 : s ≤ 1 := hss.trans hs_le1
  set v1 := wkbQuasimode Ap₁ L x₀ ξ ρ₀ r₀ hr₀ K s
  set v2 := wkbQuasimode Ap₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s
  have hv1_sm : ContDiff ℝ 2 v1 := (contDiff_wkbQuasimode Ap₁ L x₀ ξ ρ₀ r₀ hr₀ K s).of_le (by simp)
  have hv2_sm : ContDiff ℝ 2 v2 :=
    (contDiff_wkbQuasimode Ap₂ L x₀ (-ξ) ρ₀ r₀ hr₀ K s).of_le (by simp)
  have hint_mat : ∀ {M : AnisoMatR 3}, (∀ i j : Fin 3, Continuous (fun x => M x i j)) →
      Integrable (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC M x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x) (μBox3 L) := by
    intro M hM
    have hc : Continuous (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC M x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x) :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        ((Complex.continuous_ofReal.comp (hM i j)).mul
          ((ContinuousLinearMap.apply ℝ ℂ (b3 i)).continuous.comp
            (hv2_sm.continuous_fderiv (by norm_num)))).mul
          ((ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
            (hv1_sm.continuous_fderiv (by norm_num)))
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hsplit_int : (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
      anisoRealToC (fun y => A₁ y - A₂ y) x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x) =
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC Bp x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x) +
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC Be x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x) := by
    have hpt : (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC (fun y => A₁ y - A₂ y) x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x) =
        fun x => (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC Bp x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC Be x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x) := funext fun x => by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hAB : A₁ x i j - A₂ x i j = Bp x i j + Be x i j := by
        simp [Bp, Be, Matrix.sub_apply]; ring
      simp only [anisoRealToC, Matrix.sub_apply, hAB, Complex.ofReal_add]; ring
    rw [hpt]
    exact integral_add (hint_mat fun i j => (hBp_sm i j).continuous)
      (hint_mat fun i j => (hBe_sm i j).continuous)
  have hBe_pt : ∀ x ∈ boxSetND b3 L,
      ‖∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC Be x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x‖ ≤
        9 * CBe * Cv2 * Cv1 * Cexp * s ^ (4 * P - 4) := fun x hx => by
    have hz_nn : 0 ≤ x 2 + L / 2 := by
      have h2 := hx 2; rw [inner_b3_eq] at h2; linarith [h2.1]
    by_cases hsup : r₀ < x 2 + L / 2 ∨ (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x₀)‖
    · have h0 : ∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC Be x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x = 0 :=
        Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          rw [((hCv1 s hs hs1 x hz_nn).1 j).2 hsup, mul_zero]
      rw [h0, norm_zero]; positivity
    · push Not at hsup
      have hz_ler : x 2 + L / 2 ≤ r₀ := hsup.1
      have hx'_mem : proj2 x ∈ Metric.closedBall x₀ (δ / 2) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have h1 := hsup.2
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div,
          div_lt_iff₀ hs] at h1
        linarith
      set z := x 2 + L / 2
      set t := (s ^ 2)⁻¹ * z
      have ht_nn : 0 ≤ t := by positivity
      have hz_eq : z = s ^ 2 * t := by
        dsimp only [t]; have h0 : s ^ 2 ≠ 0 := (pow_pos hs 2).ne'; field_simp [h0]
      have hx_pt : pt3 (proj2 x) (-L / 2 + z) = x := by
        have : -L / 2 + z = x 2 := by dsimp [z]; ring
        rw [this, pt3_proj2_eq]
      have hexp_le : (1 + t) ^ (Dv1 + Dv2 + 2 * P) * Real.exp (-(2 * ρ₀) * t) ≤ Cexp :=
        (hCexp t ht_nn).trans (by
          have : Real.exp (-(2 * ρ₀ / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          nlinarith)
      have hterm : ∀ i j : Fin 3,
          ‖anisoRealToC Be x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x‖ ≤
          CBe * Cv2 * Cv1 * Cexp * s ^ (4 * P - 4) := fun i j => by
        have hB0 := hCBe (proj2 x) hx'_mem z hz_nn hz_ler i j
        rw [hx_pt] at hB0
        rw [norm_mul, norm_mul, anisoRealToC, Complex.norm_real, Real.norm_eq_abs]
        have hspow : (s ^ 2) ^ (2 * P) * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹) = s ^ (4 * P - 4) := by
          have h0 : s ≠ 0 := hs.ne'
          rw [← pow_mul, show 2 * (2 * P) = (4 * P - 4) + 4 by omega, pow_add]
          field_simp [h0]
        have ht_bd : t ^ (2 * P) * (1 + t) ^ Dv2 * (1 + t) ^ Dv1 ≤
            (1 + t) ^ (Dv1 + Dv2 + 2 * P) := by
          have h1 : t ^ (2 * P) ≤ (1 + t) ^ (2 * P) :=
            pow_le_pow_left₀ ht_nn (by linarith) _
          calc t ^ (2 * P) * (1 + t) ^ Dv2 * (1 + t) ^ Dv1
              ≤ (1 + t) ^ (2 * P) * (1 + t) ^ Dv2 * (1 + t) ^ Dv1 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
            _ = (1 + t) ^ (Dv1 + Dv2 + 2 * P) := by rw [← pow_add, ← pow_add]; congr 1; omega
        have hexp_mul : Real.exp (-ρ₀ * t) * Real.exp (-ρ₀ * t) = Real.exp (-(2 * ρ₀) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc |Be x i j| * ‖dirDeriv b3 i v2 x‖ * ‖dirDeriv b3 j v1 x‖
            ≤ (CBe * z ^ (2 * P)) *
                (Cv2 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dv2) *
                (Cv1 * (s ^ 2)⁻¹ * Real.exp (-ρ₀ * t) * (1 + t) ^ Dv1) :=
              mul_le_mul (mul_le_mul hB0 ((hCv2 s hs hs1 x hz_nn).1 i).1 (norm_nonneg _)
                (by positivity)) ((hCv1 s hs hs1 x hz_nn).1 j).1 (norm_nonneg _) (by positivity)
          _ = CBe * Cv2 * Cv1 * ((s ^ 2) ^ (2 * P) * ((s ^ 2)⁻¹ * (s ^ 2)⁻¹)) *
                ((t ^ (2 * P) * (1 + t) ^ Dv2 * (1 + t) ^ Dv1) *
                  (Real.exp (-ρ₀ * t) * Real.exp (-ρ₀ * t))) := by rw [hz_eq, mul_pow]; ring
          _ = CBe * Cv2 * Cv1 * s ^ (4 * P - 4) *
                ((t ^ (2 * P) * (1 + t) ^ Dv2 * (1 + t) ^ Dv1) * Real.exp (-(2 * ρ₀) * t)) := by
              rw [hspow, hexp_mul]
          _ ≤ CBe * Cv2 * Cv1 * s ^ (4 * P - 4) * Cexp :=
              mul_le_mul_of_nonneg_left
                ((mul_le_mul_of_nonneg_right ht_bd (Real.exp_pos _).le).trans hexp_le)
                (by positivity)
          _ = CBe * Cv2 * Cv1 * Cexp * s ^ (4 * P - 4) := by ring
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin 3, ‖∑ j : Fin 3, _‖
          ≤ ∑ i : Fin 3, ∑ j : Fin 3, CBe * Cv2 * Cv1 * Cexp * s ^ (4 * P - 4) :=
            Finset.sum_le_sum fun i _ =>
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
        _ = 9 * CBe * Cv2 * Cv1 * Cexp * s ^ (4 * P - 4) := by simp; ring
  have hBe_int : ‖(((s ^ (2 * m) : ℝ) : ℂ))⁻¹ *
      (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC Be x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x)‖ ≤ Cerr * s := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs _)]
    have hint_le : ‖∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC Be x i j * dirDeriv b3 i v2 x * dirDeriv b3 j v1 x‖ ≤
        (9 * CBe * Cv2 * Cv1 * Cexp * s ^ (4 * P - 4)) * V := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have h1 := setIntegral_mono_on (hint_mat fun i j => (hBe_sm i j).continuous).norm
        (integrable_const (9 * CBe * Cv2 * Cv1 * Cexp * s ^ (4 * P - 4)))
        (measurableSet_boxSetND b3 L) hBe_pt
      simpa [V, μBox3, mul_comm] using h1
    have hspow : (s ^ (2 * m))⁻¹ * s ^ (4 * P - 4) ≤ s := by
      have h0 : s ≠ 0 := hs.ne'
      have he : 4 * P - 4 = 2 * m + (4 * P - 4 - 2 * m) := by omega
      rw [he, pow_add, show (s ^ (2 * m))⁻¹ * (s ^ (2 * m) * s ^ (4 * P - 4 - 2 * m)) =
        s ^ (4 * P - 4 - 2 * m) by field_simp [h0]]
      exact (pow_le_pow_of_le_one hs.le hs1 (by omega)).trans_eq (pow_one s)
    calc (s ^ (2 * m))⁻¹ * ‖∫ x in boxSetND b3 L, _‖
        ≤ (s ^ (2 * m))⁻¹ * ((9 * CBe * Cv2 * Cv1 * Cexp * s ^ (4 * P - 4)) * V) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = Cerr * ((s ^ (2 * m))⁻¹ * s ^ (4 * P - 4)) := by dsimp [Cerr]; ring
      _ ≤ Cerr * s := mul_le_mul_of_nonneg_left hspow (by positivity)
  have hCas_s := hCas s hs hss
  have hL_eq : ((∑ α : Fin 2, ∑ β : Fin 2,
        iterDirDerivR 2 m (fun x => Bp x α.castSucc β.castSucc) (pt3 x₀ (-L / 2)) * ξ α * ξ β) +
      iterDirDerivR 2 m (fun x => Bp x 2 2) (pt3 x₀ (-L / 2)) * ρ₀ ^ 2) =
      ((∑ α : Fin 2, ∑ β : Fin 2,
        iterDirDerivR 2 m (fun x => A₁ x α.castSucc β.castSucc - A₂ x α.castSucc β.castSucc)
          (pt3 x₀ (-L / 2)) * ξ α * ξ β) +
      iterDirDerivR 2 m (fun x => A₁ x 2 2 - A₂ x 2 2) (pt3 x₀ (-L / 2)) * ρ₀ ^ 2) := by
    congr 1
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
      rw [hBp_eq x₀ (Metric.mem_ball_self hδ) m (by omega) α.castSucc β.castSucc]
  rw [hL_eq] at hCas_s
  rw [hsplit_int, mul_add]
  have hrearr : ∀ (a b c : ℂ), a + b - c = (a - c) + b := fun a b c => by ring
  rw [hrearr]
  exact (norm_add_le _ _).trans (by linarith)

theorem isHolderAtOnBox_one_of_contDiff {L : ℝ} {p : R3} {f : R3 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : IsHolderAtOnBox L p 1 f := by
  set R : ℝ := max (‖p‖ + 1) (2 * |L| + 1)
  have hR_p : p ∈ Metric.closedBall (0 : R3) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (by linarith : ‖p‖ ≤ ‖p‖ + 1).trans (le_max_left _ _)
  have hR_box : ∀ x ∈ boxSetND b3 L, x ∈ Metric.closedBall (0 : R3) R := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (2 * |L| + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ i : Fin 3, ‖x i‖ ^ 2 ≤ (|L| / 2) ^ 2 := fun i => by
        have hi := hx i
        rw [inner_b3_eq] at hi
        rw [Real.norm_eq_abs]
        have habs : |x i| ≤ |L| / 2 := by
          have hL_nn : 0 ≤ L := by linarith [hi.1, hi.2]
          rw [abs_of_nonneg hL_nn, abs_le]; constructor <;> linarith [hi.1, hi.2]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsum : ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ 3 * (|L| / 2) ^ 2 := by
        calc ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, (|L| / 2) ^ 2 :=
              Finset.sum_le_sum fun i _ => hcoord i
          _ = 3 * (|L| / 2) ^ 2 := by simp
      nlinarith [abs_nonneg L]
    have hnorm : ‖x‖ ≤ 2 * |L| + 1 := by
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
    exact hnorm.trans (le_max_right _ _)
  obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  set M : ℝ := max M0 0
  refine ⟨M, le_max_right _ _, fun x hx => ?_⟩
  rw [Real.rpow_one]
  have hlip := (convex_closedBall (0 : R3) R).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf.differentiable (by simp) z)
    (fun z hz => (hM0 z hz).trans (le_max_left M0 (0 : ℝ))) hR_p (hR_box x hx)
  simpa [Real.norm_eq_abs] using hlip

private lemma aniso_bdry_value_determination_of_order0_bng_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : IsOrderNBdryNormalGauge L x₀ δ 0 A₁)
    (hBNG₂ : IsOrderNBdryNormalGauge L x₀ δ 0 A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  set p₀ := pt3 x₀ (-L / 2)
  have hcof := gauge_free_aniso_bdry_cofactor_determination_3D_H1 hL hc zero_lt_one le_rfl
    (fun i j => (hA₁ i j).continuous) (fun i j => (hA₂ i j).continuous) hE₁ hE₂ hx0 hx1
    (fun i j => isHolderAtOnBox_one_of_contDiff (hA₁ i j))
    (fun i j => isHolderAtOnBox_one_of_contDiff (hA₂ i j)) hdtn
  obtain ⟨h1_02, h1_12, h1_20, h1_21, h1_det⟩ :=
    isOrderNBdryNormalGauge_entries hA₁ hE₁ hBNG₁ x₀ (Metric.mem_ball_self hδ) 0 le_rfl
  obtain ⟨h2_02, h2_12, h2_20, h2_21, h2_det⟩ :=
    isOrderNBdryNormalGauge_entries hA₂ hE₂ hBNG₂ x₀ (Metric.mem_ball_self hδ) 0 le_rfl
  simp only [iterDirDerivR] at h1_02 h1_12 h1_20 h1_21 h1_det h2_02 h2_12 h2_20 h2_21 h2_det
  have hq00 : A₁ p₀ 2 2 * A₁ p₀ 0 0 = A₂ p₀ 2 2 * A₂ p₀ 0 0 := by
    have h := congrFun (congrFun hcof 0) 0
    simp only [bdryCofactor2, bdryCofactorMat, Matrix.of_apply, Matrix.cons_val_zero,
      h1_02, h2_02, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h
    exact h
  have hq11 : A₁ p₀ 2 2 * A₁ p₀ 1 1 = A₂ p₀ 2 2 * A₂ p₀ 1 1 := by
    have h := congrFun (congrFun hcof 1) 1
    simp only [bdryCofactor2, bdryCofactorMat, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, h1_12, h2_12, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at h
    exact h
  have hq01 : A₁ p₀ 2 2 * A₁ p₀ 0 1 = A₂ p₀ 2 2 * A₂ p₀ 0 1 := by
    have h := congrFun (congrFun hcof 0) 1
    simp only [bdryCofactor2, bdryCofactorMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, h1_02, h1_12, h2_02, h2_12, mul_zero, sub_zero] at h
    exact h
  have hA1_22 : 0 < A₁ p₀ 2 2 := hc.trans_le (elliptic_diag_ge hE₁ p₀ 2)
  have hA2_22 : 0 < A₂ p₀ 2 2 := hc.trans_le (elliptic_diag_ge hE₂ p₀ 2)
  have h22_sq : (A₁ p₀ 2 2) ^ 2 = (A₂ p₀ 2 2) ^ 2 := by
    calc (A₁ p₀ 2 2) ^ 2 = (A₁ p₀ 2 2 * A₁ p₀ 0 0) * (A₁ p₀ 2 2 * A₁ p₀ 1 1) -
            (A₁ p₀ 2 2 * A₁ p₀ 0 1) ^ 2 := by linear_combination -(A₁ p₀ 2 2) ^ 2 * h1_det
      _ = (A₂ p₀ 2 2 * A₂ p₀ 0 0) * (A₂ p₀ 2 2 * A₂ p₀ 1 1) -
            (A₂ p₀ 2 2 * A₂ p₀ 0 1) ^ 2 := by rw [hq00, hq11, hq01]
      _ = (A₂ p₀ 2 2) ^ 2 := by linear_combination (A₂ p₀ 2 2) ^ 2 * h2_det
  have h22_eq : A₁ p₀ 2 2 = A₂ p₀ 2 2 := by nlinarith only [h22_sq, hA1_22, hA2_22]
  have h00_eq : A₁ p₀ 0 0 = A₂ p₀ 0 0 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at hq00)
  have h11_eq : A₁ p₀ 1 1 = A₂ p₀ 1 1 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at hq11)
  have h01_eq : A₁ p₀ 0 1 = A₂ p₀ 0 1 := mul_left_cancel₀ hA1_22.ne' (by rwa [← h22_eq] at hq01)
  have hs1 : A₁ p₀ 1 0 = A₁ p₀ 0 1 := elliptic_symm3 hE₁ p₀ 0 1
  have hs2 : A₂ p₀ 1 0 = A₂ p₀ 0 1 := elliptic_symm3 hE₂ p₀ 0 1
  dsimp only [p₀] at *
  ext i j; fin_cases i <;> fin_cases j <;> simp_all

theorem eq_of_norm_sub_le_mul_s_bng {s_max C : ℝ} {z w : ℂ}
    (hs : 0 < s_max) (hC : 0 ≤ C) (h : ∀ s : ℝ, 0 < s → s ≤ s_max → ‖z - w‖ ≤ C * s) :
    z = w := by
  by_contra hne
  have hp : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set s := min s_max (‖z - w‖ / (2 * (C + 1)))
  have hs_pos : 0 < s := lt_min hs (by positivity)
  have h1 := h s hs_pos (min_le_left _ _)
  have h2 : C * s ≤ (C + 1) * (‖z - w‖ / (2 * (C + 1))) :=
    mul_le_mul (by linarith) (min_le_right _ _) hs_pos.le (by positivity)
  have h3 : (C + 1) * (‖z - w‖ / (2 * (C + 1))) = ‖z - w‖ / 2 := by
    have hne' : (C + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hne']
  linarith

theorem iteratedDeriv_mul_sub_of_lt_eq_bng {f₁ f₂ g₁ g₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) f₁) (hf₂ : ContDiff ℝ (⊤ : ℕ∞) f₂)
    (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁) (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    {m : ℕ} (hm : 1 ≤ m)
    (hflt : ∀ k < m, iteratedDeriv k f₁ 0 = iteratedDeriv k f₂ 0)
    (hglt : ∀ k < m, iteratedDeriv k g₁ 0 = iteratedDeriv k g₂ 0) :
    iteratedDeriv m (fun τ => f₁ τ * g₁ τ) 0 - iteratedDeriv m (fun τ => f₂ τ * g₂ τ) 0 =
      f₁ 0 * (iteratedDeriv m g₁ 0 - iteratedDeriv m g₂ 0) +
      (iteratedDeriv m f₁ 0 - iteratedDeriv m f₂ 0) * g₁ 0 := by
  rw [iteratedDeriv_fun_mul (hf₁.contDiffAt.of_le (by simp)) (hg₁.contDiffAt.of_le (by simp)),
    iteratedDeriv_fun_mul (hf₂.contDiffAt.of_le (by simp)) (hg₂.contDiffAt.of_le (by simp)),
    ← Finset.sum_sub_distrib, Finset.sum_range_succ]
  have hmid : ∑ k ∈ Finset.range (m - 1),
      ((m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f₁ 0 * iteratedDeriv (m - (k + 1)) g₁ 0 -
       (m.choose (k + 1) : ℝ) * iteratedDeriv (k + 1) f₂ 0 *
         iteratedDeriv (m - (k + 1)) g₂ 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hkm : k + 1 < m := by have := Finset.mem_range.mp hk; omega
      have hmk : m - (k + 1) < m := by omega
      rw [hflt (k + 1) hkm, hglt (m - (k + 1)) hmk, sub_self]
  have hm_eq : m - 1 + 1 = m := by omega
  have hsum_split : ∑ i ∈ Finset.range m,
      ((m.choose i : ℝ) * iteratedDeriv i f₁ 0 * iteratedDeriv (m - i) g₁ 0 -
       (m.choose i : ℝ) * iteratedDeriv i f₂ 0 * iteratedDeriv (m - i) g₂ 0) =
      ((m.choose 0 : ℝ) * iteratedDeriv 0 f₁ 0 * iteratedDeriv m g₁ 0 -
       (m.choose 0 : ℝ) * iteratedDeriv 0 f₂ 0 * iteratedDeriv m g₂ 0) := by
    have hrange : Finset.range m = Finset.range (m - 1 + 1) := by rw [hm_eq]
    rw [hrange, Finset.sum_range_succ', hmid, zero_add, Nat.sub_zero]
  rw [hsum_split]
  have hf0 : f₁ 0 = f₂ 0 := by simpa [iteratedDeriv_zero] using hflt 0 (by omega)
  have hg0 : g₁ 0 = g₂ 0 := by simpa [iteratedDeriv_zero] using hglt 0 (by omega)
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
    iteratedDeriv_zero, hf0, hg0]
  ring

theorem abs_entry_le_of_isAnisoElliptic_bng {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hE : IsAnisoElliptic c_min C_max A) (x : R3) (i j : Fin 3) :
    |A x i j| ≤ C_max := by
  have hdiag : ∀ k : Fin 3, c_min ≤ A x k k ∧ A x k k ≤ C_max := fun k => by
    let e : Fin 3 → ℝ := Pi.single k 1
    have h := (hE x).2 e
    have hdot : dotProduct e ((A x).mulVec e) = A x k k := by
      fin_cases k <;> simp [e, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    have hsq : ∑ m : Fin 3, e m ^ 2 = 1 := by
      fin_cases k <;> simp [e, Fin.sum_univ_three]
    rw [hdot, hsq, mul_one, mul_one] at h; exact h
  by_cases hij : i = j
  · subst hij; rw [abs_of_pos (hc_min.trans_le (hdiag i).1)]; exact (hdiag i).2
  · have hsym : A x j i = A x i j := elliptic_symm3 hE x i j
    let vp : Fin 3 → ℝ := Pi.single i 1 + Pi.single j 1
    let vm : Fin 3 → ℝ := Pi.single i 1 - Pi.single j 1
    have hp := (hE x).2 vp
    have hm := (hE x).2 vm
    have hdotp : dotProduct vp ((A x).mulVec vp) = A x i i + A x j j + 2 * A x i j := by
      fin_cases i <;> fin_cases j <;> dsimp only at hij hsym ⊢ <;> try exact absurd rfl hij
      all_goals
        simp [vp, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hsym ⊢
        linarith
    have hdotm : dotProduct vm ((A x).mulVec vm) = A x i i + A x j j - 2 * A x i j := by
      fin_cases i <;> fin_cases j <;> dsimp only at hij hsym ⊢ <;> try exact absurd rfl hij
      all_goals
        simp [vm, dotProduct, Matrix.mulVec, Fin.sum_univ_three] at hsym ⊢
        linarith
    have hsqp : ∑ m : Fin 3, vp m ^ 2 = 2 := by
      fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;> try exact absurd rfl hij
      all_goals simp [vp, Fin.sum_univ_three]; norm_num
    have hsqm : ∑ m : Fin 3, vm m ^ 2 = 2 := by
      fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢ <;> try exact absurd rfl hij
      all_goals simp [vm, Fin.sum_univ_three]; norm_num
    rw [hdotp, hsqp] at hp; rw [hdotm, hsqm] at hm
    rw [abs_le]; constructor <;> linarith [hp.1, hm.1, (hdiag i).2, (hdiag j).2, hc_min]

private lemma aniso_bdry_normal_deriv_step_of_orderN_bng_3D_H1 {L c_min C_max δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hδ : 0 < δ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    {P m : ℕ} (hm : 1 ≤ m) (hPm : m + 3 ≤ P)
    (hBNG₁ : IsOrderNBdryNormalGauge L x₀ δ (2 * P - 1) A₁)
    (hBNG₂ : IsOrderNBdryNormalGauge L x₀ δ (2 * P - 1) A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂)
    (hprev : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => A₁ x i j) (pt3 x' (-L / 2)) =
        iterDirDerivR 2 k (fun x => A₂ x i j) (pt3 x' (-L / 2))) :
    ∀ i j : Fin 3,
      iterDirDerivR 2 m (fun x => A₁ x i j) (pt3 x₀ (-L / 2)) =
        iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x₀ (-L / 2)) := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  have hA₁_c : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j) := fun i j => (hA₁ i j).continuous
  have hA₂_c : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j) := fun i j => (hA₂ i j).continuous
  let B : AnisoMatR 3 := fun x => A₁ x - A₂ x
  have hB : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => B x i j) := fun i j =>
    (hA₁ i j).sub (hA₂ i j)
  have hB_iter : ∀ (k : ℕ) (i j : Fin 3) (q : R3),
      iterDirDerivR 2 k (fun x => B x i j) q =
        iterDirDerivR 2 k (fun x => A₁ x i j) q - iterDirDerivR 2 k (fun x => A₂ x i j) q := by
    intro k i j q
    have hline : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => q + τ • b3 2) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have h1 := iteratedDeriv_comp_line 2 k (hB i j) q 0
    have h2 := iteratedDeriv_comp_line 2 k (hA₁ i j) q 0
    have h3 := iteratedDeriv_comp_line 2 k (hA₂ i j) q 0
    simp only [zero_smul, add_zero] at h1 h2 h3
    rw [← h1, ← h2, ← h3]
    exact iteratedDeriv_fun_sub (((hA₁ i j).comp hline).contDiffAt.of_le (by simp))
      (((hA₂ i j).comp hline).contDiffAt.of_le (by simp))
  have hB_van : ∀ x' ∈ Metric.ball x₀ δ, ∀ k < m, ∀ i j : Fin 3,
      iterDirDerivR 2 k (fun x => A₁ x i j - A₂ x i j) (pt3 x' (-L / 2)) = 0 :=
    fun x' hx' k hk i j => by
      change iterDirDerivR 2 k (fun x => B x i j) (pt3 x' (-L / 2)) = 0
      rw [hB_iter, hprev x' hx' k hk i j, sub_self]
  have hA12_eq : A₁ p₀ = A₂ p₀ := by
    ext i j; exact hprev x₀ (Metric.mem_ball_self hδ) 0 (by omega) i j
  have hA22_pos : 0 < A₁ p₀ 2 2 := hc_min.trans_le (elliptic_diag_ge hE₁ p₀ 2)
  have hQB_zero : ∀ ξ : R2, ξ ≠ 0 →
      (∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        (iterDirDerivR 2 m (fun x => B x 2 2) p₀ / A₁ p₀ 2 2) *
          (∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β) = 0 := by
    intro ξ hξ
    set Q1 : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, A₁ p₀ α.castSucc β.castSucc * ξ α * ξ β
    have hQ1 : 0 < Q1 := by
      let v : Fin 3 → ℝ := ![ξ 0, ξ 1, 0]
      have h := (hE₁ p₀).2 v
      have hv_pos : 0 < ∑ i : Fin 3, v i ^ 2 := by
        simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two]
        by_contra hle; push Not at hle
        have h0 : ξ 0 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        have h1 : ξ 1 = 0 := by nlinarith only [hle, sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
        exact hξ (by ext j; fin_cases j <;> simp [h0, h1])
      have hdot : dotProduct v ((A₁ p₀).mulVec v) = Q1 := by
        simp [Q1, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.sum_univ_two, v]; ring
      rw [hdot] at h; nlinarith only [h.1, hv_pos, hc_min]
    set ρ₀ : ℝ := Real.sqrt (Q1 / A₁ p₀ 2 2)
    have hρ₀ : 0 < ρ₀ := Real.sqrt_pos.mpr (div_pos hQ1 hA22_pos)
    have heik1 : A₁ p₀ 2 2 * ρ₀ ^ 2 = Q1 := by
      dsimp only [ρ₀]; rw [Real.sq_sqrt (div_nonneg hQ1.le hA22_pos.le)]; field_simp [hA22_pos.ne']
    have heik2_neg : A₂ p₀ 2 2 * ρ₀ ^ 2 =
        ∑ α : Fin 2, ∑ β : Fin 2, A₂ p₀ α.castSucc β.castSucc * (-ξ) α * (-ξ) β := by
      rw [← hA12_eq, heik1]; dsimp only [Q1]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        simp only [PiLp.neg_apply]; ring
    set K : ℕ := 2 * m + 2
    set r₀ : ℝ := min (min 1 (δ / 4)) (L / 2)
    have hr₀ : 0 < r₀ := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
    have hr₀1 : r₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hr₀δ : r₀ ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
    have hr₀L : r₀ < L := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    set s_max : ℝ := min 1 (min δ (min (L / 2 - |x₀ 0|) (L / 2 - |x₀ 1|)))
    have hs_max : 0 < s_max :=
      lt_min zero_lt_one (lt_min hδ (lt_min (by linarith) (by linarith)))
    have hs_le1 : s_max ≤ 1 := min_le_left _ _
    have hs_δ : s_max ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have hs_box0 : s_max / 2 < L / 2 - |x₀ 0| := by
      have : s_max ≤ L / 2 - |x₀ 0| :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith
    have hs_box1 : s_max / 2 < L / 2 - |x₀ 1| := by
      have : s_max ≤ L / 2 - |x₀ 1| :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith
    obtain ⟨C_as, hCas_nn, hCas⟩ := wkb_bilinear_asymptotic_bound_of_orderN_bng
      hL hc_min hδ hρ₀ hr₀ hr₀1 hr₀δ hr₀L hA₁ hA₂ hE₁ hE₂ hPm hBNG₁ hBNG₂ hB_van
      hs_le1 hs_δ hs_box0 hs_box1
    obtain ⟨G1, hG1_nn, hG1⟩ :=
      wkbQuasimode_H1_uniform_bound (bngProj A₁) hL hρ₀ hr₀ K hs_le1 hs_box0 hs_box1
    obtain ⟨G2, hG2_nn, hG2⟩ :=
      wkbQuasimode_H1_uniform_bound (bngProj A₂) hL hρ₀ hr₀ K hs_le1 hs_box0 hs_box1 (ξ := -ξ)
    obtain ⟨R1, hR1_nn, hR1⟩ := wkbQuasimode_L2_residual_of_orderN_bng
      hL hc_min hδ hρ₀ hr₀ hr₀1 hr₀δ hA₁ hE₁ (by omega : 2 ≤ P) (by omega : 1 ≤ K)
      (by dsimp [K]; omega) hBNG₁ heik1 hs_le1 hs_δ hs_box0 hs_box1
    obtain ⟨R2, hR2_nn, hR2⟩ := wkbQuasimode_L2_residual_of_orderN_bng
      hL hc_min hδ hρ₀ hr₀ hr₀1 hr₀δ hA₂ hE₂ (by omega : 2 ≤ P) (by omega : 1 ≤ K)
      (by dsimp [K]; omega) hBNG₂ heik2_neg hs_le1 hs_δ hs_box0 hs_box1
    set M_B : ℝ := 2 * max C_max 0
    have hMB_nn : 0 ≤ M_B := by positivity
    have hMB : ∀ x ∈ boxSetND b3 L, ∀ i j : Fin 3, |B x i j| ≤ M_B := fun x _ i j => by
      have h1 := (abs_entry_le_of_isAnisoElliptic_bng hc_min hE₁ x i j).trans (le_max_left C_max 0)
      have h2 := (abs_entry_le_of_isAnisoElliptic_bng hc_min hE₂ x i j).trans (le_max_left C_max 0)
      have hsub : |A₁ x i j - A₂ x i j| ≤ |A₁ x i j| + |A₂ x i j| := abs_sub _ _
      change |A₁ x i j - A₂ x i j| ≤ 2 * max C_max 0
      linarith
    set κ : ℝ := L ^ 2 / (12 * c_min ^ 2)
    set CP : ℝ := 3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt G1 +
      Real.sqrt G2 * Real.sqrt (κ * R1) + Real.sqrt (κ * R2) * Real.sqrt (κ * R1))
    set L_val : ℂ := (((chiIntegral2D / (2 * ρ₀) ^ (m + 1) *
      ((∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        iterDirDerivR 2 m (fun x => B x 2 2) p₀ * ρ₀ ^ 2) : ℝ)) : ℂ)
    have hL0 : L_val = 0 := eq_of_norm_sub_le_mul_s_bng hs_max (by positivity : 0 ≤ C_as + CP)
      fun s hs hss => by
        have hs1 : s ≤ 1 := hss.trans hs_le1
        have hgp_sm : ContDiff ℝ 2 (wkbBdryTrace L x₀ ξ r₀ hr₀ s) :=
          (contDiff_wkbBdryTrace L x₀ ξ r₀ hr₀ s).of_le (by simp)
        have hgm_sm : ContDiff ℝ 2 (wkbBdryTrace L x₀ (-ξ) r₀ hr₀ s) :=
          (contDiff_wkbBdryTrace L x₀ (-ξ) r₀ hr₀ s).of_le (by simp)
        have hv1_sm : ContDiff ℝ 2 (wkbQuasimode (bngProj A₁) L x₀ ξ ρ₀ r₀ hr₀ K s) :=
          (contDiff_wkbQuasimode (bngProj A₁) L x₀ ξ ρ₀ r₀ hr₀ K s).of_le (by simp)
        have hv2_sm : ContDiff ℝ 2 (wkbQuasimode (bngProj A₂) L x₀ (-ξ) ρ₀ r₀ hr₀ K s) :=
          (contDiff_wkbQuasimode (bngProj A₂) L x₀ (-ξ) ρ₀ r₀ hr₀ K s).of_le (by simp)
        have hs0' : s / 2 < L / 2 - |x₀ 0| := by linarith
        have hs1' : s / 2 < L / 2 - |x₀ 1| := by linarith
        have hu1_eq := weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₁_c hE₁ hv1_sm
          hgp_sm (wkbQuasimode_eq_bdryTrace_on_bdry (bngProj A₁) hL (x₀ := x₀) (ξ := ξ)
            ρ₀ hr₀ hr₀L K hs hs0' hs1')
        have hu2_eq := weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₂_c hE₂ hv2_sm
          hgm_sm (wkbQuasimode_eq_bdryTrace_on_bdry (bngProj A₂) hL (x₀ := x₀) (ξ := -ξ)
            ρ₀ hr₀ hr₀L K hs hs0' hs1')
        have hal0 := hasEqualWeakH1AnisoDtN_alessandrini_zero_C hL hc_min hA₁_c hA₂_c hE₁ hE₂ hdtn
          hgp_sm hgm_sm
        rw [← hu1_eq, ← hu2_eq] at hal0
        have hpert := aniso_bilinear_perturbation_bound_H1 hL hc_min hMB_nn
          (fun i j => (hA₁ i j).of_le (by simp)) (fun i j => (hA₂ i j).of_le (by simp))
          (fun i j => (hB i j).continuous) hE₁ hE₂ hMB
          hv1_sm hv2_sm hG1_nn hG2_nn (by positivity) (by positivity)
          (hG1 s hs hss) (hG2 s hs hss) (hR1 s hs hss) (hR2 s hs hss)
        change ‖h1AnisoBilinC L (fun x => A₁ x - A₂ x) _ _ - _‖ ≤ _ at hpert
        rw [hal0, zero_sub, norm_neg] at hpert
        have hsq_pull : ∀ R : ℝ, 0 ≤ R →
            Real.sqrt (κ * (R * s ^ (2 * (K - 1)))) = Real.sqrt (κ * R) * s ^ (2 * m + 1) :=
          fun R hR => by
            have hexp : 2 * (K - 1) = (2 * m + 1) * 2 := by dsimp [K]; omega
            rw [hexp, pow_mul, show κ * (R * (s ^ (2 * m + 1)) ^ 2) =
              (κ * R) * (s ^ (2 * m + 1)) ^ 2 by ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (pow_nonneg hs.le _)]
        set X : ℂ := (((s ^ (2 * m) : ℝ) : ℂ))⁻¹ *
          (∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC B x i j *
              dirDeriv b3 i (wkbQuasimode (bngProj A₂) L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
              dirDeriv b3 j (wkbQuasimode (bngProj A₁) L x₀ ξ ρ₀ r₀ hr₀ K s) x)
        have hp_bd : ‖X‖ ≤ CP * s := by
          dsimp only [X]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hs _)]
          rw [hsq_pull R1 hR1_nn, hsq_pull R2 hR2_nn] at hpert
          have hs_sq : s ^ (2 * m + 1) * s ^ (2 * m + 1) ≤ s ^ (2 * m + 1) := by
            rw [← pow_add]; exact pow_le_pow_of_le_one hs.le hs1 (by omega)
          have hpert2 : ‖∫ x in boxSetND b3 L, ∑ i : Fin 3, ∑ j : Fin 3,
              anisoRealToC B x i j *
                dirDeriv b3 i (wkbQuasimode (bngProj A₂) L x₀ (-ξ) ρ₀ r₀ hr₀ K s) x *
                dirDeriv b3 j (wkbQuasimode (bngProj A₁) L x₀ ξ ρ₀ r₀ hr₀ K s) x‖ ≤
              CP * s ^ (2 * m + 1) := by
            refine hpert.trans ?_
            have hcoef_nn : 0 ≤ 3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1)) := by positivity
            have hle_last : 3 * M_B * (Real.sqrt (κ * R2) * s ^ (2 * m + 1) *
                (Real.sqrt (κ * R1) * s ^ (2 * m + 1))) ≤
                3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1)) * s ^ (2 * m + 1) := by
              have hrew : 3 * M_B * (Real.sqrt (κ * R2) * s ^ (2 * m + 1) *
                  (Real.sqrt (κ * R1) * s ^ (2 * m + 1))) =
                  (3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1))) *
                    (s ^ (2 * m + 1) * s ^ (2 * m + 1)) := by ring
              rw [hrew]; exact mul_le_mul_of_nonneg_left hs_sq hcoef_nn
            dsimp only [CP]; linarith
          calc _ ≤ (s ^ (2 * m))⁻¹ * (CP * s ^ (2 * m + 1)) :=
                mul_le_mul_of_nonneg_left hpert2 (by positivity)
            _ = CP * s := by
                have hs0 : s ≠ 0 := hs.ne'; rw [pow_succ]; field_simp [hs0]
        have has : ‖X - L_val‖ ≤ C_as * s := hCas s hs hss
        rw [sub_zero]
        have htri : ‖L_val‖ ≤ ‖X‖ + ‖X - L_val‖ := by
          simpa [sub_sub_cancel] using norm_sub_le X (X - L_val)
        linarith
    have hL_re := congrArg Complex.re hL0
    simp only [L_val, Complex.ofReal_re, Complex.zero_re] at hL_re
    have hfac_pos : 0 < chiIntegral2D / (2 * ρ₀) ^ (m + 1) :=
      div_pos chiIntegral2D_pos (pow_pos (by positivity) _)
    have hq0 : (∑ α : Fin 2, ∑ β : Fin 2,
          iterDirDerivR 2 m (fun x => B x α.castSucc β.castSucc) p₀ * ξ α * ξ β) +
        iterDirDerivR 2 m (fun x => B x 2 2) p₀ * ρ₀ ^ 2 = 0 :=
      (mul_eq_zero.mp hL_re).resolve_left hfac_pos.ne'
    have hρ2 : ρ₀ ^ 2 = Q1 / A₁ p₀ 2 2 := by
      dsimp only [ρ₀]; exact Real.sq_sqrt (div_nonneg hQ1.le hA22_pos.le)
    rw [hρ2] at hq0
    exact hq0.symm ▸ (by dsimp only [Q1]; ring)
  set lam : ℝ := iterDirDerivR 2 m (fun x => B x 2 2) p₀ / A₁ p₀ 2 2
  have he0_ne : e2 0 ≠ 0 := fun h => by have := congrArg (fun v : R2 => v 0) h; simp [e2] at this
  have he1_ne : e2 1 ≠ 0 := fun h => by have := congrArg (fun v : R2 => v 1) h; simp [e2] at this
  have he01_ne : e2 0 + e2 1 ≠ 0 := fun h => by
    have := congrArg (fun v : R2 => v 0) h; simp [e2] at this
  have h00 := hQB_zero (e2 0) he0_ne
  have h11 := hQB_zero (e2 1) he1_ne
  have h01 := hQB_zero (e2 0 + e2 1) he01_ne
  have hc0 : (0 : Fin 2).castSucc = (0 : Fin 3) := rfl
  have hc1 : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl
  have he2_00 : e2 0 0 = 1 := by simp [e2]
  have he2_01 : e2 0 1 = 0 := by simp [e2]
  have he2_10 : e2 1 0 = 0 := by simp [e2]
  have he2_11 : e2 1 1 = 1 := by simp [e2]
  simp only [Fin.sum_univ_two, hc0, hc1, PiLp.add_apply, he2_00, he2_01, he2_10, he2_11,
    mul_one, mul_zero, add_zero, zero_add] at h00 h11 h01
  have hBsym : iterDirDerivR 2 m (fun x => B x 1 0) p₀ =
      iterDirDerivR 2 m (fun x => B x 0 1) p₀ := by
    have hfn : (fun x : R3 => B x 1 0) = fun x => B x 0 1 := funext fun x => by
      simp [B, elliptic_symm3 hE₁ x 0 1, elliptic_symm3 hE₂ x 0 1]
    rw [hfn]
  have hAsym : A₁ p₀ 1 0 = A₁ p₀ 0 1 := elliptic_symm3 hE₁ p₀ 0 1
  have hdB00 : iterDirDerivR 2 m (fun x => B x 0 0) p₀ = -lam * A₁ p₀ 0 0 := by
    dsimp only [lam]; linarith
  have hdB11 : iterDirDerivR 2 m (fun x => B x 1 1) p₀ = -lam * A₁ p₀ 1 1 := by
    dsimp only [lam]; linarith
  have hdB01 : iterDirDerivR 2 m (fun x => B x 0 1) p₀ = -lam * A₁ p₀ 0 1 := by
    rw [hBsym, hAsym] at h01; dsimp only [lam]; linarith
  let φ : ℝ → R3 := fun τ => p₀ + τ • b3 2
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
  obtain ⟨h1m_02, h1m_12, h1m_20, h1m_21, h1m_det⟩ :=
    isOrderNBdryNormalGauge_entries hA₁ hE₁ hBNG₁ x₀ (Metric.mem_ball_self hδ) m (by omega)
  obtain ⟨h2m_02, h2m_12, h2m_20, h2m_21, h2m_det⟩ :=
    isOrderNBdryNormalGauge_entries hA₂ hE₂ hBNG₂ x₀ (Metric.mem_ball_self hδ) m (by omega)
  obtain ⟨_, _, _, _, h10_det⟩ :=
    isOrderNBdryNormalGauge_entries hA₁ hE₁ hBNG₁ x₀ (Metric.mem_ball_self hδ) 0 (by omega)
  have hdet1 : A₁ p₀ 0 0 * A₁ p₀ 1 1 - A₁ p₀ 0 1 ^ 2 = 1 := by
    simp only [iterDirDerivR] at h10_det; linarith
  have hdet_m_of : ∀ {A : AnisoMatR 3}
      (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j)),
      iterDirDerivR 2 m (fun x => A x 0 0 * A x 1 1 - A x 0 1 ^ 2 - 1) p₀ = 0 →
      iteratedDeriv m (fun τ => A (φ τ) 0 0 * A (φ τ) 1 1 - A (φ τ) 0 1 * A (φ τ) 0 1) 0 = 0 := by
    intro A hA h0
    have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : R3 => A x 0 0 * A x 1 1 - A x 0 1 ^ 2) :=
      ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).pow 2)
    have h1 := iteratedDeriv_comp_line 2 m (hsm.sub (contDiff_const (c := (1 : ℝ)))) p₀ 0
    simp only [zero_smul, add_zero] at h1
    rw [← h1] at h0
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A (φ τ) 0 0 * A (φ τ) 1 1 - A (φ τ) 0 1 ^ 2) :=
      hsm.comp hφ
    change iteratedDeriv m (fun τ => (A (φ τ) 0 0 * A (φ τ) 1 1 - A (φ τ) 0 1 ^ 2) - 1) 0 = 0 at h0
    rw [iteratedDeriv_fun_sub (hf1.contDiffAt.of_le (by simp)) contDiffAt_const] at h0
    have hc0' : iteratedDeriv m (fun _ : ℝ => (1 : ℝ)) 0 = 0 := by
      cases m with
      | zero => omega
      | succ n =>
        rw [iteratedDeriv_succ']
        have hz : deriv (fun _ : ℝ => (1 : ℝ)) = 0 := by funext τ; simp
        rw [hz, iteratedDeriv_zero_fn]; rfl
    rw [hc0', sub_zero] at h0
    simpa only [sq] using h0
  have hdet_m :
      iteratedDeriv m (fun τ => A₁ (φ τ) 0 0 * A₁ (φ τ) 1 1 - A₁ (φ τ) 0 1 * A₁ (φ τ) 0 1) 0 =
      iteratedDeriv m (fun τ => A₂ (φ τ) 0 0 * A₂ (φ τ) 1 1 - A₂ (φ τ) 0 1 * A₂ (φ τ) 0 1) 0 := by
    rw [hdet_m_of hA₁ h1m_det, hdet_m_of hA₂ h2m_det]
  have hlt_eq : ∀ i j : Fin 3, ∀ k < m,
      iteratedDeriv k (fun τ => A₁ (φ τ) i j) 0 = iteratedDeriv k (fun τ => A₂ (φ τ) i j) 0 := by
    intro i j k hk
    rw [iteratedDeriv_comp_line 2 k (hA₁ i j) p₀ 0, iteratedDeriv_comp_line 2 k (hA₂ i j) p₀ 0,
      zero_smul, add_zero]
    exact hprev x₀ (Metric.mem_ball_self hδ) k hk i j
  have hf1_00 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 0 0) := (hA₁ 0 0).comp hφ
  have hf1_11 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 1 1) := (hA₁ 1 1).comp hφ
  have hf1_01 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (φ τ) 0 1) := (hA₁ 0 1).comp hφ
  have hf2_00 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 0 0) := (hA₂ 0 0).comp hφ
  have hf2_11 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 1 1) := (hA₂ 1 1).comp hφ
  have hf2_01 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (φ τ) 0 1) := (hA₂ 0 1).comp hφ
  have hsub_0011 := iteratedDeriv_mul_sub_of_lt_eq_bng hf1_00 hf2_00 hf1_11 hf2_11
    hm (hlt_eq 0 0) (hlt_eq 1 1)
  have hsub_0101 := iteratedDeriv_mul_sub_of_lt_eq_bng hf1_01 hf2_01 hf1_01 hf2_01
    hm (hlt_eq 0 1) (hlt_eq 0 1)
  have hdiff0 : (iteratedDeriv m (fun τ => A₁ (φ τ) 0 0 * A₁ (φ τ) 1 1) 0 -
      iteratedDeriv m (fun τ => A₂ (φ τ) 0 0 * A₂ (φ τ) 1 1) 0) -
      (iteratedDeriv m (fun τ => A₁ (φ τ) 0 1 * A₁ (φ τ) 0 1) 0 -
      iteratedDeriv m (fun τ => A₂ (φ τ) 0 1 * A₂ (φ τ) 0 1) 0) = 0 := by
    rw [iteratedDeriv_fun_sub ((hf1_00.mul hf1_11).contDiffAt.of_le (by simp))
        ((hf1_01.mul hf1_01).contDiffAt.of_le (by simp)),
      iteratedDeriv_fun_sub ((hf2_00.mul hf2_11).contDiffAt.of_le (by simp))
        ((hf2_01.mul hf2_01).contDiffAt.of_le (by simp))] at hdet_m
    linarith
  rw [hsub_0011, hsub_0101] at hdiff0
  have hlink : ∀ i j : Fin 3,
      iteratedDeriv m (fun τ => A₁ (φ τ) i j) 0 - iteratedDeriv m (fun τ => A₂ (φ τ) i j) 0 =
        iterDirDerivR 2 m (fun x => B x i j) p₀ := fun i j => by
    rw [iteratedDeriv_comp_line 2 m (hA₁ i j) p₀ 0, iteratedDeriv_comp_line 2 m (hA₂ i j) p₀ 0,
      zero_smul, add_zero, hB_iter]
  simp only [hlink, φ, zero_smul, add_zero, hdB00, hdB11, hdB01] at hdiff0
  have hlam0 : lam = 0 := by
    have : -2 * lam * (A₁ p₀ 0 0 * A₁ p₀ 1 1 - A₁ p₀ 0 1 ^ 2) = 0 := by linarith
    rw [hdet1, mul_one] at this; linarith
  have hdB22 : iterDirDerivR 2 m (fun x => B x 2 2) p₀ = 0 := by
    dsimp only [lam] at hlam0
    exact (div_eq_zero_iff.mp hlam0).resolve_right hA22_pos.ne'
  have hB0 : ∀ i j : Fin 3, iterDirDerivR 2 m (fun x => B x i j) p₀ = 0 := fun i j => by
    fin_cases i <;> fin_cases j
    · change iterDirDerivR 2 m (fun x => B x 0 0) p₀ = 0; rw [hdB00, hlam0]; ring
    · change iterDirDerivR 2 m (fun x => B x 0 1) p₀ = 0; rw [hdB01, hlam0]; ring
    · change iterDirDerivR 2 m (fun x => B x 0 2) p₀ = 0; rw [hB_iter, h1m_02, h2m_02, sub_self]
    · change iterDirDerivR 2 m (fun x => B x 1 0) p₀ = 0; rw [hBsym, hdB01, hlam0]; ring
    · change iterDirDerivR 2 m (fun x => B x 1 1) p₀ = 0; rw [hdB11, hlam0]; ring
    · change iterDirDerivR 2 m (fun x => B x 1 2) p₀ = 0; rw [hB_iter, h1m_12, h2m_12, sub_self]
    · change iterDirDerivR 2 m (fun x => B x 2 0) p₀ = 0; rw [hB_iter, h1m_20, h2m_20, sub_self]
    · change iterDirDerivR 2 m (fun x => B x 2 1) p₀ = 0; rw [hB_iter, h1m_21, h2m_21, sub_self]
    · exact hdB22
  intro i j
  have h := hB0 i j
  rw [hB_iter] at h; linarith

/-- **Finite-Order Boundary-Normal-Gauge Jet Determination in Weak `H¹(Q_L)`:**
if `A₁, A₂` are smooth uniformly elliptic 3D conductivities in order-`(2 * N + 5)` boundary-normal
gauge on `B(x₀, δ) × {-L/2}` with equal weak `H¹(Q_L)` DtN maps, then all normal derivatives of
order `0 ≤ m ≤ N` agree identically on `B(x₀, δ) × {-L/2}`. -/
theorem aniso_bdry_jet_determination_of_orderN_bng_3D_H1 {L c_min C_max δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (_hδ : 0 < δ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {N : ℕ}
    (hBNG₁ : IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) A₁)
    (hBNG₂ : IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂) :
    ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
      iterDirDerivR 2 m (fun x => A₁ x i j) (pt3 x' (-L / 2)) =
        iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2)) := by
  intro m hm
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x' hx'
    have hdx' : ‖x' - x₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx'
    set δ' : ℝ := δ - ‖x' - x₀‖
    have hδ' : 0 < δ' := by linarith
    have hsub_δ : Metric.ball x' δ' ⊆ Metric.ball x₀ δ := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
      have htri : ‖y - x₀‖ ≤ ‖y - x'‖ + ‖x' - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (y - x') (x' - x₀)
      linarith
    have hx'0 : |x' 0| < L / 2 := by
      have h0 : |x' 0 - x₀ 0| ≤ ‖x' - x₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x₀) 0
      have htri : |x' 0| ≤ |x' 0 - x₀ 0| + |x₀ 0| := by
        simpa [sub_add_cancel] using abs_add_le (x' 0 - x₀ 0) (x₀ 0)
      linarith
    have hx'1 : |x' 1| < L / 2 := by
      have h1 : |x' 1 - x₀ 1| ≤ ‖x' - x₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x₀) 1
      have htri : |x' 1| ≤ |x' 1 - x₀ 1| + |x₀ 1| := by
        simpa [sub_add_cancel] using abs_add_le (x' 1 - x₀ 1) (x₀ 1)
      linarith
    have hBNG1' : IsOrderNBdryNormalGauge L x' δ' (2 * (N + 3) - 1) A₁ := fun y hy k hk =>
      hBNG₁ y (hsub_δ hy) k (by omega)
    have hBNG2' : IsOrderNBdryNormalGauge L x' δ' (2 * (N + 3) - 1) A₂ := fun y hy k hk =>
      hBNG₂ y (hsub_δ hy) k (by omega)
    cases m with
    | zero =>
      have hB0_1 : IsOrderNBdryNormalGauge L x' δ' 0 A₁ := fun y hy k hk =>
        hBNG1' y hy k (by omega)
      have hB0_2 : IsOrderNBdryNormalGauge L x' δ' 0 A₂ := fun y hy k hk =>
        hBNG2' y hy k (by omega)
      have heq := aniso_bdry_value_determination_of_order0_bng_3D_H1 hL hc_min hδ'
        hA₁ hA₂ hE₁ hE₂ hx'0 hx'1 hB0_1 hB0_2 hdtn
      intro i j; exact congrFun (congrFun heq i) j
    | succ m =>
      exact aniso_bdry_normal_deriv_step_of_orderN_bng_3D_H1 hL hc_min hδ'
        hA₁ hA₂ hE₁ hE₂ hx'0 hx'1 (P := N + 3) (Nat.succ_pos m) (by omega)
        hBNG1' hBNG2' hdtn fun y hy k hk => ih k hk (by omega) y (hsub_δ hy)

private lemma hasEqualWeakH1AnisoDtN_const_indep {L c C c' C' : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hc' : 0 < c') {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₁ : IsAnisoElliptic c C A₁} {hE₂ : IsAnisoElliptic c C A₂}
    (hE₁' : IsAnisoElliptic c' C' A₁) (hE₂' : IsAnisoElliptic c' C' A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc hA₁ hA₂ hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN hL hc' hA₁ hA₂ hE₁' hE₂' := fun g h hg hh => by
  rw [weakAnisoDtNPairing_const_indep hL hc' hc hA₁ hE₁' hE₁,
    weakAnisoDtNPairing_const_indep hL hc' hc hA₂ hE₂' hE₂]
  exact hdtn g h hg hh

/-- **Gauge-Free Lee–Uhlmann (1989, *CPAM*, Theorem 1.1) Arbitrary-Order Boundary Jet Determination
in Weak `H¹(Q_L)`:**
for ANY two smooth (`C^∞`) uniformly elliptic 3D anisotropic conductivities `A₁, A₂` with equal
weak `H¹(Q_L)` Dirichlet-to-Neumann maps (**with ZERO `IsBdryNormalGauge` input hypothesis!**),
any open patch `B(x₀, δ) ⊂ (-L/2, L/2)²` of the bottom face, and any order `N : ℕ`, there exist
global `C^∞` boundary-fixing diffeomorphisms `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` of `Q_L` putting `Φ₁_* A₁`
and `Φ₂_* A₂` into canonical order-`(2 * N + 5)` boundary-normal gauge on `B(x₀, δ) × {-L/2}`
such that ALL normal derivatives of order `0 ≤ m ≤ N` agree identically on `B(x₀, δ) × {-L/2}`. -/
theorem gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂) (N : ℕ) :
    ∃ Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3,
      IsGlobalBoxDiffeo L Φ₁ Ψ₁ ∧ IsGlobalBoxDiffeo L Φ₂ Ψ₂ ∧
      IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) (boxDiffeoPush Φ₁ Ψ₁ A₁) ∧
      IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) (boxDiffeoPush Φ₂ Ψ₂ A₂) ∧
      ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
        iterDirDerivR 2 m (fun x => boxDiffeoPush Φ₁ Ψ₁ A₁ x i j) (pt3 x' (-L / 2)) =
          iterDirDerivR 2 m (fun x => boxDiffeoPush Φ₂ Ψ₂ A₂ x i j) (pt3 x' (-L / 2)) := by
  obtain ⟨Φ₁, Ψ₁, hD₁, hBNG₁⟩ :=
    exists_orderN_bdryNormal_diffeo_3D hL hc hδ hx0 hx1 hA₁ hE₁ (2 * N + 5)
  obtain ⟨Φ₂, Ψ₂, hD₂, hBNG₂⟩ :=
    exists_orderN_bdryNormal_diffeo_3D hL hc hδ hx0 hx1 hA₂ hE₂ (2 * N + 5)
  obtain ⟨c₁, C₁, hc₁, hEA1_1, hEB1_1⟩ := exists_isAnisoElliptic_boxDiffeoPush hc hD₁ hE₁
  obtain ⟨c₂, C₂, hc₂, hEA2_2, hEB2_2⟩ := exists_isAnisoElliptic_boxDiffeoPush hc hD₂ hE₂
  set c' := min c₁ c₂
  set C' := max C₁ C₂
  have hc' : 0 < c' := lt_min hc₁ hc₂
  have hEA₁' : IsAnisoElliptic c' C' A₁ :=
    isAnisoElliptic_mono (min_le_left _ _) (le_max_left _ _) hEA1_1
  have hEA₂' : IsAnisoElliptic c' C' A₂ :=
    isAnisoElliptic_mono (min_le_right _ _) (le_max_right _ _) hEA2_2
  have hEB₁' : IsAnisoElliptic c' C' (boxDiffeoPush Φ₁ Ψ₁ A₁) :=
    isAnisoElliptic_mono (min_le_left _ _) (le_max_left _ _) hEB1_1
  have hEB₂' : IsAnisoElliptic c' C' (boxDiffeoPush Φ₂ Ψ₂ A₂) :=
    isAnisoElliptic_mono (min_le_right _ _) (le_max_right _ _) hEB2_2
  have hA₁_c : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j) := fun i j => (hA₁ i j).continuous
  have hA₂_c : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j) := fun i j => (hA₂ i j).continuous
  have hdtn1 : HasEqualWeakH1AnisoDtN hL hc'
      (continuous_boxDiffeoPush hD₁ hA₁_c) hA₁_c hEB₁' hEA₁' :=
    hasEqualWeakH1AnisoDtN_boxDiffeoPush hL hc' hD₁ hA₁_c hEA₁' hEB₁'
  have hdtn12 : HasEqualWeakH1AnisoDtN hL hc' hA₁_c hA₂_c hEA₁' hEA₂' :=
    hasEqualWeakH1AnisoDtN_const_indep hL hc hc' hEA₁' hEA₂' hdtn
  have hdtn2 : HasEqualWeakH1AnisoDtN hL hc'
      hA₂_c (continuous_boxDiffeoPush hD₂ hA₂_c) hEA₂' hEB₂' :=
    hasEqualWeakH1AnisoDtN_symm hL hc'
      (hasEqualWeakH1AnisoDtN_boxDiffeoPush hL hc' hD₂ hA₂_c hEA₂' hEB₂')
  have hdtn_push : HasEqualWeakH1AnisoDtN hL hc'
      (fun i j => (contDiff_boxDiffeoPush hD₁ hA₁ i j).continuous)
      (fun i j => (contDiff_boxDiffeoPush hD₂ hA₂ i j).continuous) hEB₁' hEB₂' :=
    hasEqualWeakH1AnisoDtN_trans hL hc' (hasEqualWeakH1AnisoDtN_trans hL hc' hdtn1 hdtn12) hdtn2
  refine ⟨Φ₁, Ψ₁, Φ₂, Ψ₂, hD₁, hD₂, hBNG₁, hBNG₂, ?_⟩
  exact aniso_bdry_jet_determination_of_orderN_bng_3D_H1 hL hc' hδ
    (contDiff_boxDiffeoPush hD₁ hA₁) (contDiff_boxDiffeoPush hD₂ hA₂)
    hEB₁' hEB₂' hx0 hx1 hBNG₁ hBNG₂ hdtn_push

/-- **Single-Relative-Diffeomorphism Gauge-Free Lee–Uhlmann Boundary Jet Theorem in Weak
`H¹(Q_L)`:**
under the same hypotheses as `gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1`, there exists a
SINGLE global `C^∞` boundary-fixing diffeomorphism `(Φ, Ψ)` of `Q_L` such that `Φ_* A₁` and `A₂`
have identical normal jets to order `N` across the entire open patch `B(x₀, δ) × {-L/2}`! -/
theorem gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂) (N : ℕ) :
    ∃ Φ Ψ : R3 → R3,
      IsGlobalBoxDiffeo L Φ Ψ ∧
      ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
        iterDirDerivR 2 m (fun x => boxDiffeoPush Φ Ψ A₁ x i j) (pt3 x' (-L / 2)) =
          iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2)) := by
  obtain ⟨Φ₁, Ψ₁, Φ₂, Ψ₂, hD₁, hD₂, _, _, hjet⟩ :=
    gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1 hL hc hδ hx0 hx1 hA₁ hA₂ hE₁ hE₂ hdtn N
  set Φ : R3 → R3 := Ψ₂ ∘ Φ₁
  set Ψ : R3 → R3 := Ψ₁ ∘ Φ₂
  have hD : IsGlobalBoxDiffeo L Φ Ψ := hD₂.symm.comp hD₁
  set A₁' := boxDiffeoPush Φ₁ Ψ₁ A₁
  set A₂' := boxDiffeoPush Φ₂ Ψ₂ A₂
  have hA₁'_sm := contDiff_boxDiffeoPush hD₁ hA₁
  have hA₂'_sm := contDiff_boxDiffeoPush hD₂ hA₂
  have hPush1 : boxDiffeoPush Φ Ψ A₁ = boxDiffeoPush Ψ₂ Φ₂ A₁' :=
    boxDiffeoPush_comp hD₂.symm hD₁ A₁
  have hPush2 : A₂ = boxDiffeoPush Ψ₂ Φ₂ A₂' := by
    have hid1 : Ψ₂ ∘ Φ₂ = id := funext hD₂.left_inv
    have hc := boxDiffeoPush_comp hD₂.symm hD₂ A₂
    rw [hid1, boxDiffeoPush_refl] at hc
    exact hc
  refine ⟨Φ, Ψ, hD, fun m hm x' hx' i j => ?_⟩
  set p := pt3 x' (-L / 2)
  have hdx' : ‖x' - x₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx'
  have hx'0 : |x' 0| < L / 2 := by
    have h0 : |x' 0 - x₀ 0| ≤ ‖x' - x₀‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x₀) 0
    have htri : |x' 0| ≤ |x' 0 - x₀ 0| + |x₀ 0| := by
      simpa [sub_add_cancel] using abs_add_le (x' 0 - x₀ 0) (x₀ 0)
    linarith
  have hx'1 : |x' 1| < L / 2 := by
    have h1 : |x' 1 - x₀ 1| ≤ ‖x' - x₀‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x' - x₀) 1
    have htri : |x' 1| ≤ |x' 1 - x₀ 1| + |x₀ 1| := by
      simpa [sub_add_cancel] using abs_add_le (x' 1 - x₀ 1) (x₀ 1)
    linarith
  have hΦ2_p : Φ₂ p = p := by
    let y : Fin 2 → ℝ := ![x' 0, x' 1]
    have hy : y ∈ boxCube 2 L := by
      intro α _; fin_cases α
      · change -L / 2 < x' 0 ∧ x' 0 ≤ L / 2; rw [abs_lt] at hx'0; constructor <;> linarith
      · change -L / 2 < x' 1 ∧ x' 1 ≤ L / 2; rw [abs_lt] at hx'1; constructor <;> linarith
    have hp_bp : p = boxPoint b3 2 (-L / 2) y := by
      ext k
      have h1 : boxPoint b3 2 (-L / 2) y k = ⟪b3 k, boxPoint b3 2 (-L / 2) y⟫ := by
        rw [inner_b3_eq]
      rw [h1]
      fin_cases k
      · have h0 := boxPoint_inner_succAbove b3 (2 : Fin 3) (-L / 2) y 0
        have hs0 : Fin.succAbove (2 : Fin 3) 0 = 0 := rfl
        rw [hs0] at h0
        simpa [p, pt3, b3, y] using h0.symm
      · have h1' := boxPoint_inner_succAbove b3 (2 : Fin 3) (-L / 2) y 1
        have hs1 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
        rw [hs1] at h1'
        simpa [p, pt3, b3, y] using h1'.symm
      · have h2' := boxPoint_inner_same b3 (2 : Fin 3) (-L / 2) y
        simpa [p, pt3, b3] using h2'.symm
    rw [hp_bp]
    exact (hD₂.fix_bdry 2 y hy).2
  set q : ℝ → R3 := fun τ => p + τ • b3 2
  have hq_sm : ContDiff ℝ (⊤ : ℕ∞) q := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hΦq_sm : ContDiff ℝ (⊤ : ℕ∞) (fun τ => Φ₂ (q τ)) := hD₂.smooth.comp hq_sm
  set δ' : ℝ := (‖x' - x₀‖ + δ) / 2
  have hδ'_lt : δ' < δ := by dsimp only [δ']; linarith
  have hdx'_lt : ‖x' - x₀‖ < δ' := by dsimp only [δ']; linarith
  obtain ⟨L0, hL0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hΦq_sm.continuous_fderiv (by simp)).continuousOn
  set L_Φ : ℝ := max L0 1
  have hLΦ_pos : 0 < L_Φ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hΦq_lip : ∀ τ : ℝ, |τ| ≤ 1 → ‖Φ₂ (q τ) - p‖ ≤ L_Φ * |τ| := fun τ hτ => by
    have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => hΦq_sm.differentiable (by simp) u)
      (fun u hu => (hL0 u hu).trans (le_max_left L0 (1 : ℝ)))
      (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Icc (-1) 1) (abs_le.mp hτ)
    have hq0 : Φ₂ (q 0) = p := by simp [q, hΦ2_p]
    simpa [hq0, Real.norm_eq_abs] using h
  set r : ℝ := min 1 ((δ' - ‖x' - x₀‖) / L_Φ)
  have hr : 0 < r := lt_min zero_lt_one (div_pos (by linarith) hLΦ_pos)
  have hr1 : r ≤ 1 := min_le_left _ _
  set r_z : ℝ := L_Φ * r + 1
  have hrz : 0 < r_z := by positivity
  have hdiff_van : ∀ k l : Fin 3, ∃ C_kl : ℝ, 0 ≤ C_kl ∧
      ∀ y' ∈ Metric.closedBall x₀ δ', ∀ w : ℝ, |w| ≤ r_z →
        |A₁' (pt3 y' (-L / 2 + w)) l k - A₂' (pt3 y' (-L / 2 + w)) l k| ≤
          C_kl * |w| ^ (N + 1) := fun k l => by
    refine uniform_taylor_vanish_abs hδ'_lt hrz ((hA₁'_sm l k).sub (hA₂'_sm l k))
      fun y' hy' n hn => ?_
    let φ : ℝ → R3 := fun τ => pt3 y' (-L / 2) + τ • b3 2
    have hline : ContDiff ℝ (⊤ : ℕ∞) φ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have h1 := iteratedDeriv_comp_line 2 n ((hA₁'_sm l k).sub (hA₂'_sm l k)) (pt3 y' (-L / 2)) 0
    have h2 := iteratedDeriv_comp_line 2 n (hA₁'_sm l k) (pt3 y' (-L / 2)) 0
    have h3 := iteratedDeriv_comp_line 2 n (hA₂'_sm l k) (pt3 y' (-L / 2)) 0
    simp only [zero_smul, add_zero] at h1 h2 h3
    have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁' (pt3 y' (-L / 2) + τ • b3 2) l k) :=
      (hA₁'_sm l k).comp hline
    have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂' (pt3 y' (-L / 2) + τ • b3 2) l k) :=
      (hA₂'_sm l k).comp hline
    rw [← h1, iteratedDeriv_fun_sub (hf1.contDiffAt.of_le (by simp))
      (hf2.contDiffAt.of_le (by simp)), h2, h3, hjet n hn y' hy' l k, sub_self]
  choose C_kl hCkl_nn hCkl using hdiff_van
  have hJ_bd : ∃ M_J : ℝ, 0 ≤ M_J ∧ ∀ τ : ℝ, |τ| ≤ r → ∀ k l : Fin 3,
      abs (|(clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ)))).det|⁻¹ *
        clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) i l *
        clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) j k) ≤ M_J := by
    have hpt : ∀ k l : Fin 3, ∃ m_kl : ℝ, 0 ≤ m_kl ∧ ∀ τ : ℝ, |τ| ≤ r →
        abs (|(clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ)))).det|⁻¹ *
          clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) i l *
          clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) j k) ≤ m_kl := fun k l => by
      have hc_fn : Continuous (fun τ : ℝ =>
          |(clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ)))).det|⁻¹ *
            clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) i l *
            clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) j k) :=
        ((((contDiff_boxJac_det_inv hD₂.symm).mul (contDiff_boxJac hD₂.symm i l)).mul
          (contDiff_boxJac hD₂.symm j k)).continuous).comp hΦq_sm.continuous
      obtain ⟨m0, hm0⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
        hc_fn.continuousOn
      refine ⟨max m0 0, le_max_right _ _, fun τ hτ => ?_⟩
      have hm0' : abs (|(clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ)))).det|⁻¹ *
          clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) i l *
          clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) j k) ≤ m0 := by
        simpa [Real.norm_eq_abs] using hm0 τ (abs_le.mp hτ)
      exact hm0'.trans (le_max_left _ _)
    choose m_kl hm_nn hm_kl using hpt
    refine ⟨∑ k : Fin 3, ∑ l : Fin 3, m_kl k l,
      Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => hm_nn k l,
      fun τ hτ k l => (hm_kl k l τ hτ).trans ((Finset.single_le_sum (fun l' _ => hm_nn k l')
        (Finset.mem_univ l)).trans (Finset.single_le_sum
          (fun k' _ => Finset.sum_nonneg fun l' _ => hm_nn k' l') (Finset.mem_univ k)))⟩
  obtain ⟨M_J, hMJ_nn, hMJ⟩ := hJ_bd
  set C_sum : ℝ := ∑ k : Fin 3, ∑ l : Fin 3, M_J * C_kl k l * L_Φ ^ (N + 1)
  have hCsum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by
    have := hCkl_nn k l; positivity
  have hbd_O : ∀ τ : ℝ, |τ| ≤ r →
      |boxDiffeoPush Φ Ψ A₁ (q τ) i j - A₂ (q τ) i j| ≤ C_sum * |τ| ^ (N + 1) := fun τ hτ => by
    have hτ1 : |τ| ≤ 1 := hτ.trans hr1
    have hΦ_dist : ‖Φ₂ (q τ) - p‖ ≤ L_Φ * |τ| := hΦq_lip τ hτ1
    have hproj_mem : proj2 (Φ₂ (q τ)) ∈ Metric.closedBall x₀ δ' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have h1 : ‖proj2 (Φ₂ (q τ)) - x'‖ ≤ ‖Φ₂ (q τ) - p‖ := by
        have hsq : ‖proj2 (Φ₂ (q τ)) - x'‖ ^ 2 ≤ ‖Φ₂ (q τ) - p‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply, proj2_apply_0,
            proj2_apply_1, p, pt3_apply_0, pt3_apply_1, pt3_apply_2, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (Φ₂ (q τ) 2 - -L / 2)]
        have h2 := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2
      have htri : ‖proj2 (Φ₂ (q τ)) - x₀‖ ≤ ‖proj2 (Φ₂ (q τ)) - x'‖ + ‖x' - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (proj2 (Φ₂ (q τ)) - x') (x' - x₀)
      have hLτ : L_Φ * |τ| ≤ δ' - ‖x' - x₀‖ := by
        calc L_Φ * |τ| ≤ L_Φ * r := mul_le_mul_of_nonneg_left hτ hLΦ_pos.le
          _ ≤ L_Φ * ((δ' - ‖x' - x₀‖) / L_Φ) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hLΦ_pos.le
          _ = δ' - ‖x' - x₀‖ := mul_div_cancel₀ _ hLΦ_pos.ne'
      linarith
    set w := Φ₂ (q τ) 2 + L / 2
    have hw_le : |w| ≤ L_Φ * |τ| := by
      have h1 : |Φ₂ (q τ) 2 - p 2| ≤ ‖Φ₂ (q τ) - p‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (Φ₂ (q τ) - p) 2
      have hp2 : p 2 = -L / 2 := pt3_apply_2 _ _
      have hw_eq : w = Φ₂ (q τ) 2 - p 2 := by dsimp [w]; rw [hp2]; ring
      rw [hw_eq]; exact h1.trans hΦ_dist
    have hw_rz : |w| ≤ r_z := by
      have : L_Φ * |τ| ≤ L_Φ * r := mul_le_mul_of_nonneg_left hτ hLΦ_pos.le
      dsimp [r_z]; linarith
    have hpt_eq : pt3 (proj2 (Φ₂ (q τ))) (-L / 2 + w) = Φ₂ (q τ) := by
      have : -L / 2 + w = Φ₂ (q τ) 2 := by dsimp [w]; ring
      rw [this, pt3_proj2_eq]
    have hdiff_eq : boxDiffeoPush Φ Ψ A₁ (q τ) i j - A₂ (q τ) i j =
        ∑ k : Fin 3, ∑ l : Fin 3,
          (|(clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ)))).det|⁻¹ *
            clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) i l *
            clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) j k) *
            (A₁' (Φ₂ (q τ)) l k - A₂' (Φ₂ (q τ)) l k) := by
      conv_lhs => rw [hPush1, hPush2]
      simp only [boxDiffeoPush, pushforwardAniso, pushforwardMatAt_apply3,
        ← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ k : Fin 3, |∑ l : Fin 3, _|
        ≤ ∑ k : Fin 3, ∑ l : Fin 3, M_J * C_kl k l * L_Φ ^ (N + 1) * |τ| ^ (N + 1) := by
          refine Finset.sum_le_sum fun k _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun l _ => ?_)
          rw [abs_mul]
          have hA_bd := hCkl k l (proj2 (Φ₂ (q τ))) hproj_mem w hw_rz
          rw [hpt_eq] at hA_bd
          have hw_pow : |w| ^ (N + 1) ≤ L_Φ ^ (N + 1) * |τ| ^ (N + 1) := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hw_le _
          calc _ ≤ M_J * (C_kl k l * (L_Φ ^ (N + 1) * |τ| ^ (N + 1))) :=
                mul_le_mul (hMJ τ hτ k l)
                  (hA_bd.trans (mul_le_mul_of_nonneg_left hw_pow (hCkl_nn k l)))
                  (abs_nonneg _) hMJ_nn
            _ = M_J * C_kl k l * L_Φ ^ (N + 1) * |τ| ^ (N + 1) := by ring
      _ = C_sum * |τ| ^ (N + 1) := by simp only [C_sum, Finset.sum_mul]
  have hsm_diff : ContDiff ℝ (⊤ : ℕ∞) (fun τ => boxDiffeoPush Φ Ψ A₁ (q τ) i j - A₂ (q τ) i j) :=
    ((contDiff_boxDiffeoPush hD hA₁ i j).sub (hA₂ i j)).comp hq_sm
  have hvan := iteratedDeriv_eq_zero_of_abs_le_mul_pow hsm_diff hr hCsum_nn hbd_O m hm
  have h1 := iteratedDeriv_comp_line 2 m (contDiff_boxDiffeoPush hD hA₁ i j) p 0
  have h2 := iteratedDeriv_comp_line 2 m (hA₂ i j) p 0
  simp only [zero_smul, add_zero] at h1 h2
  have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => boxDiffeoPush Φ Ψ A₁ (p + τ • b3 2) i j) :=
    (contDiff_boxDiffeoPush hD hA₁ i j).comp hq_sm
  have hf2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (p + τ • b3 2) i j) := (hA₂ i j).comp hq_sm
  rw [iteratedDeriv_fun_sub (hf1.contDiffAt.of_le (by simp))
    (hf2.contDiffAt.of_le (by simp)), h1, h2] at hvan
  linarith

end GaugeFreeLeeUhlmannBdryJet

/-! ## Section 4: Non-Trivial Tilted `z`-Varying Witness, Strict Concavity Witness & Capstone -/

section WitnessesAndCapstone

/-- A smooth (`C^∞`) `z`-varying tilted 3D anisotropic conductivity that violates boundary-normal
gauge at BOTH order `0` (`A₀₂ ≠ 0`, `A₁₂ ≠ 0`, `det A_T = 2 ≠ 1`) AND order `1`
(`∂_{x₂} A₀₂(0, 0, -1) = cos(-1)/16 ≠ 0`). -/
noncomputable def tiltedVaryingCond (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  tiltedMat + (Real.sin (x 2) / 16) • !![0, 0, 1; 0, 0, 0; 1, 0, 0]

theorem contDiff_tiltedVaryingCond (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => tiltedVaryingCond x i j) := by
  unfold tiltedVaryingCond
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, tiltedMat, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, mul_one, add_zero,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.add ((Real.contDiff_sin.comp (contDiff_coord3 2)).div_const 16)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const.add ((Real.contDiff_sin.comp (contDiff_coord3 2)).div_const 16)
  · exact contDiff_const
  · exact contDiff_const

/-- **Tilted `z`-Varying Anisotropic Witness (`tiltedVaryingCond_witness`):**
proves that `tiltedVaryingCond` is `C^∞`, uniformly elliptic (`1/8 ≤ · ≤ 7`), violates
`IsBdryNormalGauge` at BOTH order 0 and order 1 on `{x₂ = -1}`, AND for every `N : ℕ` possesses a
global `C^∞` boundary-fixing box diffeomorphism companion `B = Φ_* tiltedVaryingCond` in
`IsOrderNBdryNormalGauge 2 0 (1/2) N B` with equal weak `H¹(Q_2)` DtN map and strictly distinct
boundary value `B (pt3 0 (-1)) ≠ tiltedVaryingCond (pt3 0 (-1))`. -/
theorem tiltedVaryingCond_witness :
    (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => tiltedVaryingCond x i j)) ∧
    IsAnisoElliptic (1 / 8) 7 tiltedVaryingCond ∧
    tiltedVaryingCond (pt3 0 (-1)) 0 2 ≠ 0 ∧
    tiltedVaryingCond (pt3 0 (-1)) 1 2 ≠ 0 ∧
    tiltedVaryingCond (pt3 0 (-1)) 0 0 * tiltedVaryingCond (pt3 0 (-1)) 1 1 -
      tiltedVaryingCond (pt3 0 (-1)) 0 1 ^ 2 ≠ 1 ∧
    iterDirDerivR 2 1 (fun x => tiltedVaryingCond x 0 2) (pt3 0 (-1)) ≠ 0 ∧
    (∀ N : ℕ, ∃ (c' C' : ℝ) (hc' : 0 < c') (Φ Ψ : R3 → R3)
        (hD : IsGlobalBoxDiffeo 2 Φ Ψ)
        (hE1 : IsAnisoElliptic c' C' (boxDiffeoPush Φ Ψ tiltedVaryingCond))
        (hE2 : IsAnisoElliptic c' C' tiltedVaryingCond),
      IsOrderNBdryNormalGauge 2 0 (1 / 2) N (boxDiffeoPush Φ Ψ tiltedVaryingCond) ∧
      HasEqualWeakH1AnisoDtN (by norm_num : (0 : ℝ) < 2) hc'
        (fun i j => (contDiff_boxDiffeoPush hD contDiff_tiltedVaryingCond i j).continuous)
        (fun i j => (contDiff_tiltedVaryingCond i j).continuous) hE1 hE2 ∧
      boxDiffeoPush Φ Ψ tiltedVaryingCond (pt3 0 (-1)) ≠ tiltedVaryingCond (pt3 0 (-1))) := by
  have hsm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => tiltedVaryingCond x i j) :=
    contDiff_tiltedVaryingCond
  have hE : IsAnisoElliptic (1 / 8) 7 tiltedVaryingCond := fun x => by
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [tiltedVaryingCond, tiltedMat, Matrix.transpose_apply]
    · have h0 := (tiltedMat_witness.1 x).2 v
      dsimp only at h0
      have hq : dotProduct v ((tiltedVaryingCond x).mulVec v) =
          dotProduct v (tiltedMat.mulVec v) + (Real.sin (x 2) / 8) * (v 0 * v 2) := by
        simp [tiltedVaryingCond, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      have hs_le : Real.sin (x 2) ≤ 1 := Real.sin_le_one _
      have hs_ge : -1 ≤ Real.sin (x 2) := Real.neg_one_le_sin _
      have hsum : ∑ i : Fin 3, v i ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        simp [Fin.sum_univ_three]
      rw [hsum] at h0
      rw [hq, hsum]
      have hprod : |Real.sin (x 2) / 8 * (v 0 * v 2)| ≤ (1 / 16) * (v 0 ^ 2 + v 2 ^ 2) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
        have habs_s : |Real.sin (x 2)| ≤ 1 := abs_le.mpr ⟨hs_ge, hs_le⟩
        have habs_v : |v 0 * v 2| ≤ (v 0 ^ 2 + v 2 ^ 2) / 2 := by
          rw [abs_le]; constructor <;>
            nlinarith [sq_nonneg (v 0 - v 2), sq_nonneg (v 0 + v 2)]
        calc |Real.sin (x 2)| / 8 * |v 0 * v 2|
            ≤ (1 / 8) * ((v 0 ^ 2 + v 2 ^ 2) / 2) :=
              mul_le_mul (div_le_div_of_nonneg_right habs_s (by norm_num)) habs_v (abs_nonneg _)
                (by norm_num)
          _ = (1 / 16) * (v 0 ^ 2 + v 2 ^ 2) := by ring
      have hpr := abs_le.mp hprod
      constructor <;> nlinarith [h0.1, h0.2, sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have h02 : tiltedVaryingCond (pt3 0 (-1)) 0 2 ≠ 0 := by
    have hv : tiltedVaryingCond (pt3 0 (-1)) 0 2 = 1 + Real.sin (-1) / 16 := by
      simp [tiltedVaryingCond, tiltedMat, pt3, b3]
    rw [hv]; linarith [Real.neg_one_le_sin (-1)]
  have h12 : tiltedVaryingCond (pt3 0 (-1)) 1 2 ≠ 0 := by
    simp [tiltedVaryingCond, tiltedMat]
  have hdet : tiltedVaryingCond (pt3 0 (-1)) 0 0 * tiltedVaryingCond (pt3 0 (-1)) 1 1 -
      tiltedVaryingCond (pt3 0 (-1)) 0 1 ^ 2 ≠ 1 := by
    norm_num [tiltedVaryingCond, tiltedMat]
  have hd02 : iterDirDerivR 2 1 (fun x => tiltedVaryingCond x 0 2) (pt3 0 (-1)) ≠ 0 := by
    have h1 := iteratedDeriv_comp_line 2 1 (hsm 0 2) (pt3 0 (-1)) 0
    simp only [zero_smul, add_zero] at h1
    rw [← h1, iteratedDeriv_one]
    have hfn : (fun τ : ℝ => tiltedVaryingCond (pt3 0 (-1) + τ • b3 2) 0 2) =
        fun τ => 1 + Real.sin (-1 + τ) / 16 := funext fun τ => by
      simp [tiltedVaryingCond, tiltedMat, pt3, b3]
    rw [hfn]
    have hder : HasDerivAt (fun τ : ℝ => 1 + Real.sin (-1 + τ) / 16) (Real.cos (-1) / 16) 0 := by
      have harg : HasDerivAt (fun τ : ℝ => (-1 : ℝ) + τ) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (-1 : ℝ)
      have hsin : HasDerivAt (fun τ : ℝ => Real.sin (-1 + τ)) (Real.cos (-1 + 0) * 1) 0 :=
        (Real.hasDerivAt_sin (-1 + 0)).comp (0 : ℝ) harg
      simpa using (hsin.div_const 16).const_add (1 : ℝ)
    rw [hder.deriv, Real.cos_neg]
    have hcos_pos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩
    positivity
  refine ⟨hsm, hE, h02, h12, hdet, hd02, fun N => ?_⟩
  have hL : (0 : ℝ) < 2 := by norm_num
  have hc : (0 : ℝ) < 1 / 8 := by norm_num
  have hδ : (0 : ℝ) < 1 / 2 := by norm_num
  have hx0 : |(0 : R2) 0| + 1 / 2 < 2 / 2 := by norm_num
  have hx1 : |(0 : R2) 1| + 1 / 2 < 2 / 2 := by norm_num
  obtain ⟨Φ, Ψ, hD, hBNG⟩ := exists_orderN_bdryNormal_diffeo_3D hL hc hδ hx0 hx1 hsm hE N
  obtain ⟨c', C', hc', hEA', hEB'⟩ := exists_isAnisoElliptic_boxDiffeoPush hc hD hE
  have hne : boxDiffeoPush Φ Ψ tiltedVaryingCond (pt3 0 (-1)) ≠ tiltedVaryingCond (pt3 0 (-1)) := by
    intro heq
    have h0 := (isOrderNBdryNormalGauge_entries (contDiff_boxDiffeoPush hD hsm) hEB' hBNG
      0 (Metric.mem_ball_self hδ) 0 (Nat.zero_le N)).1
    have hp : pt3 (0 : R2) (-(2 : ℝ) / 2) = pt3 (0 : R2) (-1) := by norm_num
    simp only [iterDirDerivR, hp] at h0
    rw [heq] at h0
    exact h02 h0
  exact ⟨c', C', hc', Φ, Ψ, hD, hEB', hEA', hBNG,
    hasEqualWeakH1AnisoDtN_boxDiffeoPush hL hc' hD (fun i j => (hsm i j).continuous) hEA' hEB', hne⟩

/-- **Strict Concavity Witness for the 2nd-Order Fréchet Derivative of Weak `H¹` DtN:**
for `L = 2`, background `A₀ = I₃`, smooth bounded symmetric perturbation `H(x) = x₀ · I₃`, and
affine trace `g(x) = x₀`, the nonlinear weak `H¹(Q_2)` DtN energy `t ↦ ⟨Λ_{I₃ + t H} g, g⟩` is
real-analytic at `t = 0` with **strictly negative** 2nd derivative (`< 0`), confirming genuine
second-order nonlinearity of the weak `H¹` Dirichlet-to-Neumann operator. -/
theorem secondDeriv_dtnPairing_strict_neg_witness :
    let hL : (0 : ℝ) < 2 := by norm_num
    let A₀ : AnisoMatR 3 := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let H : AnisoMatR 3 := fun x => (x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let gFn : R3 → ℝ := fun x => x 0
    have hg : ContDiff ℝ 1 gFn := (contDiff_coord3 0).of_le le_top
    let g : H1Box3 2 := embH1 2 hL gFn hg
    IsMeasurableAnisoElliptic 2 1 1 A₀ ∧
    IsBddSymmPert 2 1 H ∧
    AnalyticAt ℝ (fun t : ℝ => dtnPairing 2 (fun x => A₀ x + t • H x) g g) 0 ∧
    iteratedDeriv 2 (fun t : ℝ => dtnPairing 2 (fun x => A₀ x + t • H x) g g) 0 < 0 := by
  intro hL A₀ H gFn hg g
  have hE0_pt : IsAnisoElliptic 1 1 A₀ := fun x => ⟨Matrix.isSymm_one, fun v => by
    have hdot : dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) = ∑ i : Fin 3, v i ^ 2 := by
      rw [Matrix.one_mulVec]; simp [dotProduct, sq]
    rw [show A₀ x = 1 from rfl, hdot]; simp⟩
  have hE0 : IsMeasurableAnisoElliptic 2 1 1 A₀ :=
    isMeasurableAnisoElliptic_of_continuous (fun _ _ => continuous_const) hE0_pt
  have hH : IsBddSymmPert 2 1 H := by
    refine ⟨fun i j => ?_, ?_⟩
    · have hc : Continuous (fun x : R3 => H x i j) := by
        simp only [H, Matrix.smul_apply, smul_eq_mul]
        exact (contDiff_coord3 0 (n := 0)).continuous.mul continuous_const
      exact hc.aestronglyMeasurable
    · rw [ae_restrict_iff' (measurableSet_boxSetND b3 2)]
      refine Eventually.of_forall fun x hx => ⟨Matrix.isSymm_one.smul (x 0), fun i j => ?_⟩
      have h0 := hx 0; rw [inner_b3_eq] at h0
      have hx0 : |x 0| ≤ 1 := abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      simp only [H, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simpa using hx0
      · simp [Matrix.one_apply_ne hij]
  have han : AnalyticAt ℝ (fun t : ℝ => dtnPairing 2 (fun x => A₀ x + t • H x) g g) 0 :=
    analyticAt_dtnPairing hL zero_lt_one hE0 zero_le_one hH g g
  have hnonpos := secondDeriv_dtnPairing_diag_nonpos hL zero_lt_one hE0 zero_le_one hH g
  have hgrad_g : ∀ x : R3, ∀ j : Fin 3, gradVec gFn x j = if j = 0 then 1 else 0 := fun x j => by
    unfold gradVec gFn
    have hfd : fderiv ℝ (fun z : R3 => z 0) x = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : R3 →L[ℝ] ℝ).fderiv
    rw [hfd]
    fin_cases j <;> simp [EuclideanSpace.single]
  have hlift_eq : weakAnisoDirichletLiftMeas hL zero_lt_one hE0 g = g := by
    symm
    refine weakAnisoDirichletLiftMeas_unique hL zero_lt_one hE0
      (by rw [sub_self]; exact (H10Box3 2 hL).zero_mem) fun e he => ?_
    have hdiv : divAnisoOpR A₀ gFn = 0 := funext fun x => by
      unfold divAnisoOpR
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hconst : (fun z : R3 => A₀ z i j * gradVec gFn z j) =
          fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * (if j = 0 then 1 else 0) :=
        funext fun z => by rw [hgrad_g z j]
      rw [hconst]; simp
    have h2 := h1AnisoBilin_embH1_eq_neg_div (A := A₀) hL zero_lt_one (fun _ _ => contDiff_const)
      hE0_pt ((contDiff_coord3 0).of_le le_top) he
    rw [hdiv] at h2
    simpa [g] using h2
  let eFn : R3 → ℝ := fun x => (1 - x 0 ^ 2) * (1 - x 1 ^ 2) * (1 - x 2 ^ 2)
  have he_sm : ContDiff ℝ 2 eFn :=
    (((contDiff_const.sub ((contDiff_coord3 0).pow 2)).mul
      (contDiff_const.sub ((contDiff_coord3 1).pow 2))).mul
      (contDiff_const.sub ((contDiff_coord3 2).pow 2))).of_le le_top
  have he_bdry : VanishesBoxBdryR 2 eFn := fun j y _ => by
    have hself : ∀ (k : Fin 3) (t : ℝ), boxPoint b3 k t y k = t := fun k t => by
      have h1 : boxPoint b3 k t y k = ⟪b3 k, boxPoint b3 k t y⟫ := by rw [inner_b3_eq]
      rw [h1, boxPoint_inner_same]
    fin_cases j
    · change eFn (boxPoint b3 0 (2 / 2) y) = 0 ∧ eFn (boxPoint b3 0 (-2 / 2) y) = 0
      constructor <;> (dsimp only [eFn]; rw [hself 0]; norm_num)
    · change eFn (boxPoint b3 1 (2 / 2) y) = 0 ∧ eFn (boxPoint b3 1 (-2 / 2) y) = 0
      constructor <;> (dsimp only [eFn]; rw [hself 1]; norm_num)
    · change eFn (boxPoint b3 2 (2 / 2) y) = 0 ∧ eFn (boxPoint b3 2 (-2 / 2) y) = 0
      constructor <;> (dsimp only [eFn]; rw [hself 2]; norm_num)
  set e : H1Box3 2 := embH1 2 hL eFn (he_sm.of_le (by norm_num))
  have he_mem : e ∈ H10Box3 2 hL := embH1_mem_H10Box3 hL he_sm he_bdry
  have hB_neg : h1AnisoBilin 2 H g e < 0 := by
    rw [h1AnisoBilin_embH1 hL H hg (he_sm.of_le (by norm_num))]
    unfold anisoWeakBilin anisoWeakEnergy
    have hgrad_e0 : ∀ x : R3, gradVec eFn x 0 =
        -2 * x 0 * (1 - x 1 ^ 2) * (1 - x 2 ^ 2) := fun x => by
      unfold gradVec
      have hline_arg : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single 0 (1 : ℝ))
          (EuclideanSpace.single 0 (1 : ℝ)) 0 := by
        simpa using
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).const_add x
      have hfe : HasFDerivAt eFn (fderiv ℝ eFn x)
          ((fun t : ℝ => x + t • EuclideanSpace.single 0 (1 : ℝ)) 0) := by
        simpa using (he_sm.differentiable (by norm_num) x).hasFDerivAt
      have hline := hfe.comp_hasDerivAt (0 : ℝ) hline_arg
      have heq : (eFn ∘ fun t : ℝ => x + t • EuclideanSpace.single 0 (1 : ℝ)) =
          fun t => (1 - (x 0 + t) ^ 2) * ((1 - x 1 ^ 2) * (1 - x 2 ^ 2)) := funext fun t => by
        simp [eFn, EuclideanSpace.single]; ring
      rw [heq] at hline
      have hd : HasDerivAt (fun t : ℝ => (1 - (x 0 + t) ^ 2) * ((1 - x 1 ^ 2) * (1 - x 2 ^ 2)))
          ((-2 * x 0) * ((1 - x 1 ^ 2) * (1 - x 2 ^ 2))) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        have h2 : HasDerivAt (fun t : ℝ => (x 0 + t) ^ 2) (2 * (x 0 + 0) ^ 1 * 1) 0 := h1.pow 2
        have h3 : HasDerivAt (fun t : ℝ => 1 - (x 0 + t) ^ 2) (-(2 * (x 0 + 0) ^ 1 * 1)) 0 :=
          h2.const_sub (1 : ℝ)
        simpa using h3.mul_const ((1 - x 1 ^ 2) * (1 - x 2 ^ 2))
      have hu := hline.unique hd
      linarith
    have hint_eq : (∫ x in boxSetND b3 2,
          dotProduct (gradVec gFn x) ((H x).mulVec (gradVec eFn x))) =
        -∫ x in boxSetND b3 2, 2 * x 0 ^ 2 * (1 - x 1 ^ 2) * (1 - x 2 ^ 2) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 2) fun x _ => ?_
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, H, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, hgrad_g, hgrad_e0]
      norm_num; ring
    rw [hint_eq]
    set f : R3 → ℝ := fun x => 2 * x 0 ^ 2 * (1 - x 1 ^ 2) * (1 - x 2 ^ 2)
    have hf_cont : Continuous f :=
      ((continuous_const.mul ((contDiff_coord3 0 (n := 0)).continuous.pow 2)).mul
        (continuous_const.sub ((contDiff_coord3 1 (n := 0)).continuous.pow 2))).mul
        (continuous_const.sub ((contDiff_coord3 2 (n := 0)).continuous.pow 2))
    have hf_int : IntegrableOn f (boxSetND b3 2) volume :=
      (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBox3 2)).mono_set
        (boxSetND_subset_closedBox3 2)
    set c : R3 := WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]
    set B : Set R3 := Metric.ball c (1 / 4)
    have hB_sub : B ⊆ boxSetND b3 2 := fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      intro j
      rw [inner_b3_eq]
      have hle : |x j - c j| ≤ ‖x - c‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) j
      have hcoord : |x j - c j| < 1 / 4 := lt_of_le_of_lt hle hx
      rw [abs_lt] at hcoord
      fin_cases j
      · change -2 / 2 < x 0 ∧ x 0 ≤ 2 / 2; simp [c] at hcoord; constructor <;> linarith
      · change -2 / 2 < x 1 ∧ x 1 ≤ 2 / 2; simp [c] at hcoord; constructor <;> linarith
      · change -2 / 2 < x 2 ∧ x 2 ≤ 2 / 2; simp [c] at hcoord; constructor <;> linarith
    have hf_nn : ∀ x ∈ boxSetND b3 2, 0 ≤ f x := fun x hx => by
      have h1 := hx 1; have h2 := hx 2
      rw [inner_b3_eq] at h1 h2
      have h1s : 0 ≤ 1 - x 1 ^ 2 := by nlinarith [h1.1, h1.2]
      have h2s : 0 ≤ 1 - x 2 ^ 2 := by nlinarith [h2.1, h2.2]
      dsimp [f]; positivity
    have hf_lb : ∀ x ∈ B, (1 / 16 : ℝ) ≤ f x := fun x hx => by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hle0 : |x 0 - c 0| ≤ ‖x - c‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) 0
      have hle1 : |x 1 - c 1| ≤ ‖x - c‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) 1
      have hle2 : |x 2 - c 2| ≤ ‖x - c‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) 2
      have h0 : |x 0 - 1 / 2| < 1 / 4 := by simpa [c] using lt_of_le_of_lt hle0 hx
      have h1 : |x 1| < 1 / 4 := by simpa [c] using lt_of_le_of_lt hle1 hx
      have h2 : |x 2| < 1 / 4 := by simpa [c] using lt_of_le_of_lt hle2 hx
      rw [abs_lt] at h0 h1 h2
      have hx0_sq : (1 / 16 : ℝ) ≤ x 0 ^ 2 := by nlinarith
      have hx1_sq : (1 / 2 : ℝ) ≤ 1 - x 1 ^ 2 := by nlinarith
      have hx2_sq : (1 / 2 : ℝ) ≤ 1 - x 2 ^ 2 := by nlinarith
      dsimp [f]
      have : (1 / 16 : ℝ) ≤ 2 * (1 / 16) * (1 / 2) * (1 / 2) * 2 := by norm_num
      nlinarith [mul_le_mul hx0_sq hx1_sq (by norm_num) (sq_nonneg (x 0))]
    have hB_pos : 0 < volume.real B := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨Metric.measure_ball_pos volume c (by norm_num), measure_ball_lt_top⟩
    have hge1 : (1 / 16 : ℝ) * volume.real B ≤ ∫ x in B, f x := by
      have h1 := setIntegral_mono_on
        (integrableOn_const (hs := measure_ball_lt_top.ne))
        (hf_int.mono_set hB_sub) Metric.isOpen_ball.measurableSet hf_lb
      simpa [B, mul_comm] using h1
    have hge2 : ∫ x in B, f x ≤ ∫ x in boxSetND b3 2, f x :=
      setIntegral_mono_set hf_int (ae_restrict_of_forall_mem (measurableSet_boxSetND b3 2) hf_nn)
        (Eventually.of_forall fun x hx => hB_sub hx)
    have hpos_int : 0 < ∫ x in boxSetND b3 2, f x :=
      lt_of_lt_of_le (by positivity) (hge1.trans hge2)
    linarith
  have hne0 : iteratedDeriv 2 (fun t : ℝ => dtnPairing 2 (fun x => A₀ x + t • H x) g g) 0 ≠ 0 := by
    intro h0
    have hall := (secondDeriv_dtnPairing_diag_eq_zero_iff hL zero_lt_one hE0 zero_le_one hH g).mp h0
    have he0 := hall e he_mem
    rw [hlift_eq] at he0
    linarith
  exact ⟨hE0, hH, han, lt_of_le_of_ne hnonpos hne0⟩

/-- **AH72 Capstone — Gauge-Free Lee–Uhlmann Arbitrary-Order Boundary Jet Determination &
Real-Analytic Concave Nonlinear Weak `H¹(Q_L)` Anisotropic DtN:**
1. Full Born–Neumann real-analyticity (`HasFPowerSeriesAt` & `AnalyticAt`) of the nonlinear weak
   `H¹(Q_L)` anisotropic DtN map at every bounded measurable uniformly elliptic background.
2. Exact 2nd-order Fréchet derivative formula and concavity (`d²/dt² ⟨Λ_{A₀ + t H} g, g⟩ ≤ 0`).
3. Explicit global `C^∞` boundary-fixing box diffeomorphism putting any smooth uniformly elliptic
   3D conductivity into order-`N` boundary-normal gauge on any open boundary patch.
4. Gauge-free Lee–Uhlmann (1989, *CPAM*, Theorem 1.1) arbitrary-order (`∀ m ≤ N`) boundary jet
   determination in weak `H¹(Q_L)` with ZERO `IsBdryNormalGauge` input hypothesis (both canonical
   boundary-normal form and single relative diffeomorphism form `Φ_* A₁ ≡_N A₂`).
5. Concrete non-trivial `z`-varying tilted anisotropic witness (violating boundary-normal gauge at
   both orders 0 and 1) and strictly negative 2nd-derivative concavity witness. -/
theorem gauge_free_aniso_bdry_jet_and_analytic_dtn_3D_capstone :
    (∀ {L c C M : ℝ}, 0 < L → 0 < c → ∀ {A₀ H : AnisoMatR 3},
      IsMeasurableAnisoElliptic L c C A₀ → 0 ≤ M → IsBddSymmPert L M H →
      ∀ (g h : H1Box3 L),
      AnalyticAt ℝ (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g h) 0 ∧
      iteratedDeriv 2 (fun t : ℝ => dtnPairing L (fun x => A₀ x + t • H x) g g) 0 ≤ 0) ∧
    (∀ {L c C δ : ℝ}, 0 < L → 0 < c → 0 < δ →
      ∀ {x₀ : R2}, |x₀ 0| + δ < L / 2 → |x₀ 1| + δ < L / 2 →
      ∀ {A : AnisoMatR 3}, (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j)) →
      IsAnisoElliptic c C A → ∀ N : ℕ,
      ∃ Φ Ψ : R3 → R3, IsGlobalBoxDiffeo L Φ Ψ ∧
        IsOrderNBdryNormalGauge L x₀ δ N (boxDiffeoPush Φ Ψ A)) ∧
    (∀ {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c), 0 < δ →
      ∀ {x₀ : R2}, |x₀ 0| + δ < L / 2 → |x₀ 1| + δ < L / 2 →
      ∀ {A₁ A₂ : AnisoMatR 3}
        (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
        (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
        (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂),
      HasEqualWeakH1AnisoDtN hL hc (fun i j => (hA₁ i j).continuous)
        (fun i j => (hA₂ i j).continuous) hE₁ hE₂ → ∀ N : ℕ,
      ∃ Φ Ψ : R3 → R3, IsGlobalBoxDiffeo L Φ Ψ ∧
        ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
          iterDirDerivR 2 m (fun x => boxDiffeoPush Φ Ψ A₁ x i j) (pt3 x' (-L / 2)) =
            iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2))) ∧
    (IsAnisoElliptic (1 / 8) 7 tiltedVaryingCond ∧
      tiltedVaryingCond (pt3 0 (-1)) 0 2 ≠ 0 ∧
      iterDirDerivR 2 1 (fun x => tiltedVaryingCond x 0 2) (pt3 0 (-1)) ≠ 0) ∧
    (let hL : (0 : ℝ) < 2 := by norm_num
      let A₀ : AnisoMatR 3 := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
      let H : AnisoMatR 3 := fun x => (x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
      let g : H1Box3 2 := embH1 2 hL (fun x => x 0) ((contDiff_coord3 0).of_le le_top)
      iteratedDeriv 2 (fun t : ℝ => dtnPairing 2 (fun x => A₀ x + t • H x) g g) 0 < 0) :=
  ⟨fun hL hc _ _ hE hM hH g h =>
    ⟨analyticAt_dtnPairing hL hc hE hM hH g h,
     secondDeriv_dtnPairing_diag_nonpos hL hc hE hM hH g⟩,
   fun hL hc hδ _ hx0 hx1 _ hA hE N =>
    exists_orderN_bdryNormal_diffeo_3D hL hc hδ hx0 hx1 hA hE N,
   fun hL hc hδ _ hx0 hx1 _ _ hA₁ hA₂ hE₁ hE₂ hdtn N =>
    gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1 hL hc hδ hx0 hx1 hA₁ hA₂ hE₁ hE₂ hdtn N,
   ⟨tiltedVaryingCond_witness.2.1, tiltedVaryingCond_witness.2.2.1,
    tiltedVaryingCond_witness.2.2.2.2.2.1⟩,
   secondDeriv_dtnPairing_strict_neg_witness.2.2.2⟩

end WitnessesAndCapstone

end MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D
