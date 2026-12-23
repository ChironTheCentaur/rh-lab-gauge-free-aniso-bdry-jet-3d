/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D

@[expose] public section

set_option autoImplicit false

/-!
# Local-Data Gauge-Free Anisotropic Boundary Jet Determination & Real-Analytic Uniqueness in 3D

Grand synthesis of Tracks F1 (smooth 3D anisotropic Calderón without gauge normalization) and F3
(local/partial-data 3D Calderón without known collar), directly in the weak `H¹(Q_L)`
Dirichlet-to-Neumann (DtN) framework:

All boundary measurements are restricted to an **arbitrarily small open disk**
`B(x₀, δ) × {-L/2}` on the bottom face of the cube `Q_L = (-L/2, L/2]³` — **all 5 other faces
and the exterior of `B(x₀, δ)` on the bottom face are completely unmeasured, with ZERO known
collar and ZERO boundary-normal gauge normalization on the inputs!**

## Main Results

1. **Local-Patch Support & Weak `H¹` Local-Patch DtN (`Section 1`):**
   - `SupportedOnBottomPatch L x₀ δ g`: `g` vanishes on all 5 other faces (`x₀ = ±L/2`,
     `x₁ = ±L/2`, `x₂ = +L/2`) and outside `B(x₀, δ)` on `{x₂ = -L/2}`.
   - `HasEqualWeakH1LocalPatchAnisoDtN`: equality of weak `H¹(Q_L)` DtN pairings restricted
     strictly to `C²` test pairs satisfying `SupportedOnBottomPatch L x₀ δ`.
   - Exact support proofs showing both `roughWkbCosBdry`/`roughWkbSinBdry` and `wkbBdryTrace`
     satisfy `SupportedOnBottomPatch L x₀ δ` for all sufficiently small scale `s > 0`, and
     Tartar pushforward invariance under global `C^∞` boundary-fixing box diffeomorphisms.
2. **Local-Patch Gauge-Free Boundary Cofactor & Metric Recovery (`Section 2`):**
   - `local_patch_gauge_free_aniso_bdry_cofactor_determination_3D_H1` and
     `local_patch_gauge_free_aniso_bdry_metric_determination_3D_H1`: for any two continuous
     uniformly elliptic 3D anisotropic conductivities Hölder continuous (`C^α`) at `(x', -L/2)`
     with `x' ∈ B(x₀, δ)`, local-patch weak `H¹` DtN equality recovers the boundary cofactor
     `A₂₂ A_T - A_{T2} A_{2T}` and tangential metric `(det A) A⁻¹` with zero gauge fixing.
3. **Local-Patch Gauge-Free Lee–Uhlmann Arbitrary-Order Boundary Jet Determination (`Section 3`):**
   - `local_patch_gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1`: for ANY two `C^∞`
     uniformly elliptic 3D anisotropic conductivities with equal local-patch weak `H¹` DtN on
     `B(x₀, δ) × {-L/2}` (zero `IsBdryNormalGauge` input, zero known collar), constructs global
     `C^∞` boundary-fixing box diffeomorphisms `(Φ₁, Ψ₁), (Φ₂, Ψ₂)` into order-`(2N + 5)`
     boundary-normal gauge whose normal jets agree to all orders `m ≤ N` on `B(x₀, δ) × {-L/2}`.
   - `local_patch_gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1`: single relative global `C^∞`
     boundary-fixing diffeomorphism `(Φ, Ψ)` with `∂_z^m (Φ_* A₁) = ∂_z^m A₂` for all `m ≤ N`
     across `B(x₀, δ) × {-L/2}`.
4. **Local-Patch Real-Analytic 3D Anisotropic Global Uniqueness (`Section 4`):**
   - `local_patch_real_analytic_aniso_calderon_bdryNormal_3D_H1` and
     `local_patch_real_analytic_aniso_calderon_up_to_diffeo_3D_H1`: global equality `A₁ = A₂`
     (and `Φ₁_* A₁ = Φ₂_* A₂`) on ALL of a preconnected open domain `U ⊇ B(p₀, r_g)` — including
     the entire interior and all 5 unmeasured faces — from measurements ONLY on the arbitrarily
     small disk `B(x₀, δ) × {-L/2}`.
5. **Non-Vacuous Witnesses & Capstone (`Section 5`):**
   - Non-trivial bottom-patch-supported probe witness, spatially varying non-diagonal anisotropic
     witness (`tiltedVaryingCond`), real-analytic global uniqueness witness on `B(0, 1/4) × {-1}`,
     and `local_data_gauge_free_aniso_jet_3D_capstone`.
-/

namespace MathlibExt.Analysis.Scattering.LocalDataGaugeFreeAnisoJet3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.NonVacuousAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D
open MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D

/-! ## Section 1: Local-Patch Boundary Support & Weak `H¹(Q_L)` Local-Patch Anisotropic DtN -/

section LocalPatchDtN

/-- A real boundary datum `g : R3 → ℝ` is supported strictly on the open bottom-face patch
`B(x₀, δ) × {-L/2}` of `∂Q_L` if:
1. `g` vanishes identically on ALL FIVE other faces of `∂Q_L` (`x₀ = ±L/2`, `x₁ = ±L/2`,
   `x₂ = +L/2`), AND
2. `g` vanishes on the complement of `Metric.ball x₀ δ` on the bottom face `x₂ = -L/2`. -/
def SupportedOnBottomPatch (L : ℝ) (x₀ : R2) (δ : ℝ) (g : R3 → ℝ) : Prop :=
  (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    g (boxPoint b3 j (L / 2) y) = 0 ∧
    (j ≠ 2 → g (boxPoint b3 j (-L / 2) y) = 0)) ∧
  ∀ (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    proj2 (boxPoint b3 2 (-L / 2) y) ∉ Metric.ball x₀ δ →
      g (boxPoint b3 2 (-L / 2) y) = 0

/-- **Weak `H¹(Q_L)` Local-Patch Anisotropic DtN Equality:**
the weak `H¹(Q_L)` Dirichlet-to-Neumann pairings of `A₁` and `A₂` agree ONLY on `C²` real
boundary test pairs `(g, h)` supported strictly on the open bottom-face disk `B(x₀, δ) × {-L/2}`
(all 5 other faces and the complement of `B(x₀, δ)` are completely unmeasured, with zero known
collar!). -/
def HasEqualWeakH1LocalPatchAnisoDtN {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    (x₀ : R2) (δ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    SupportedOnBottomPatch L x₀ δ g →
    SupportedOnBottomPatch L x₀ δ h →
    weakAnisoDtNPairing hL hc hA₁ hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc hA₂ hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

theorem supportedOnBottomPatch_mono {L δ' δ : ℝ} {x' x₀ : R2}
    (hsub : Metric.ball x' δ' ⊆ Metric.ball x₀ δ) {g : R3 → ℝ}
    (hg : SupportedOnBottomPatch L x' δ' g) :
    SupportedOnBottomPatch L x₀ δ g :=
  ⟨hg.1, fun y hy hnot => hg.2 y hy fun hmem => hnot (hsub hmem)⟩

theorem hasEqualWeakH1LocalPatchAnisoDtN_of_full {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    (x₀ : R2) (δ : ℝ) {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₁ : IsAnisoElliptic c C A₁} {hE₂ : IsAnisoElliptic c C A₂}
    (hfull : HasEqualWeakH1AnisoDtN hL hc hA₁ hA₂ hE₁ hE₂) :
    HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₂ hE₁ hE₂ :=
  fun g h hg hh _ _ => hfull g h hg hh

theorem hasEqualWeakH1LocalPatchAnisoDtN_symm {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {x₀ : R2} {δ : ℝ} {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₁ : IsAnisoElliptic c C A₁} {hE₂ : IsAnisoElliptic c C A₂}
    (h : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₂ hE₁ hE₂) :
    HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₂ hA₁ hE₂ hE₁ :=
  fun g f hg hf hsg hsf => (h g f hg hf hsg hsf).symm

theorem hasEqualWeakH1LocalPatchAnisoDtN_trans {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    {x₀ : R2} {δ : ℝ} {A₁ A₂ A₃ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hA₃ : ∀ i j : Fin 3, Continuous (fun x => A₃ x i j)}
    {hE₁ : IsAnisoElliptic c C A₁} {hE₂ : IsAnisoElliptic c C A₂}
    {hE₃ : IsAnisoElliptic c C A₃}
    (h₁₂ : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₂ hE₁ hE₂)
    (h₂₃ : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₂ hA₃ hE₂ hE₃) :
    HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₃ hE₁ hE₃ :=
  fun g f hg hf hsg hsf => (h₁₂ g f hg hf hsg hsf).trans (h₂₃ g f hg hf hsg hsf)

theorem hasEqualWeakH1LocalPatchAnisoDtN_const_indep {L c C c' C' : ℝ} (hL : 0 < L)
    (hc : 0 < c) (hc' : 0 < c') {x₀ : R2} {δ : ℝ} {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₁ : IsAnisoElliptic c C A₁} {hE₂ : IsAnisoElliptic c C A₂}
    (hE₁' : IsAnisoElliptic c' C' A₁) (hE₂' : IsAnisoElliptic c' C' A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₂ hE₁ hE₂) :
    HasEqualWeakH1LocalPatchAnisoDtN hL hc' x₀ δ hA₁ hA₂ hE₁' hE₂' :=
  fun g f hg hf hsg hsf => by
    rw [weakAnisoDtNPairing_const_indep hL hc' hc hA₁ hE₁' hE₁,
      weakAnisoDtNPairing_const_indep hL hc' hc hA₂ hE₂' hE₂]
    exact hdtn g f hg hf hsg hsf

theorem hasEqualWeakH1LocalPatchAnisoDtN_mono {L c C δ' δ : ℝ} (hL : 0 < L) (hc : 0 < c)
    {x' x₀ : R2} (hsub : Metric.ball x' δ' ⊆ Metric.ball x₀ δ) {A₁ A₂ : AnisoMatR 3}
    {hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)}
    {hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)}
    {hE₁ : IsAnisoElliptic c C A₁} {hE₂ : IsAnisoElliptic c C A₂}
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₂ hE₁ hE₂) :
    HasEqualWeakH1LocalPatchAnisoDtN hL hc x' δ' hA₁ hA₂ hE₁ hE₂ :=
  fun g f hg hf hsg hsf =>
    hdtn g f hg hf (supportedOnBottomPatch_mono hsub hsg) (supportedOnBottomPatch_mono hsub hsf)

theorem hasEqualWeakH1LocalPatchAnisoDtN_boxDiffeoPush {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)
    (x₀ : R2) (δ : ℝ) {Φ Ψ : R3 → R3} (hD : IsGlobalBoxDiffeo L Φ Ψ) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j)) (hE : IsAnisoElliptic c C A)
    (hE' : IsAnisoElliptic c C (boxDiffeoPush Φ Ψ A)) :
    HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ (continuous_boxDiffeoPush hD hA) hA hE' hE :=
  hasEqualWeakH1LocalPatchAnisoDtN_of_full hL hc x₀ δ
    (hasEqualWeakH1AnisoDtN_boxDiffeoPush hL hc hD hA hE hE')

/-- **Complex Local-Patch Weak `H¹` Alessandrini Vanishing:**
if `A₁, A₂` agree on local-patch weak `H¹` DtN pairings on `B(x₀, δ) × {-L/2}`, then the
complex Alessandrini bilinear form vanishes for any `C²` complex traces `g₁, g₂` whose real
and imaginary parts are supported on `B(x₀, δ) × {-L/2}`. -/
theorem hasEqualWeakH1LocalPatchAnisoDtN_alessandrini_zero_C {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {x₀ : R2} {δ : ℝ} {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc_min x₀ δ hA₁_cont hA₂_cont hE₁ hE₂)
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hs1r : SupportedOnBottomPatch L x₀ δ (fun x => (g₁ x).re))
    (hs1i : SupportedOnBottomPatch L x₀ δ (fun x => (g₁ x).im))
    (hs2r : SupportedOnBottomPatch L x₀ δ (fun x => (g₂ x).re))
    (hs2i : SupportedOnBottomPatch L x₀ δ (fun x => (g₂ x).im)) :
    h1AnisoBilinC L (fun x => A₁ x - A₂ x)
      (weakAnisoDirichletLiftC hL hc_min hA₂_cont hE₂ (embH1C L hL g₂ (hg₂.of_le (by norm_num))))
      (weakAnisoDirichletLiftC hL hc_min hA₁_cont hE₁ (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) =
      0 := by
  have hg1r : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have hg1i : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hg2r : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hg2i : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  have hz : ∀ (a b : R3 → ℝ) (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b),
      SupportedOnBottomPatch L x₀ δ a → SupportedOnBottomPatch L x₀ δ b →
      h1AnisoBilin L (fun x => A₁ x - A₂ x)
        (weakAnisoDirichletLift hL hc_min hA₂_cont hE₂ (embH1 L hL b (hb.of_le (by norm_num))))
        (weakAnisoDirichletLift hL hc_min hA₁_cont hE₁
          (embH1 L hL a (ha.of_le (by norm_num)))) = 0 :=
    fun a b ha hb hsa hsb => by
      rw [← weak_aniso_alessandrini_H1 hL hc_min hA₁_cont hA₂_cont hE₁ hE₂,
        hdtn a b ha hb hsa hsb, sub_self]
  unfold h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  simp only [hz _ _ hg1r hg2r hs1r hs2r, hz _ _ hg1i hg2i hs1i hs2i,
    hz _ _ hg1i hg2r hs1i hs2r, hz _ _ hg1r hg2i hs1r hs2i,
    sub_self, add_zero, Complex.ofReal_zero, mul_zero, add_zero]

private lemma boxPoint_b3_same (i : Fin 3) (v : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 i v y i = v := by
  have h := boxPoint_inner_same b3 i v y
  simpa [b3, EuclideanSpace.inner_single_left] using h

private lemma roughTanBump_eq_zero_of_abs0_gt {x₀ : R2} {s : ℝ} (hs : 0 < s) {x : R3}
    (h0 : s < |x 0 - x₀ 0|) : roughTanBump x₀ s x = 0 := by
  unfold roughTanBump polyMollifier1D
  have hgt : 1 < |(x 0 - x₀ 0) / s| := by
    rw [abs_div, abs_of_pos hs, one_lt_div hs]; exact h0
  rw [ite_eq_right (not_le.mpr hgt), zero_mul]

private lemma roughTanBump_eq_zero_of_abs1_gt {x₀ : R2} {s : ℝ} (hs : 0 < s) {x : R3}
    (h1 : s < |x 1 - x₀ 1|) : roughTanBump x₀ s x = 0 := by
  unfold roughTanBump polyMollifier1D
  have hgt : 1 < |(x 1 - x₀ 1) / s| := by
    rw [abs_div, abs_of_pos hs, one_lt_div hs]; exact h1
  rw [ite_eq_right (not_le.mpr hgt), mul_zero]

private lemma roughTanBump_eq_zero_of_norm_ge {x₀ : R2} {s : ℝ} (hs : 0 < s) {x : R3}
    (hn : Real.sqrt 2 * s < ‖proj2 x - x₀‖) : roughTanBump x₀ s x = 0 := by
  by_contra hne
  have h0 : |x 0 - x₀ 0| ≤ s := by
    by_contra hgt; push Not at hgt; exact hne (roughTanBump_eq_zero_of_abs0_gt hs hgt)
  have h1 : |x 1 - x₀ 1| ≤ s := by
    by_contra hgt; push Not at hgt; exact hne (roughTanBump_eq_zero_of_abs1_gt hs hgt)
  have hsq : ‖proj2 x - x₀‖ ^ 2 ≤ (Real.sqrt 2 * s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, proj2_apply_0, proj2_apply_1, Real.norm_eq_abs]
    have hs0 : |x 0 - x₀ 0| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
    have hs1 : |x 1 - x₀ 1| ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  have hle : ‖proj2 x - x₀‖ ≤ Real.sqrt 2 * s := by
    nlinarith only [hsq, norm_nonneg (proj2 x - x₀),
      show (0 : ℝ) ≤ Real.sqrt 2 * s by positivity]
  linarith

/-- For sufficiently small `s > 0`, the rough cosine boundary probe
`roughWkbCosBdry L (L/2) x' ξ s` is supported strictly on `B(x₀, δ) × {-L/2}`. -/
theorem supportedOnBottomPatch_roughWkbCosBdry {L δ s : ℝ} (hL : 0 < L) (hs : 0 < s)
    {x₀ x' ξ : R2} (hx' : x' ∈ Metric.ball x₀ δ)
    (hs_patch : Real.sqrt 2 * s < δ - ‖x' - x₀‖)
    (hs0 : s < L / 2 - |x' 0|) (hs1 : s < L / 2 - |x' 1|) :
    SupportedOnBottomPatch L x₀ δ (roughWkbCosBdry L (L / 2) x' ξ s) := by
  have hzero_side0 : ∀ x : R3, (x 0 = L / 2 ∨ x 0 = -L / 2) →
      roughWkbCosBdry L (L / 2) x' ξ s x = 0 := fun x hx => by
    have hab : s < |x 0 - x' 0| := by
      have hlo := neg_abs_le (x' 0); have hhi := le_abs_self (x' 0)
      rcases hx with h | h <;> rw [h]
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    unfold roughWkbCosBdry
    rw [roughTanBump_eq_zero_of_abs0_gt hs hab, zero_mul, zero_mul]
  have hzero_side1 : ∀ x : R3, (x 1 = L / 2 ∨ x 1 = -L / 2) →
      roughWkbCosBdry L (L / 2) x' ξ s x = 0 := fun x hx => by
    have hab : s < |x 1 - x' 1| := by
      have hlo := neg_abs_le (x' 1); have hhi := le_abs_self (x' 1)
      rcases hx with h | h <;> rw [h]
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    unfold roughWkbCosBdry
    rw [roughTanBump_eq_zero_of_abs1_gt hs hab, zero_mul, zero_mul]
  refine ⟨fun j y _ => ?_, fun y _ hnot => ?_⟩
  · match j with
    | 0 => exact ⟨hzero_side0 _ (Or.inl (boxPoint_b3_same 0 _ y)),
                  fun _ => hzero_side0 _ (Or.inr (boxPoint_b3_same 0 _ y))⟩
    | 1 => exact ⟨hzero_side1 _ (Or.inl (boxPoint_b3_same 1 _ y)),
                  fun _ => hzero_side1 _ (Or.inr (boxPoint_b3_same 1 _ y))⟩
    | 2 =>
      refine ⟨?_, fun hne => absurd rfl hne⟩
      unfold roughWkbCosBdry roughNormCut
      have h2 : 2 * (boxPoint b3 2 (L / 2) y 2 + L / 2) / (L / 2) - 1 = 3 := by
        rw [boxPoint_b3_same 2 (L / 2) y]; field_simp [hL.ne']; ring
      rw [h2, smoothstep7_eq_zero_of_ge_one (by norm_num), mul_zero, zero_mul]
  · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    have htri : ‖proj2 (boxPoint b3 2 (-L / 2) y) - x₀‖ ≤
        ‖proj2 (boxPoint b3 2 (-L / 2) y) - x'‖ + ‖x' - x₀‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (proj2 (boxPoint b3 2 (-L / 2) y) - x') (x' - x₀)
    have hgt : Real.sqrt 2 * s < ‖proj2 (boxPoint b3 2 (-L / 2) y) - x'‖ := by
      have _ := hx'; linarith
    unfold roughWkbCosBdry
    rw [roughTanBump_eq_zero_of_norm_ge hs hgt, zero_mul, zero_mul]

/-- For sufficiently small `s > 0`, the rough sine boundary probe
`roughWkbSinBdry L (L/2) x' ξ s` is supported strictly on `B(x₀, δ) × {-L/2}`. -/
theorem supportedOnBottomPatch_roughWkbSinBdry {L δ s : ℝ} (hL : 0 < L) (hs : 0 < s)
    {x₀ x' ξ : R2} (hx' : x' ∈ Metric.ball x₀ δ)
    (hs_patch : Real.sqrt 2 * s < δ - ‖x' - x₀‖)
    (hs0 : s < L / 2 - |x' 0|) (hs1 : s < L / 2 - |x' 1|) :
    SupportedOnBottomPatch L x₀ δ (roughWkbSinBdry L (L / 2) x' ξ s) := by
  have hzero_side0 : ∀ x : R3, (x 0 = L / 2 ∨ x 0 = -L / 2) →
      roughWkbSinBdry L (L / 2) x' ξ s x = 0 := fun x hx => by
    have hab : s < |x 0 - x' 0| := by
      have hlo := neg_abs_le (x' 0); have hhi := le_abs_self (x' 0)
      rcases hx with h | h <;> rw [h]
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    unfold roughWkbSinBdry
    rw [roughTanBump_eq_zero_of_abs0_gt hs hab, zero_mul, zero_mul]
  have hzero_side1 : ∀ x : R3, (x 1 = L / 2 ∨ x 1 = -L / 2) →
      roughWkbSinBdry L (L / 2) x' ξ s x = 0 := fun x hx => by
    have hab : s < |x 1 - x' 1| := by
      have hlo := neg_abs_le (x' 1); have hhi := le_abs_self (x' 1)
      rcases hx with h | h <;> rw [h]
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    unfold roughWkbSinBdry
    rw [roughTanBump_eq_zero_of_abs1_gt hs hab, zero_mul, zero_mul]
  refine ⟨fun j y _ => ?_, fun y _ hnot => ?_⟩
  · match j with
    | 0 => exact ⟨hzero_side0 _ (Or.inl (boxPoint_b3_same 0 _ y)),
                  fun _ => hzero_side0 _ (Or.inr (boxPoint_b3_same 0 _ y))⟩
    | 1 => exact ⟨hzero_side1 _ (Or.inl (boxPoint_b3_same 1 _ y)),
                  fun _ => hzero_side1 _ (Or.inr (boxPoint_b3_same 1 _ y))⟩
    | 2 =>
      refine ⟨?_, fun hne => absurd rfl hne⟩
      unfold roughWkbSinBdry roughNormCut
      have h2 : 2 * (boxPoint b3 2 (L / 2) y 2 + L / 2) / (L / 2) - 1 = 3 := by
        rw [boxPoint_b3_same 2 (L / 2) y]; field_simp [hL.ne']; ring
      rw [h2, smoothstep7_eq_zero_of_ge_one (by norm_num), mul_zero, zero_mul]
  · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    have htri : ‖proj2 (boxPoint b3 2 (-L / 2) y) - x₀‖ ≤
        ‖proj2 (boxPoint b3 2 (-L / 2) y) - x'‖ + ‖x' - x₀‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (proj2 (boxPoint b3 2 (-L / 2) y) - x') (x' - x₀)
    have hgt : Real.sqrt 2 * s < ‖proj2 (boxPoint b3 2 (-L / 2) y) - x'‖ := by
      have _ := hx'; linarith
    unfold roughWkbSinBdry
    rw [roughTanBump_eq_zero_of_norm_ge hs hgt, zero_mul, zero_mul]

/-- For `0 < r₀ < L` and small `s > 0`, both the real and imaginary parts of the complex WKB
boundary trace `wkbBdryTrace L x' ξ r₀ hr₀ s` are supported strictly on `B(x₀, δ) × {-L/2}`. -/
theorem supportedOnBottomPatch_wkbBdryTrace {L δ r₀ s : ℝ} (hL : 0 < L) (hr₀ : 0 < r₀)
    (hr₀L : r₀ < L) (hs : 0 < s) {x₀ x' ξ : R2}
    (hs_patch : s / 2 ≤ δ - ‖x' - x₀‖)
    (hs0 : s / 2 < L / 2 - |x' 0|) (hs1 : s / 2 < L / 2 - |x' 1|) :
    SupportedOnBottomPatch L x₀ δ (fun x => (wkbBdryTrace L x' ξ r₀ hr₀ s x).re) ∧
    SupportedOnBottomPatch L x₀ δ (fun x => (wkbBdryTrace L x' ξ r₀ hr₀ s x).im) := by
  have hzero_of_ge : ∀ x : R3, (1 / 2 : ℝ) ≤ ‖s⁻¹ • (proj2 x - x')‖ →
      wkbBdryTrace L x' ξ r₀ hr₀ s x = 0 := fun x hx => by
    unfold wkbBdryTrace; rw [chiFun_supp _ hx, mul_zero]
  have hzero_side0 : ∀ x : R3, (x 0 = L / 2 ∨ x 0 = -L / 2) →
      wkbBdryTrace L x' ξ r₀ hr₀ s x = 0 := fun x hx => by
    refine hzero_of_ge x ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div, le_div_iff₀ hs]
    have hle := PiLp.norm_apply_le (proj2 x - x') 0
    simp only [PiLp.sub_apply, proj2_apply_0, Real.norm_eq_abs] at hle
    have hab : s / 2 < |x 0 - x' 0| := by
      have hlo := neg_abs_le (x' 0); have hhi := le_abs_self (x' 0)
      rcases hx with h | h <;> rw [h]
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    linarith
  have hzero_side1 : ∀ x : R3, (x 1 = L / 2 ∨ x 1 = -L / 2) →
      wkbBdryTrace L x' ξ r₀ hr₀ s x = 0 := fun x hx => by
    refine hzero_of_ge x ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div, le_div_iff₀ hs]
    have hle := PiLp.norm_apply_le (proj2 x - x') 1
    simp only [PiLp.sub_apply, proj2_apply_1, Real.norm_eq_abs] at hle
    have hab : s / 2 < |x 1 - x' 1| := by
      have hlo := neg_abs_le (x' 1); have hhi := le_abs_self (x' 1)
      rcases hx with h | h <;> rw [h]
      · exact lt_of_lt_of_le (by linarith) (le_abs_self _)
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
    linarith
  have hzero_top : ∀ y : Fin 2 → ℝ, wkbBdryTrace L x' ξ r₀ hr₀ s (boxPoint b3 2 (L / 2) y) = 0 :=
    fun y => by
      have heta0 : etaBump r₀ hr₀ (boxPoint b3 2 (L / 2) y 2 + L / 2) = 0 := by
        rw [boxPoint_b3_same 2 (L / 2) y]
        refine (etaBump r₀ hr₀).zero_of_le_dist ?_
        simp only [etaBump, dist_zero_right, Real.norm_eq_abs]
        rw [show L / 2 + L / 2 = L by ring, abs_of_pos hL]
        exact hr₀L.le
      simp [wkbBdryTrace, heta0]
  have hzero_out : ∀ y : Fin 2 → ℝ, proj2 (boxPoint b3 2 (-L / 2) y) ∉ Metric.ball x₀ δ →
      wkbBdryTrace L x' ξ r₀ hr₀ s (boxPoint b3 2 (-L / 2) y) = 0 := fun y hnot => by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    refine hzero_of_ge _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, inv_mul_eq_div, le_div_iff₀ hs]
    have htri : ‖proj2 (boxPoint b3 2 (-L / 2) y) - x₀‖ ≤
        ‖proj2 (boxPoint b3 2 (-L / 2) y) - x'‖ + ‖x' - x₀‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (proj2 (boxPoint b3 2 (-L / 2) y) - x') (x' - x₀)
    linarith
  have hall : (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      wkbBdryTrace L x' ξ r₀ hr₀ s (boxPoint b3 j (L / 2) y) = 0 ∧
      (j ≠ 2 → wkbBdryTrace L x' ξ r₀ hr₀ s (boxPoint b3 j (-L / 2) y) = 0)) ∧
      ∀ (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        proj2 (boxPoint b3 2 (-L / 2) y) ∉ Metric.ball x₀ δ →
          wkbBdryTrace L x' ξ r₀ hr₀ s (boxPoint b3 2 (-L / 2) y) = 0 := by
    refine ⟨fun j y _ => ?_, fun y _ hnot => hzero_out y hnot⟩
    match j with
    | 0 => exact ⟨hzero_side0 _ (Or.inl (boxPoint_b3_same 0 _ y)),
                  fun _ => hzero_side0 _ (Or.inr (boxPoint_b3_same 0 _ y))⟩
    | 1 => exact ⟨hzero_side1 _ (Or.inl (boxPoint_b3_same 1 _ y)),
                  fun _ => hzero_side1 _ (Or.inr (boxPoint_b3_same 1 _ y))⟩
    | 2 => exact ⟨hzero_top y, fun hne => absurd rfl hne⟩
  exact ⟨⟨fun j y hy => ⟨by dsimp only; rw [(hall.1 j y hy).1]; rfl,
            fun hne => by dsimp only; rw [(hall.1 j y hy).2 hne]; rfl⟩,
          fun y hy hnot => by dsimp only; rw [hall.2 y hy hnot]; rfl⟩,
         ⟨fun j y hy => ⟨by dsimp only; rw [(hall.1 j y hy).1]; rfl,
            fun hne => by dsimp only; rw [(hall.1 j y hy).2 hne]; rfl⟩,
          fun y hy hnot => by dsimp only; rw [hall.2 y hy hnot]; rfl⟩⟩

end LocalPatchDtN

/-! ## Section 2: Local-Patch Gauge-Free Boundary Cofactor & Tangential Metric Determination -/

section LocalPatchCofactor

private lemma bdryCofactor2_eq_of_quad_loc {A₁ A₂ : AnisoMatR 3} {p : R3}
    (h : ∀ ξ : R2, ξ ≠ 0 → bdryCofactorQuad A₁ p ξ = bdryCofactorQuad A₂ p ξ) :
    bdryCofactor2 A₁ p = bdryCofactor2 A₂ p := by
  have h1 := h !₂[1, 0] (fun h => by simpa using congrArg (fun v : R2 => v 0) h)
  have h2 := h !₂[0, 1] (fun h => by simpa using congrArg (fun v : R2 => v 1) h)
  have h3 := h !₂[1, 1] (fun h => by simpa using congrArg (fun v : R2 => v 0) h)
  simp only [bdryCofactorQuad, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, mul_one, mul_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h1 h2 h3
  have h4 : bdryCofactor2 A₁ p 0 1 = bdryCofactor2 A₂ p 0 1 := by linarith
  have hs : ∀ A : AnisoMatR 3, bdryCofactor2 A p 1 0 = bdryCofactor2 A p 0 1 := fun A => by
    simp [bdryCofactor2, bdryCofactorMat]
  ext i j
  fin_cases i <;> fin_cases j
  · exact h1
  · exact h4
  · change bdryCofactor2 A₁ p 1 0 = bdryCofactor2 A₂ p 1 0; rw [hs, hs, h4]
  · exact h2

/-- **Local-Patch Gauge-Free Boundary Cofactor Determination in Weak `H¹(Q_L)`:**
two continuous uniformly elliptic 3D anisotropic conductivities, Hölder continuous (`C^α`) at
`(x', -L/2)` for `x' ∈ B(x₀, δ)` and agreeing ONLY on local-patch weak `H¹` DtN pairings
supported in `B(x₀, δ) × {-L/2}` (with zero gauge normalization and zero known collar!),
have identical boundary cofactor `A₂₂ A_T - A_{T2} A_{2T}` at `(x', -L/2)`. -/
theorem local_patch_gauge_free_aniso_bdry_cofactor_determination_3D_H1 {L c C α δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x₀ x' : R2} (hx' : x' ∈ Metric.ball x₀ δ)
    (hx'0 : |x' 0| < L / 2) (hx'1 : |x' 1| < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hhol₁ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x' (-L / 2)) α (fun x => A₁ x i j))
    (hhol₂ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x' (-L / 2)) α (fun x => A₂ x i j))
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₂ hE₁ hE₂) :
    bdryCofactor2 A₁ (pt3 x' (-L / 2)) = bdryCofactor2 A₂ (pt3 x' (-L / 2)) := by
  refine bdryCofactor2_eq_of_quad_loc fun ξ hξ => ?_
  have h1 := gauge_free_aniso_bdry_cofactor_recon_3D_H1 hL hc hα0 hα1 hA₁ hE₁ hx'0 hx'1 hhol₁ hξ
  have h2 := gauge_free_aniso_bdry_cofactor_recon_3D_H1 hL hc hα0 hα1 hA₂ hE₂ hx'0 hx'1 hhol₂ hξ
  have hdx' : ‖x' - x₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx'
  set s₀ : ℝ := min ((δ - ‖x' - x₀‖) / Real.sqrt 2) (min (L / 2 - |x' 0|) (L / 2 - |x' 1|))
  have hs₀ : 0 < s₀ := lt_min (div_pos (by linarith) (by positivity))
    (lt_min (by linarith) (by linarith))
  have hev : bdryProbeEnergy hL hc hA₁ hE₁ x' ξ =ᶠ[𝓝[>] (0 : ℝ)]
      bdryProbeEnergy hL hc hA₂ hE₂ x' ξ := by
    filter_upwards [Ioo_mem_nhdsGT hs₀] with s hs
    have hs_patch : Real.sqrt 2 * s < δ - ‖x' - x₀‖ := by
      have hle : s < (δ - ‖x' - x₀‖) / Real.sqrt 2 := lt_of_lt_of_le hs.2 (min_le_left _ _)
      have hmul := mul_lt_mul_of_pos_left hle (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))
      rwa [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'] at hmul
    have hs0 : s < L / 2 - |x' 0| :=
      lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_left _ _))
    have hs1 : s < L / 2 - |x' 1| :=
      lt_of_lt_of_le hs.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hcos_s := supportedOnBottomPatch_roughWkbCosBdry hL hs.1 (ξ := ξ) hx' hs_patch hs0 hs1
    have hsin_s := supportedOnBottomPatch_roughWkbSinBdry hL hs.1 (ξ := ξ) hx' hs_patch hs0 hs1
    unfold bdryProbeEnergy
    rw [hdtn _ _ (contDiff_roughWkbCosBdry L (L / 2) x' ξ s)
        (contDiff_roughWkbCosBdry L (L / 2) x' ξ s) hcos_s hcos_s,
      hdtn _ _ (contDiff_roughWkbSinBdry L (L / 2) x' ξ s)
        (contDiff_roughWkbSinBdry L (L / 2) x' ξ s) hsin_s hsin_s]
  have h3 := tendsto_nhds_unique (h1.congr' hev) h2
  have h4 := mul_left_cancel₀ roughTanMass_pos.ne' h3
  exact (Real.sqrt_inj (bdryCofactorQuad_pos hc hE₁ _ hξ).le
    (bdryCofactorQuad_pos hc hE₂ _ hξ).le).mp h4

/-- **Local-Patch Gauge-Free Tangential Metric Determination in Weak `H¹(Q_L)`:**
the tangential block of the Riemannian metric `(det A) A⁻¹` at `(x', -L/2)` is uniquely
determined from local-patch weak `H¹` DtN measurements on `B(x₀, δ) × {-L/2}`. -/
theorem local_patch_gauge_free_aniso_bdry_metric_determination_3D_H1 {L c C α δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1)
    {x₀ x' : R2} (hx' : x' ∈ Metric.ball x₀ δ)
    (hx'0 : |x' 0| < L / 2) (hx'1 : |x' 1| < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hhol₁ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x' (-L / 2)) α (fun x => A₁ x i j))
    (hhol₂ : ∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x' (-L / 2)) α (fun x => A₂ x i j))
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₂ hE₁ hE₂) :
    metricOfCond3D (A₁ (pt3 x' (-L / 2))) 0 0 = metricOfCond3D (A₂ (pt3 x' (-L / 2))) 0 0 ∧
    metricOfCond3D (A₁ (pt3 x' (-L / 2))) 0 1 = metricOfCond3D (A₂ (pt3 x' (-L / 2))) 0 1 ∧
    metricOfCond3D (A₁ (pt3 x' (-L / 2))) 1 1 = metricOfCond3D (A₂ (pt3 x' (-L / 2))) 1 1 := by
  have hdet : ∀ {A : AnisoMatR 3}, IsAnisoElliptic c C A → ∀ p, (A p).det ≠ 0 := by
    intro A hE p h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hq := ((hE p).2 v).1
    have hpos : 0 < ∑ j : Fin 3, v j ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
      exact Finset.sum_pos' (fun j _ => sq_nonneg _)
        ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    simp only [hv0, dotProduct_zero] at hq
    nlinarith
  exact (bdryCofactorMat_eq_iff_metric (hE₁ _).1 (hE₂ _).1 (hdet hE₁ _) (hdet hE₂ _)).mp
    (local_patch_gauge_free_aniso_bdry_cofactor_determination_3D_H1 hL hc hα0 hα1 hx' hx'0 hx'1
      hA₁ hA₂ hE₁ hE₂ hhol₁ hhol₂ hdtn)

end LocalPatchCofactor

/-! ## Section 3: Local-Patch Gauge-Free Lee–Uhlmann Arbitrary-Order Boundary Jet Determination -/

section LocalPatchLeeUhlmannJet

private lemma elliptic_symm_loc {c C : ℝ} {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A)
    (p : R3) (i j : Fin 3) : A p j i = A p i j :=
  congrFun (congrFun (hE p).1 i) j

private lemma elliptic_diag_ge_loc {c C : ℝ} {A : AnisoMatR 3} (hE : IsAnisoElliptic c C A)
    (p : R3) (i : Fin 3) : c ≤ A p i i := by
  let v : Fin 3 → ℝ := Pi.single i (1 : ℝ)
  have h := ((hE p).2 v).1
  have hv : ∑ k : Fin 3, v k ^ 2 = 1 := by fin_cases i <;> simp [v, Fin.sum_univ_three]
  have hd : dotProduct v ((A p).mulVec v) = A p i i := by
    fin_cases i <;> simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  rw [hv, hd, mul_one] at h; exact h

private lemma local_patch_aniso_bdry_value_of_order0_bng {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hBNG₁ : IsOrderNBdryNormalGauge L x₀ δ 0 A₁)
    (hBNG₂ : IsOrderNBdryNormalGauge L x₀ δ 0 A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂) :
    A₁ (pt3 x₀ (-L / 2)) = A₂ (pt3 x₀ (-L / 2)) := by
  set p₀ := pt3 x₀ (-L / 2)
  have hcof := local_patch_gauge_free_aniso_bdry_cofactor_determination_3D_H1 hL hc zero_lt_one
    le_rfl (Metric.mem_ball_self hδ) hx0 hx1
    (fun i j => (hA₁ i j).continuous) (fun i j => (hA₂ i j).continuous) hE₁ hE₂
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
  have hA1_22 : 0 < A₁ p₀ 2 2 := hc.trans_le (elliptic_diag_ge_loc hE₁ p₀ 2)
  have hA2_22 : 0 < A₂ p₀ 2 2 := hc.trans_le (elliptic_diag_ge_loc hE₂ p₀ 2)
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
  have hs1 : A₁ p₀ 1 0 = A₁ p₀ 0 1 := elliptic_symm_loc hE₁ p₀ 0 1
  have hs2 : A₂ p₀ 1 0 = A₂ p₀ 0 1 := elliptic_symm_loc hE₂ p₀ 0 1
  dsimp only [p₀] at *
  ext i j; fin_cases i <;> fin_cases j <;> simp_all

private lemma local_patch_aniso_bdry_normal_deriv_step_of_orderN_bng {L c_min C_max δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hδ : 0 < δ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    {P m : ℕ} (hm : 1 ≤ m) (hPm : m + 3 ≤ P)
    (hBNG₁ : IsOrderNBdryNormalGauge L x₀ δ (2 * P - 1) A₁)
    (hBNG₂ : IsOrderNBdryNormalGauge L x₀ δ (2 * P - 1) A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc_min x₀ δ (fun i j => (hA₁ i j).continuous)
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
  have hA22_pos : 0 < A₁ p₀ 2 2 := hc_min.trans_le (elliptic_diag_ge_loc hE₁ p₀ 2)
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
        have hsp : s / 2 ≤ δ - ‖x₀ - x₀‖ := by rw [sub_self, norm_zero, sub_zero]; linarith
        obtain ⟨hgp_r, hgp_i⟩ :=
          supportedOnBottomPatch_wkbBdryTrace hL hr₀ hr₀L hs (ξ := ξ) hsp hs0' hs1'
        obtain ⟨hgm_r, hgm_i⟩ :=
          supportedOnBottomPatch_wkbBdryTrace hL hr₀ hr₀L hs (ξ := -ξ) hsp hs0' hs1'
        have hu1_eq := weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₁_c hE₁ hv1_sm
          hgp_sm (wkbQuasimode_eq_bdryTrace_on_bdry (bngProj A₁) hL (x₀ := x₀) (ξ := ξ)
            ρ₀ hr₀ hr₀L K hs hs0' hs1')
        have hu2_eq := weakAnisoDirichletLiftC_congr_sameBdryTrace hL hc_min hA₂_c hE₂ hv2_sm
          hgm_sm (wkbQuasimode_eq_bdryTrace_on_bdry (bngProj A₂) hL (x₀ := x₀) (ξ := -ξ)
            ρ₀ hr₀ hr₀L K hs hs0' hs1')
        have hal0 := hasEqualWeakH1LocalPatchAnisoDtN_alessandrini_zero_C hL hc_min hA₁_c hA₂_c
          hE₁ hE₂ hdtn hgp_sm hgm_sm hgp_r hgp_i hgm_r hgm_i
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
            have hcoef_nn : 0 ≤ 3 * M_B * (Real.sqrt (κ * R2) * Real.sqrt (κ * R1)) := by
              positivity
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
      simp [B, elliptic_symm_loc hE₁ x 0 1, elliptic_symm_loc hE₂ x 0 1]
    rw [hfn]
  have hAsym : A₁ p₀ 1 0 = A₁ p₀ 0 1 := elliptic_symm_loc hE₁ p₀ 0 1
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
        have hz0 : ∀ k : ℕ, iteratedDeriv k (0 : ℝ → ℝ) = 0 := fun k => by
          induction k with
          | zero => simp [iteratedDeriv_zero]
          | succ k ih => rw [iteratedDeriv_succ, ih]; funext τ; exact deriv_const τ (0 : ℝ)
        rw [hz, hz0]; rfl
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

/-- **Local-Patch Finite-Order Boundary-Normal-Gauge Jet Determination in Weak `H¹(Q_L)`:**
if `A₁, A₂` are smooth uniformly elliptic conductivities in order-`(2 * N + 5)` boundary-normal
gauge on `B(x₀, δ) × {-L/2}` agreeing ONLY on local-patch weak `H¹` DtN pairings supported in
`B(x₀, δ) × {-L/2}`, then all normal derivatives of order `0 ≤ m ≤ N` agree on
`B(x₀, δ) × {-L/2}`. -/
theorem local_patch_aniso_bdry_jet_determination_of_orderN_bng_3D_H1 {L c_min C_max δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (_hδ : 0 < δ)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {N : ℕ}
    (hBNG₁ : IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) A₁)
    (hBNG₂ : IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc_min x₀ δ (fun i j => (hA₁ i j).continuous)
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
    have hdtn' := hasEqualWeakH1LocalPatchAnisoDtN_mono hL hc_min hsub_δ hdtn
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
      have heq := local_patch_aniso_bdry_value_of_order0_bng hL hc_min hδ'
        hA₁ hA₂ hE₁ hE₂ hx'0 hx'1 hB0_1 hB0_2 hdtn'
      intro i j; exact congrFun (congrFun heq i) j
    | succ m =>
      exact local_patch_aniso_bdry_normal_deriv_step_of_orderN_bng hL hc_min hδ'
        hA₁ hA₂ hE₁ hE₂ hx'0 hx'1 (P := N + 3) (Nat.succ_pos m) (by omega)
        hBNG1' hBNG2' hdtn' fun y hy k hk => ih k hk (by omega) y (hsub_δ hy)

/-- **Local-Patch Gauge-Free Lee–Uhlmann (1989) Arbitrary-Order Boundary Jet Determination in
Weak `H¹(Q_L)` (Canonical Boundary-Normal Form):**
for ANY two smooth (`C^∞`) uniformly elliptic 3D anisotropic conductivities `A₁, A₂` whose weak
`H¹(Q_L)` DtN pairings agree ONLY on the arbitrarily small open disk `B(x₀, δ) × {-L/2}`
(**zero `IsBdryNormalGauge` input, zero known collar, all 5 other faces and exterior of
`B(x₀, δ)` completely unmeasured!**), and ANY order `N : ℕ`, there exist global `C^∞`
boundary-fixing diffeomorphisms `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` of `Q_L` putting `Φ₁_* A₁` and
`Φ₂_* A₂` into canonical order-`(2N + 5)` boundary-normal gauge on `B(x₀, δ) × {-L/2}` whose
normal jets agree identically to all orders `0 ≤ m ≤ N` across `B(x₀, δ) × {-L/2}`! -/
theorem local_patch_gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ (fun i j => (hA₁ i j).continuous)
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
  have hdtn1 := hasEqualWeakH1LocalPatchAnisoDtN_boxDiffeoPush hL hc' x₀ δ hD₁ hA₁_c hEA₁' hEB₁'
  have hdtn12 := hasEqualWeakH1LocalPatchAnisoDtN_const_indep hL hc hc' hEA₁' hEA₂' hdtn
  have hdtn2 := hasEqualWeakH1LocalPatchAnisoDtN_symm hL hc'
    (hasEqualWeakH1LocalPatchAnisoDtN_boxDiffeoPush hL hc' x₀ δ hD₂ hA₂_c hEA₂' hEB₂')
  have hdtn_push : HasEqualWeakH1LocalPatchAnisoDtN hL hc' x₀ δ
      (fun i j => (contDiff_boxDiffeoPush hD₁ hA₁ i j).continuous)
      (fun i j => (contDiff_boxDiffeoPush hD₂ hA₂ i j).continuous) hEB₁' hEB₂' :=
    hasEqualWeakH1LocalPatchAnisoDtN_trans hL hc'
      (hasEqualWeakH1LocalPatchAnisoDtN_trans hL hc' hdtn1 hdtn12) hdtn2
  refine ⟨Φ₁, Ψ₁, Φ₂, Ψ₂, hD₁, hD₂, hBNG₁, hBNG₂, ?_⟩
  exact local_patch_aniso_bdry_jet_determination_of_orderN_bng_3D_H1 hL hc' hδ
    (contDiff_boxDiffeoPush hD₁ hA₁) (contDiff_boxDiffeoPush hD₂ hA₂)
    hEB₁' hEB₂' hx0 hx1 hBNG₁ hBNG₂ hdtn_push

private lemma contDiff_boxJac_loc {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ)
    (i j : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (fun z => clmToMat (fderiv ℝ Φ z) i j) := by
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) := h.smooth.fderiv_right (by simp)
  have hev : ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ Φ z (EuclideanSpace.single j (1 : ℝ))) :=
    (ContinuousLinearMap.apply ℝ R3 (EuclideanSpace.single j (1 : ℝ))).contDiff.comp hfd
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hev

private lemma contDiff_boxJac_det_inv_loc {L : ℝ} {Φ Ψ : R3 → R3} (h : IsGlobalBoxDiffeo L Φ Ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => |(clmToMat (fderiv ℝ Φ z)).det|⁻¹) := by
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun z => (clmToMat (fderiv ℝ Φ z)).det) := by
    simp only [Matrix.det_fin_three]
    have hj := contDiff_boxJac_loc h
    exact (((((((hj 0 0).mul (hj 1 1)).mul (hj 2 2)).sub (((hj 0 0).mul (hj 1 2)).mul (hj 2 1))).sub
      (((hj 0 1).mul (hj 1 0)).mul (hj 2 2))).add (((hj 0 1).mul (hj 1 2)).mul (hj 2 0))).add
      (((hj 0 2).mul (hj 1 0)).mul (hj 2 1))).sub (((hj 0 2).mul (hj 1 1)).mul (hj 2 0))
  have hpos : ∀ z, 0 < (clmToMat (fderiv ℝ Φ z)).det := fun z => by
    rw [clmToMat_det_eq]; exact h.det_pos z
  have heq : (fun z => |(clmToMat (fderiv ℝ Φ z)).det|⁻¹) =
      fun z => ((clmToMat (fderiv ℝ Φ z)).det)⁻¹ :=
    funext fun z => by rw [abs_of_pos (hpos z)]
  rw [heq]; exact hdet.inv fun z => (hpos z).ne'

private lemma pushforwardMatAt_apply3_loc (J M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    pushforwardMatAt J M i j =
      ∑ k : Fin 3, ∑ l : Fin 3, (|J.det|⁻¹ * J i l * J j k) * M l k := by
  simp only [pushforwardMatAt, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma pt3_proj2_eq_loc (x : R3) : pt3 (proj2 x) (x 2) = x := by
  ext i; fin_cases i <;> simp [pt3, proj2, e2]

/-- **Local-Patch Single-Relative-Diffeomorphism Gauge-Free Lee–Uhlmann Boundary Jet Theorem in
Weak `H¹(Q_L)`:**
for ANY two smooth (`C^∞`) uniformly elliptic 3D anisotropic conductivities `A₁, A₂` agreeing
ONLY on local-patch weak `H¹(Q_L)` DtN pairings on `B(x₀, δ) × {-L/2}` (zero gauge fixing,
zero known collar, 5 of 6 faces + disk exterior unmeasured), and ANY order `N : ℕ`, there exists
a SINGLE global `C^∞` boundary-fixing box diffeomorphism `(Φ, Ψ)` such that `Φ_* A₁` and `A₂`
have identical normal jets to order `N` across `B(x₀, δ) × {-L/2}`! -/
theorem local_patch_gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ (fun i j => (hA₁ i j).continuous)
      (fun i j => (hA₂ i j).continuous) hE₁ hE₂) (N : ℕ) :
    ∃ Φ Ψ : R3 → R3,
      IsGlobalBoxDiffeo L Φ Ψ ∧
      ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
        iterDirDerivR 2 m (fun x => boxDiffeoPush Φ Ψ A₁ x i j) (pt3 x' (-L / 2)) =
          iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2)) := by
  obtain ⟨Φ₁, Ψ₁, Φ₂, Ψ₂, hD₁, hD₂, _, _, hjet⟩ :=
    local_patch_gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1
      hL hc hδ hx0 hx1 hA₁ hA₂ hE₁ hE₂ hdtn N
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
        simp [b3, EuclideanSpace.inner_single_left]
      rw [h1]
      fin_cases k
      · have h0 := boxPoint_inner_succAbove b3 (2 : Fin 3) (-L / 2) y 0
        have hs0 : Fin.succAbove (2 : Fin 3) 0 = 0 := rfl
        rw [hs0] at h0; simpa [p, pt3, b3, y] using h0.symm
      · have h1' := boxPoint_inner_succAbove b3 (2 : Fin 3) (-L / 2) y 1
        have hs1 : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
        rw [hs1] at h1'; simpa [p, pt3, b3, y] using h1'.symm
      · have h2' := boxPoint_inner_same b3 (2 : Fin 3) (-L / 2) y
        simpa [p, pt3, b3] using h2'.symm
    rw [hp_bp]; exact (hD₂.fix_bdry 2 y hy).2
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
        ((((contDiff_boxJac_det_inv_loc hD₂.symm).mul (contDiff_boxJac_loc hD₂.symm i l)).mul
          (contDiff_boxJac_loc hD₂.symm j k)).continuous).comp hΦq_sm.continuous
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
      rw [this, pt3_proj2_eq_loc]
    have hdiff_eq : boxDiffeoPush Φ Ψ A₁ (q τ) i j - A₂ (q τ) i j =
        ∑ k : Fin 3, ∑ l : Fin 3,
          (|(clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ)))).det|⁻¹ *
            clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) i l *
            clmToMat (fderiv ℝ Ψ₂ (Φ₂ (q τ))) j k) *
            (A₁' (Φ₂ (q τ)) l k - A₂' (Φ₂ (q τ)) l k) := by
      conv_lhs => rw [hPush1, hPush2]
      simp only [boxDiffeoPush, pushforwardAniso, pushforwardMatAt_apply3_loc,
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

end LocalPatchLeeUhlmannJet

/-! ## Section 4: Local-Patch Real-Analytic 3D Anisotropic Global Uniqueness in Weak `H¹(Q_L)` -/

section LocalPatchRealAnalytic

/-- Any smooth uniformly elliptic conductivity satisfying exact `IsBdryNormalGauge` on a 3D ball
`B((x₀, -L/2), r_g)` automatically satisfies `IsOrderNBdryNormalGauge L x₀ δ N` for every
`0 < δ < r_g` and every order `N : ℕ`. -/
theorem isOrderNBdryNormalGauge_of_isBdryNormalGauge {L c C δ r_g : ℝ} {x₀ : R2}
    (hδrg : δ < r_g) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A)
    (hBNG : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A) (N : ℕ) :
    IsOrderNBdryNormalGauge L x₀ δ N A := by
  intro x' hx' k _
  set p := pt3 x' (-L / 2)
  have hdx' : ‖x' - x₀‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hx'
  have hp_mem : p ∈ Metric.ball (pt3 x₀ (-L / 2)) r_g := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 := norm_pt3_sub_le x' x₀ (-L / 2) (-L / 2)
    rw [sub_self, abs_zero, add_zero] at h1
    linarith
  have hline_ev : ∀ᶠ τ in 𝓝 (0 : ℝ), p + τ • b3 2 ∈ Metric.ball (pt3 x₀ (-L / 2)) r_g := by
    have hcont : Continuous (fun τ : ℝ => p + τ • b3 2) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact hcont.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds (by simpa using hp_mem))
  have hzero_iter : ∀ {f : R3 → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f →
      (∀ x ∈ Metric.ball (pt3 x₀ (-L / 2)) r_g, f x = 0) →
      iterDirDerivR 2 k f p = 0 := fun {f} hf h0 => by
    have h1 := iteratedDeriv_comp_line 2 k hf p 0
    simp only [zero_smul, add_zero] at h1
    rw [← h1]
    have hev : (fun τ : ℝ => f (p + τ • b3 2)) =ᶠ[𝓝 (0 : ℝ)] (0 : ℝ → ℝ) := by
      filter_upwards [hline_ev] with τ hτ
      exact h0 _ hτ
    have hz0 : ∀ n : ℕ, iteratedDeriv n (0 : ℝ → ℝ) = 0 := fun n => by
      induction n with
      | zero => simp [iteratedDeriv_zero]
      | succ n ih => rw [iteratedDeriv_succ, ih]; funext τ; exact deriv_const τ (0 : ℝ)
    rw [hev.iteratedDeriv_eq, hz0]; rfl
  have hadj02_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x => (A x).adjugate 0 2) := by
    have hfn : (fun x => (A x).adjugate 0 2) =
        fun x => A x 0 1 * A x 1 2 - A x 0 2 * A x 1 1 := funext fun x => by
      simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact ((hA 0 1).mul (hA 1 2)).sub ((hA 0 2).mul (hA 1 1))
  have hadj12_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x => (A x).adjugate 1 2) := by
    have hfn : (fun x => (A x).adjugate 1 2) =
        fun x => -(A x 0 0 * A x 1 2) + A x 0 2 * A x 1 0 := funext fun x => by
      simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact ((hA 0 0).mul (hA 1 2)).neg.add ((hA 0 2).mul (hA 1 0))
  have hadj22_sm : ContDiff ℝ (⊤ : ℕ∞) (fun x => (A x).adjugate 2 2 - 1) := by
    have hfn : (fun x => (A x).adjugate 2 2 - 1) =
        fun x => A x 0 0 * A x 1 1 - A x 0 1 * A x 1 0 - 1 := funext fun x => by
      simp [Matrix.adjugate_fin_three]
    rw [hfn]; exact (((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))).sub contDiff_const
  refine ⟨hzero_iter hadj02_sm fun x hx => ?_, hzero_iter hadj12_sm fun x hx => ?_,
    hzero_iter hadj22_sm fun x hx => ?_⟩
  · obtain ⟨h02, h12, _, _, _⟩ := hBNG x hx
    simp [Matrix.adjugate_fin_three, h02, h12]
  · obtain ⟨h02, h12, _, _, _⟩ := hBNG x hx
    simp [Matrix.adjugate_fin_three, h02, h12]
  · obtain ⟨_, _, _, _, hdet⟩ := hBNG x hx
    have hsym : A x 1 0 = A x 0 1 := elliptic_symm_loc hE x 0 1
    simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Matrix.cons_val, hsym]
    linarith [show A x 0 1 * A x 0 1 = A x 0 1 ^ 2 by ring]

/-- **Local-Patch Global Real-Analytic 3D Anisotropic Calderón Theorem (Boundary Normal Gauge,
Weak `H¹(Q_L)`):**
if smooth uniformly elliptic conductivities `A₁, A₂` are real-analytic on a preconnected open
domain `U ⊇ B((x₀, -L/2), r_g)`, lie in boundary-normal gauge on `B((x₀, -L/2), r_g)`, and agree
ONLY on local-patch weak `H¹(Q_L)` DtN pairings supported in the arbitrarily small open disk
`B(x₀, δ) × {-L/2}` (**all 5 other faces and exterior of `B(x₀, δ)` completely unmeasured, ZERO
known collar!**), then `A₁ x = A₂ x` globally for EVERY `x ∈ U`! -/
theorem local_patch_real_analytic_aniso_calderon_bdryNormal_3D_H1 {L c_min C_max r_g δ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g) (hδ : 0 < δ)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hA₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁ x i j) U)
    (hA₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂ x i j) U)
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁)
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂)
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc_min x₀ δ
      (fun i j => (hA₁_sm i j).continuous) (fun i j => (hA₂_sm i j).continuous) hE₁ hE₂) :
    ∀ x ∈ U, A₁ x = A₂ x := by
  set p₀ : R3 := pt3 x₀ (-L / 2)
  set δ' : ℝ := min δ (min (r_g / 2) (min ((L / 2 - |x₀ 0|) / 2) ((L / 2 - |x₀ 1|) / 2)))
  have hδ' : 0 < δ' := lt_min hδ (lt_min (by positivity) (lt_min (by linarith) (by linarith)))
  have hδ'_le : δ' ≤ δ := min_le_left _ _
  have hδ'_half : δ' ≤ r_g / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ'_rg : δ' < r_g := lt_of_le_of_lt hδ'_half (by linarith)
  have hx0δ' : |x₀ 0| + δ' < L / 2 := by
    have : δ' ≤ (L / 2 - |x₀ 0|) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hx1δ' : |x₀ 1| + δ' < L / 2 := by
    have : δ' ≤ (L / 2 - |x₀ 1|) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hdtn' := hasEqualWeakH1LocalPatchAnisoDtN_mono hL hc_min
    (Metric.ball_subset_ball hδ'_le) hdtn
  have hjet : ∀ n : ℕ, ∀ x' ∈ Metric.ball x₀ δ', ∀ i j : Fin 3,
      iterDirDerivR 2 n (fun x => A₁ x i j) (pt3 x' (-L / 2)) =
        iterDirDerivR 2 n (fun x => A₂ x i j) (pt3 x' (-L / 2)) := fun n =>
    local_patch_aniso_bdry_jet_determination_of_orderN_bng_3D_H1 hL hc_min hδ'
      hA₁_sm hA₂_sm hE₁ hE₂ hx0δ' hx1δ'
      (isOrderNBdryNormalGauge_of_isBdryNormalGauge hδ'_rg hA₁_sm hE₁ hBNG₁ (2 * n + 5))
      (isOrderNBdryNormalGauge_of_isBdryNormalGauge hδ'_rg hA₂_sm hE₂ hBNG₂ (2 * n + 5))
      hdtn' n le_rfl
  have hp0_mem : p₀ ∈ U := hball_sub (Metric.mem_ball_self hr_g)
  have hentry : ∀ (i j : Fin 3), ∀ x ∈ U, A₁ x i j = A₂ x i j := fun i j => by
    let D : R3 → ℝ := fun x => A₁ x i j - A₂ x i j
    have hD_an : AnalyticOnNhd ℝ D U := (hA₁_an i j).sub (hA₂_an i j)
    set R0 : ℝ := δ' / 2
    have hR0 : 0 < R0 := by positivity
    have hD_ev : D =ᶠ[𝓝 p₀] 0 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR0)] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hproj_lt : ‖proj2 z - x₀‖ < δ' := by
        have hsq : ‖proj2 z - x₀‖ ^ 2 ≤ ‖z - p₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_two, Fin.sum_univ_three, PiLp.sub_apply, proj2_apply_0,
            proj2_apply_1, p₀, pt3_apply_0, pt3_apply_1, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (z 2 - pt3 x₀ (-L / 2) 2)]
        have hle : ‖proj2 z - x₀‖ ≤ ‖z - p₀‖ := by
          nlinarith only [hsq, norm_nonneg (proj2 z - x₀), norm_nonneg (z - p₀)]
        dsimp only [R0] at hz; linarith
      have hτ_lt : |z 2 + L / 2| < R0 := by
        have hle := PiLp.norm_apply_le (z - p₀) 2
        simp only [PiLp.sub_apply, p₀, pt3_apply_2, Real.norm_eq_abs] at hle
        have hrew : z 2 - (-L / 2) = z 2 + L / 2 := by ring
        rw [hrew] at hle; linarith
      let q : R3 := pt3 (proj2 z) (-L / 2)
      let g : ℝ → ℝ := fun τ => D (q + τ • b3 2)
      have hline_an : ∀ τ : ℝ, AnalyticAt ℝ (fun t : ℝ => q + t • b3 2) τ := fun τ =>
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hg_an : AnalyticOnNhd ℝ g (Set.Ioo (-R0) R0) := fun τ hτ => by
        have hmem : q + τ • b3 2 ∈ Metric.ball p₀ r_g := by
          rw [Metric.mem_ball, dist_eq_norm]
          have h1 := norm_pt3_sub_le (proj2 z) x₀ (-L / 2) (-L / 2)
          rw [sub_self, abs_zero, add_zero] at h1
          have htri : ‖q + τ • b3 2 - p₀‖ ≤ ‖q - p₀‖ + ‖τ • b3 2‖ := by
            simpa [add_sub_right_comm] using norm_add_le (q - p₀) (τ • b3 2)
          have hτb : ‖τ • b3 2‖ = |τ| := by
            rw [norm_smul, Real.norm_eq_abs, b3.orthonormal.1 2, mul_one]
          rw [hτb] at htri
          have hτabs : |τ| < R0 := abs_lt.mpr hτ
          dsimp only [R0] at hτabs
          linarith
        exact AnalyticAt.comp (g := D) (f := fun t : ℝ => q + t • b3 2)
          (hD_an _ (hball_sub hmem)) (hline_an τ)
      have hg_all0 : ∀ n : ℕ, iteratedDeriv n g 0 = 0 := fun n => by
        have h1 := iteratedDeriv_comp_line 2 n (hA₁_sm i j) q 0
        have h2 := iteratedDeriv_comp_line 2 n (hA₂_sm i j) q 0
        simp only [zero_smul, add_zero] at h1 h2
        have hline_cd : ContDiff ℝ (⊤ : ℕ∞) (fun τ : ℝ => q + τ • b3 2) :=
          contDiff_const.add (contDiff_id.smul contDiff_const)
        have hpx_mem : proj2 z ∈ Metric.ball x₀ δ' := by
          rw [Metric.mem_ball, dist_eq_norm]; exact hproj_lt
        have hc1 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₁ (q + τ • b3 2) i j) :=
          (hA₁_sm i j).comp hline_cd
        have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun τ => A₂ (q + τ • b3 2) i j) :=
          (hA₂_sm i j).comp hline_cd
        change iteratedDeriv n (fun τ => A₁ (q + τ • b3 2) i j - A₂ (q + τ • b3 2) i j) 0 = 0
        rw [iteratedDeriv_fun_sub (hc1.contDiffAt.of_le (by simp))
            (hc2.contDiffAt.of_le (by simp)),
          h1, h2, hjet n (proj2 z) hpx_mem i j, sub_self]
      have hg_ev0 : g =ᶠ[𝓝 (0 : ℝ)] 0 :=
        analytic_eq_zero_of_all_iteratedDeriv_zero (hg_an 0 ⟨by linarith, hR0⟩) hg_all0
      have hg_zero_on := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo
        ⟨by linarith, hR0⟩ hg_ev0
      have hz_eq : q + (z 2 + L / 2) • b3 2 = z := by
        ext k
        fin_cases k <;> simp [q, pt3_apply_0, pt3_apply_1, pt3_apply_2, proj2_apply_0,
          proj2_apply_1, b3, EuclideanSpace.basisFun_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
        ring
      have hres := hg_zero_on (abs_lt.mp hτ_lt)
      dsimp only [g] at hres
      rwa [hz_eq] at hres
    intro x hx
    have h0 := hD_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hp0_mem hD_ev hx
    exact sub_eq_zero.mp h0
  intro x hx; ext i j; exact hentry i j x hx

/-- **Local-Patch Global Real-Analytic 3D Anisotropic Calderón Theorem Up to Boundary-Fixing
Diffeomorphism in Weak `H¹(Q_L)`:**
upgrades `local_patch_real_analytic_aniso_calderon_bdryNormal_3D_H1` via Tartar pushforward
invariance (`hasEqualWeakH1LocalPatchAnisoDtN_boxDiffeoPush`): if global `C^∞` boundary-fixing
box diffeomorphisms `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` put `A₁, A₂` into real-analytic boundary-normal
form on `U ⊇ B((x₀, -L/2), r_g)`, then local-patch weak `H¹` DtN equality on `B(x₀, δ) × {-L/2}`
forces `Φ₁_* A₁ = Φ₂_* A₂` globally on ALL of `U`! -/
theorem local_patch_real_analytic_aniso_calderon_up_to_diffeo_3D_H1
    {L c_min C_max r_g δ : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) (hr_g : 0 < r_g) (hδ : 0 < δ)
    {U : Set R3} (hU_conn : IsPreconnected U)
    {x₀ : R2} (hx0 : |x₀ 0| < L / 2) (hx1 : |x₀ 1| < L / 2)
    (hball_sub : Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U)
    {A₁ A₂ : AnisoMatR 3} {Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3}
    (hA₁_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hD₁ : IsGlobalBoxDiffeo L Φ₁ Ψ₁) (hD₂ : IsGlobalBoxDiffeo L Φ₂ Ψ₂)
    (hAtilde₁_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => boxDiffeoPush Φ₁ Ψ₁ A₁ x i j) U)
    (hAtilde₂_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => boxDiffeoPush Φ₂ Ψ₂ A₂ x i j) U)
    (hBNG₁ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) (boxDiffeoPush Φ₁ Ψ₁ A₁))
    (hBNG₂ : IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) (boxDiffeoPush Φ₂ Ψ₂ A₂))
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN hL hc_min x₀ δ
      (fun i j => (hA₁_sm i j).continuous) (fun i j => (hA₂_sm i j).continuous) hE₁ hE₂) :
    ∀ x ∈ U, boxDiffeoPush Φ₁ Ψ₁ A₁ x = boxDiffeoPush Φ₂ Ψ₂ A₂ x := by
  obtain ⟨c₁, C₁, hc₁, hEA1_1, hEB1_1⟩ := exists_isAnisoElliptic_boxDiffeoPush hc_min hD₁ hE₁
  obtain ⟨c₂, C₂, hc₂, hEA2_2, hEB2_2⟩ := exists_isAnisoElliptic_boxDiffeoPush hc_min hD₂ hE₂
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
  have hA₁_c : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j) := fun i j => (hA₁_sm i j).continuous
  have hA₂_c : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j) := fun i j => (hA₂_sm i j).continuous
  have hdtn1 := hasEqualWeakH1LocalPatchAnisoDtN_boxDiffeoPush hL hc' x₀ δ hD₁ hA₁_c hEA₁' hEB₁'
  have hdtn12 := hasEqualWeakH1LocalPatchAnisoDtN_const_indep hL hc_min hc' hEA₁' hEA₂' hdtn
  have hdtn2 := hasEqualWeakH1LocalPatchAnisoDtN_symm hL hc'
    (hasEqualWeakH1LocalPatchAnisoDtN_boxDiffeoPush hL hc' x₀ δ hD₂ hA₂_c hEA₂' hEB₂')
  have hdtn_push : HasEqualWeakH1LocalPatchAnisoDtN hL hc' x₀ δ
      (fun i j => (contDiff_boxDiffeoPush hD₁ hA₁_sm i j).continuous)
      (fun i j => (contDiff_boxDiffeoPush hD₂ hA₂_sm i j).continuous) hEB₁' hEB₂' :=
    hasEqualWeakH1LocalPatchAnisoDtN_trans hL hc'
      (hasEqualWeakH1LocalPatchAnisoDtN_trans hL hc' hdtn1 hdtn12) hdtn2
  exact local_patch_real_analytic_aniso_calderon_bdryNormal_3D_H1 hL hc' hr_g hδ hU_conn
    hx0 hx1 hball_sub (contDiff_boxDiffeoPush hD₁ hA₁_sm) (contDiff_boxDiffeoPush hD₂ hA₂_sm)
    hAtilde₁_an hAtilde₂_an hEB₁' hEB₂' hBNG₁ hBNG₂ hdtn_push

end LocalPatchRealAnalytic

/-! ## Section 5: Non-Vacuous Witnesses & Grand Synthesis Capstone -/

section WitnessesAndCapstone

/-- **Non-Vacuous Local-Patch Probe Witness:**
on the cube `Q_2` (`L = 2`) and the small disk `B(0, 1/4) × {-1}`, the concrete `C²` boundary
datum `roughWkbCosBdry 2 1 0 !₂[1, 0] (1/8)` satisfies `SupportedOnBottomPatch 2 0 (1/4)`
(vanishing on all 5 other faces and outside `B(0, 1/4)`) while attaining the strictly nonzero
value `(35 / 32)² = 1225 / 1024` at the disk center `(0, 0, -1)`! -/
theorem local_patch_probe_nonvacuous_witness :
    let g := roughWkbCosBdry 2 1 (0 : R2) !₂[1, 0] (1 / 8)
    ContDiff ℝ 2 g ∧
    SupportedOnBottomPatch 2 (0 : R2) (1 / 4) g ∧
    g (pt3 (0 : R2) (-1)) = 1225 / 1024 := by
  refine ⟨contDiff_roughWkbCosBdry 2 1 0 !₂[1, 0] (1 / 8), ?_, ?_⟩
  · have hsqrt2 : Real.sqrt 2 < 2 := by
      have hsq : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hsp : Real.sqrt 2 * (1 / 8 : ℝ) < (1 / 4 : ℝ) - ‖(0 : R2) - 0‖ := by
      rw [sub_self, norm_zero, sub_zero]; linarith
    simpa [show (2 : ℝ) / 2 = 1 by norm_num] using
      supportedOnBottomPatch_roughWkbCosBdry (L := 2) (δ := 1 / 4) (s := 1 / 8)
        (by norm_num) (by norm_num) (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 4))
        hsp (by norm_num) (by norm_num)
  · unfold roughWkbCosBdry roughTanBump roughNormCut polyMollifier1D
    simp only [pt3_apply_0, pt3_apply_1, pt3_apply_2, PiLp.zero_apply, sub_zero, zero_div,
      abs_zero, show (0 : ℝ) ≤ 1 by norm_num, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0),
      sub_zero, one_pow, mul_one, mul_zero, add_zero, Real.cos_zero]
    have harg : 2 * (-1 + (2 : ℝ) / 2) / 1 - 1 = -1 := by norm_num
    rw [harg, smoothstep7_eq_one_of_le_zero (by norm_num)]
    norm_num

/-- **Non-Vacuous Local-Patch Real-Analytic Global Uniqueness Witness:**
on `Q_2` (`L = 2`), any smooth uniformly elliptic real-analytic conductivity `A` on `U = Set.univ`
in boundary-normal gauge on `B((0, 0, -1), 1/2)` that has the same weak `H¹(Q_2)` DtN pairings
as `I₃` ONLY on the tiny bottom disk `B(0, 1/4) × {-1}` must satisfy `A x = 1` globally for
EVERY `x : R3` (including on all 5 unmeasured faces and the entire interior!). -/
theorem local_patch_real_analytic_identity_witness {c C : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hC1 : 1 ≤ C) {A : AnisoMatR 3}
    (hA_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hA_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A x i j) Set.univ)
    (hE : IsAnisoElliptic c C A)
    (hBNG : IsBdryNormalGauge (Metric.ball (pt3 (0 : R2) (-1)) (1 / 2)) A)
    (hI_E : IsAnisoElliptic c C (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (hdtn : HasEqualWeakH1LocalPatchAnisoDtN (L := 2) (by norm_num) hc (0 : R2) (1 / 4)
      (fun i j => (hA_sm i j).continuous)
      (fun i j => (continuous_const :
        Continuous (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j))) hE hI_E) :
    ∀ x : R3, A x = 1 := by
  have _ := hc1; have _ := hC1
  have hI_sm : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞)
      (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := fun _ _ => contDiff_const
  have hI_an : ∀ i j : Fin 3, AnalyticOnNhd ℝ
      (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) Set.univ := fun _ _ => analyticOnNhd_const
  have hI_BNG : IsBdryNormalGauge (Metric.ball (pt3 (0 : R2) (-1)) (1 / 2))
      (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun _ _ => by simp
  have hall := local_patch_real_analytic_aniso_calderon_bdryNormal_3D_H1
    (L := 2) (r_g := 1 / 2) (δ := 1 / 4) (by norm_num) hc (by norm_num) (by norm_num)
    isPreconnected_univ (x₀ := 0) (by norm_num) (by norm_num) (Set.subset_univ _)
    hA_sm hI_sm hA_an hI_an hE hI_E (by simpa [show -(2 : ℝ) / 2 = -1 by norm_num] using hBNG)
    (by simpa [show -(2 : ℝ) / 2 = -1 by norm_num] using hI_BNG) hdtn
  exact fun x => hall x (Set.mem_univ x)

/-- **Track F1 + F3 Grand Synthesis Capstone (`AH73`):**
bundles all four core results from measurements restricted ONLY to an arbitrarily small open
disk `B(x₀, δ) × {-L/2}` on a single face of `Q_L` (5 of 6 faces + disk exterior completely
unmeasured, zero known collar, zero boundary-normal gauge normalization):
1. Gauge-free boundary cofactor determination for continuous `C^α` anisotropic conductivities.
2. Gauge-free Lee–Uhlmann arbitrary-order (`∀ m ≤ N`) boundary jet determination up to a single
   global `C^∞` boundary-fixing box diffeomorphism `Φ_* A₁ ≡_N A₂`.
3. Global real-analytic 3D anisotropic Calderón uniqueness on ALL of `U ⊇ B(p₀, r_g)` (including
   all 5 unmeasured faces and the entire interior!).
4. Concrete non-vacuous bottom-patch probe witness and non-diagonal `z`-varying anisotropic
   conductivity witness (`tiltedVaryingCond`). -/
theorem local_data_gauge_free_aniso_jet_3D_capstone :
    (∀ {L c C α δ : ℝ} (hL : 0 < L) (hc : 0 < c), 0 < α → α ≤ 1 →
      ∀ {x₀ x' : R2}, x' ∈ Metric.ball x₀ δ → |x' 0| < L / 2 → |x' 1| < L / 2 →
      ∀ {A₁ A₂ : AnisoMatR 3}
        (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
        (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
        (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂),
      (∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x' (-L / 2)) α (fun x => A₁ x i j)) →
      (∀ i j : Fin 3, IsHolderAtOnBox L (pt3 x' (-L / 2)) α (fun x => A₂ x i j)) →
      HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ hA₁ hA₂ hE₁ hE₂ →
      bdryCofactor2 A₁ (pt3 x' (-L / 2)) = bdryCofactor2 A₂ (pt3 x' (-L / 2))) ∧
    (∀ {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c), 0 < δ →
      ∀ {x₀ : R2}, |x₀ 0| + δ < L / 2 → |x₀ 1| + δ < L / 2 →
      ∀ {A₁ A₂ : AnisoMatR 3}
        (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
        (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
        (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂),
      HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ (fun i j => (hA₁ i j).continuous)
        (fun i j => (hA₂ i j).continuous) hE₁ hE₂ → ∀ N : ℕ,
      ∃ Φ Ψ : R3 → R3, IsGlobalBoxDiffeo L Φ Ψ ∧
        ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
          iterDirDerivR 2 m (fun x => boxDiffeoPush Φ Ψ A₁ x i j) (pt3 x' (-L / 2)) =
            iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2))) ∧
    (∀ {L c C r_g δ : ℝ} (hL : 0 < L) (hc : 0 < c), 0 < r_g → 0 < δ →
      ∀ {U : Set R3}, IsPreconnected U →
      ∀ {x₀ : R2}, |x₀ 0| < L / 2 → |x₀ 1| < L / 2 →
      Metric.ball (pt3 x₀ (-L / 2)) r_g ⊆ U →
      ∀ {A₁ A₂ : AnisoMatR 3}
        (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
        (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j)),
      (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₁ x i j) U) →
      (∀ i j : Fin 3, AnalyticOnNhd ℝ (fun x => A₂ x i j) U) →
      ∀ (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂),
      IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₁ →
      IsBdryNormalGauge (Metric.ball (pt3 x₀ (-L / 2)) r_g) A₂ →
      HasEqualWeakH1LocalPatchAnisoDtN hL hc x₀ δ (fun i j => (hA₁ i j).continuous)
        (fun i j => (hA₂ i j).continuous) hE₁ hE₂ →
      ∀ x ∈ U, A₁ x = A₂ x) ∧
    (SupportedOnBottomPatch 2 (0 : R2) (1 / 4)
        (roughWkbCosBdry 2 1 (0 : R2) !₂[1, 0] (1 / 8)) ∧
      roughWkbCosBdry 2 1 (0 : R2) !₂[1, 0] (1 / 8) (pt3 (0 : R2) (-1)) = 1225 / 1024 ∧
      IsAnisoElliptic (1 / 8) 7 tiltedVaryingCond ∧
      tiltedVaryingCond (pt3 0 (-1)) 0 2 ≠ 0) :=
  ⟨fun hL hc hα0 hα1 _ _ hx' hx'0 hx'1 _ _ hA₁ hA₂ hE₁ hE₂ hhol₁ hhol₂ hdtn =>
    local_patch_gauge_free_aniso_bdry_cofactor_determination_3D_H1 hL hc hα0 hα1 hx' hx'0 hx'1
      hA₁ hA₂ hE₁ hE₂ hhol₁ hhol₂ hdtn,
   fun hL hc hδ _ hx0 hx1 _ _ hA₁ hA₂ hE₁ hE₂ hdtn N =>
    local_patch_gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1 hL hc hδ hx0 hx1
      hA₁ hA₂ hE₁ hE₂ hdtn N,
   fun hL hc hr_g hδ _ hU _ hx0 hx1 hball _ _ hA₁ hA₂ hAn₁ hAn₂ hE₁ hE₂ hB₁ hB₂ hdtn =>
    local_patch_real_analytic_aniso_calderon_bdryNormal_3D_H1 hL hc hr_g hδ hU hx0 hx1 hball
      hA₁ hA₂ hAn₁ hAn₂ hE₁ hE₂ hB₁ hB₂ hdtn,
   ⟨local_patch_probe_nonvacuous_witness.2.1, local_patch_probe_nonvacuous_witness.2.2,
    tiltedVaryingCond_witness.2.1, tiltedVaryingCond_witness.2.2.1⟩⟩

end WitnessesAndCapstone

end MathlibExt.Analysis.Scattering.LocalDataGaugeFreeAnisoJet3D
