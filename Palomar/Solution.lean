/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import GaugeFreeAnisoBdryJet3D

/-!
# Solution: Gauge-Free Lee–Uhlmann Arbitrary-Order Boundary Jet Determination and Real-Analyticity of the Nonlinear Weak `H¹(Q_L)` 3D Anisotropic DtN Map
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace GaugeFreeAnisoBdryJet3DChallenge
open MeasureTheory Filter Topology Metric Set Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
def pt3 (y : R2) (z : ℝ) : R3 := y 0 • b3 0 + y 1 • b3 1 + z • b3 2
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

/-- Uniform symmetry and ellipticity `c_min |v|² ≤ vᵀ A(x) v ≤ C_max |v|²`. -/
def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ (x : Rd d), (A x).IsSymm ∧ ∀ (v : Fin d → ℝ),
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsMeasurableAnisoElliptic (L c_min C_max : ℝ) (A : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => A x i j) (μBox3 L)) ∧
  (∀ᵐ x ∂(μBox3 L), (A x).IsSymm ∧
    ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
      dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))

/-- Essentially bounded symmetric measurable matrix perturbation on `Q_L`. -/
def IsBddSymmPert (L M : ℝ) (H : AnisoMatR 3) : Prop :=
  (∀ i j : Fin 3, AEStronglyMeasurable (fun x => H x i j) (μBox3 L)) ∧
  ∀ᵐ x ∂(μBox3 L), (H x).IsSymm ∧ ∀ i j : Fin 3, |H x i j| ≤ M

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

/-- Weak conormal `H¹(Q_L)` DtN equality (`Λ_{A₁} = Λ_{A₂}`) on all `C²` boundary data. -/
def HasEqualWeakH1AnisoDtN (L : ℝ) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

open Classical in
/-- Total weak `H¹(Q_L)` DtN pairing `⟨Λ_A G, H⟩`: equals `∫_{Q_L} (∇U)ᵀ A (∇H) dx` for the unique
weak `A`-harmonic Dirichlet lift `U ∈ G + H¹₀(Q_L)` whenever a unique lift exists, and `0` else. -/
noncomputable def weakDtNVal (L : ℝ) (A : AnisoMatR 3) (G H : H1Ambient L) : ℝ :=
  if h : ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G ∈ H10Box3 L then
    h1AnisoBilin L A h.choose H
  else 0

open Classical in
/-- Canonical `H¹(Q_L)` jet representative of a `C¹` function `u : R3 → ℝ`. -/
noncomputable def embJet (L : ℝ) (u : R3 → ℝ) : H1Ambient L :=
  if h : ∃ G : H1Ambient L, IsH1Jet L u G then h.choose else 0

/-- Matrix representation of a linear map `ℝ³ →L[ℝ] ℝ³` in the standard basis. -/
noncomputable def clmToMat (L : R3 →L[ℝ] R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => L (EuclideanSpace.single j 1) i

/-- Pointwise Tartar conductivity pushforward `|det J|⁻¹ · (J A Jᵀ)`. -/
noncomputable def pushforwardMatAt (J A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |J.det|⁻¹ • (J * A * Jᵀ)

/-- Tartar pushforward `(Φ_* A)(y) = |det DΦ(Ψ y)|⁻¹ DΦ(Ψ y) A(Ψ y) DΦ(Ψ y)ᵀ`. -/
noncomputable def boxDiffeoPush (Φ Ψ : R3 → R3) (A : AnisoMatR 3) (y : R3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  pushforwardMatAt (clmToMat (fderiv ℝ Φ (Ψ y))) (A (Ψ y))

/-- Iterated directional derivative `∂_{x_i}^n F` along the `i`-th standard basis vector. -/
noncomputable def iterDirDerivR (i : Fin 3) : ℕ → (R3 → ℝ) → (R3 → ℝ)
  | 0, F => F
  | n + 1, F => fun x => fderiv ℝ (iterDirDerivR i n F) x (b3 i)

/-- Global `C^∞` diffeomorphism `(Φ, Ψ)` of `ℝ³` preserving `Q_L`, fixing all six faces of `∂Q_L`
pointwise, with strictly positive Jacobian determinant everywhere and equal to `id` off a ball. -/
def IsGlobalBoxDiffeo (L : ℝ) (Φ Ψ : R3 → R3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) Φ ∧
  ContDiff ℝ (⊤ : ℕ∞) Ψ ∧
  (∀ x, Ψ (Φ x) = x) ∧
  (∀ x, Φ (Ψ x) = x) ∧
  (∀ x, Φ x ∈ boxSetND b3 L ↔ x ∈ boxSetND b3 L) ∧
  (∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    Φ (boxPoint b3 j (L / 2) y) = boxPoint b3 j (L / 2) y ∧
    Φ (boxPoint b3 j (-L / 2) y) = boxPoint b3 j (-L / 2) y) ∧
  (∀ x, 0 < (fderiv ℝ Φ x).det) ∧
  (∃ R : ℝ, ∀ x, x ∉ Metric.closedBall (0 : R3) R → Φ x = x)

/-- Order-`N` boundary-normal gauge on `B(x₀, δ) × {-L/2}`: the adjugate metric `g = A.adjugate`
satisfies `∂_z^k g₀₂ = ∂_z^k g₁₂ = ∂_z^k (g₂₂ - 1) = 0` for all `0 ≤ k ≤ N`. -/
def IsOrderNBdryNormalGauge (L : ℝ) (x₀ : R2) (δ : ℝ) (N : ℕ) (A : AnisoMatR 3) : Prop :=
  ∀ x' ∈ Metric.ball x₀ δ, ∀ k ≤ N,
    iterDirDerivR 2 k (fun x => (A x).adjugate 0 2) (pt3 x' (-L / 2)) = 0 ∧
    iterDirDerivR 2 k (fun x => (A x).adjugate 1 2) (pt3 x' (-L / 2)) = 0 ∧
    iterDirDerivR 2 k (fun x => (A x).adjugate 2 2 - 1) (pt3 x' (-L / 2)) = 0

/-- Concrete constant tilted anisotropic matrix with `A₀₂ = A₁₂ = 1 ≠ 0` and `det A_T = 2 ≠ 1`. -/
def tiltedMat : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 1; 0, 1, 1; 1, 1, 3]

/-- Concrete smooth `z`-varying tilted conductivity violating boundary-normal gauge at both
order `0` and order `1` on `{x₂ = -1}`. -/
noncomputable def tiltedVaryingCond (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  tiltedMat + (Real.sin (x 2) / 16) • !![0, 0, 1; 0, 0, 0; 1, 0, 0]


section Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma embJet_eq_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    embJet L u = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 := by
  have hex : ∃ G : H1Ambient L, IsH1Jet L u G := ⟨_, isH1Jet_embH1 hL hu⟩
  unfold embJet
  rw [dif_pos hex]
  exact eq_embH1_of_isH1Jet hL hu hex.choose_spec

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      exact ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨_, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => ?_⟩
    exact hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma weakDtNVal_eq_dtnPairing {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c C A)
    (G' H' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    weakDtNVal L A G'.1 H'.1 =
      MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing L A G' H' := by
  let u := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas
    hL hc hE G'
  let G0 : H1Ambient L := G'.1
  let u0 : H1Ambient L := u.1
  have hu_spec : IsWeakH1AnisoHarmonic L A u0 ∧ u0 - G0 ∈ H10Box3 L :=
    ⟨(isWeakHarmonic_iff hL A u0).mpr ⟨u.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic
          hL hc hE G'⟩,
      (mem_H10Box3_iff hL _).mpr ⟨(u - G').2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem
          hL hc hE G'⟩⟩
  have hex : ∃! U : H1Ambient L, IsWeakH1AnisoHarmonic L A U ∧ U - G0 ∈ H10Box3 L := by
    refine ⟨u0, hu_spec, ?_⟩
    rintro V ⟨hV_harm, hV_sub⟩
    obtain ⟨hV_mem, hV_h⟩ := (isWeakHarmonic_iff hL A V).mp hV_harm
    obtain ⟨_, hV_0⟩ := (mem_H10Box3_iff hL _).mp hV_sub
    exact congrArg Subtype.val
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique
        hL hc hE hV_0 hV_h)
  change weakDtNVal L A G0 H'.1 = _
  unfold weakDtNVal
  rw [dif_pos hex]
  have hch : hex.choose = u0 := (hex.choose_spec.2 u0 hu_spec).symm
  rw [hch]
  rw [MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing_eq hL hc hE G' H']
  rfl

private lemma weakDtNVal_eventuallyEq_dtnPairing {L c C M : ℝ} (hL : 0 < L) (hc : 0 < c)
    {A₀ H : AnisoMatR 3} (hE : IsMeasurableAnisoElliptic L c C A₀) (hH : IsBddSymmPert L M H)
    (G' H' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) :
    (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G'.1 H'.1) =ᶠ[𝓝 0]
      (fun t : ℝ =>
        MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing L
          (fun x => A₀ x + t • H x) G' H') := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, 6 * M * |t| < c := by
    have hcont : Continuous fun t : ℝ => 6 * M * |t| := by fun_prop
    exact hcont.continuousAt.eventually_lt_const (by simpa using hc)
  filter_upwards [hev] with t ht
  exact weakDtNVal_eq_dtnPairing hL (by positivity : 0 < c / 2)
    (MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.isMeasurableAnisoElliptic_add_smul
      hE hH ht.le) G' H'

private lemma hasEqualWeakH1AnisoDtN_toExt {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) :
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN
      hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ := by
  intro g h hg hh
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
    hL hc_min hA₁_cont hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
    hL hc_min hA₂_cont hE₂ G
  have hU₁ : IsWeakH1AnisoHarmonic L A₁ U₁.1 :=
    (isWeakHarmonic_iff hL A₁ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic
        hL hc_min hA₁_cont hE₁ G⟩
  have hU₂ : IsWeakH1AnisoHarmonic L A₂ U₂.1 :=
    (isWeakHarmonic_iff hL A₂ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic
        hL hc_min hA₂_cont hE₂ G⟩
  have hsub₁ : U₁.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem
        hL hc_min hA₁_cont hE₁ G⟩
  have hsub₂ : U₂.1 - G.1 ∈ H10Box3 L :=
    (mem_H10Box3_iff hL _).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem
        hL hc_min hA₂_cont hE₂ G⟩
  exact hdtn g h hg hh G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    hU₁ hsub₁ hU₂ hsub₂

private lemma hasEqualWeakH1AnisoDtN_ofExt {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hdtn : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.HasEqualWeakH1AnisoDtN
      hL hc_min hA₁_cont hA₂_cont hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN L A₁ A₂ := by
  intro g h hg hh G H U₁ U₂ hG hH hU₁ hsub₁ hU₂ hsub₂
  have hGeq : G = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g
      (hg.of_le (by norm_num))).1 := eq_embH1_of_isH1Jet hL (hg.of_le (by norm_num)) hG
  have hHeq : H = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h
      (hh.of_le (by norm_num))).1 := eq_embH1_of_isH1Jet hL (hh.of_le (by norm_num)) hH
  subst hGeq; subst hHeq
  obtain ⟨hU₁_mem, hU₁_harm⟩ := (isWeakHarmonic_iff hL A₁ U₁).mp hU₁
  obtain ⟨hU₂_mem, hU₂_harm⟩ := (isWeakHarmonic_iff hL A₂ U₂).mp hU₂
  obtain ⟨_, hsub₁_0⟩ := (mem_H10Box3_iff hL _).mp hsub₁
  obtain ⟨_, hsub₂_0⟩ := (mem_H10Box3_iff hL _).mp hsub₂
  have hu1 : (⟨U₁, hU₁_mem⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
        hL hc_min hA₁_cont hE₁
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique
      hL hc_min hA₁_cont hE₁ hsub₁_0 hU₁_harm
  have hu2 : (⟨U₂, hU₂_mem⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
        hL hc_min hA₂_cont hE₂
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))) :=
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_unique
      hL hc_min hA₂_cont hE₂ hsub₂_0 hU₂_harm
  have h1 : U₁ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
      hL hc_min hA₁_cont hE₁
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num)))).1 :=
    congrArg Subtype.val hu1
  have h2 : U₂ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift
      hL hc_min hA₂_cont hE₂
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num)))).1 :=
    congrArg Subtype.val hu2
  rw [h1, h2]
  exact hdtn g h hg hh

private lemma iterDirDerivR_eq_ext (i : Fin 3) (n : ℕ) (F : R3 → ℝ) :
    iterDirDerivR i n F =
      MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.iterDirDerivR i n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    simp only [iterDirDerivR,
      MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D.iterDirDerivR, ih]

private lemma isGlobalBoxDiffeo_ofExt {L : ℝ} {Φ Ψ : R3 → R3}
    (h : MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.IsGlobalBoxDiffeo L Φ Ψ) :
    IsGlobalBoxDiffeo L Φ Ψ :=
  ⟨h.smooth, h.smooth_inv, h.left_inv, h.right_inv, h.mem_iff, h.fix_bdry, h.det_pos, h.eq_id_off⟩

private lemma isOrderNBdryNormalGauge_ofExt {L δ : ℝ} {x₀ : R2} {N : ℕ} {A : AnisoMatR 3}
    (h : MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.IsOrderNBdryNormalGauge
      L x₀ δ N A) :
    IsOrderNBdryNormalGauge L x₀ δ N A := fun x' hx' k hk => by
  simpa only [iterDirDerivR_eq_ext] using h x' hx' k hk

end Bridge

theorem analyticAt_and_concavity_weakDtN {L c_min C_max M : ℝ} (hL : 0 < L)
    (hc : 0 < c_min) {A₀ H : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A₀) (hM : 0 ≤ M)
    (hH : IsBddSymmPert L M H) {G K : H1Ambient L}
    (hG : G ∈ H1Box3 L) (hK : K ∈ H1Box3 L) :
    AnalyticAt ℝ (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G K) 0 ∧
    iteratedDeriv 2 (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G G) 0 ≤ 0 ∧
    (iteratedDeriv 2 (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G G) 0 = 0 ↔
      ∀ U : H1Ambient L, IsWeakH1AnisoHarmonic L A₀ U → U - G ∈ H10Box3 L →
        ∀ E ∈ H10Box3 L, h1AnisoBilin L H U E = 0) := by
  let G' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :=
    ⟨G, (mem_H1Box3_iff L G).mp hG⟩
  let K' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :=
    ⟨K, (mem_H1Box3_iff L K).mp hK⟩
  have hevGK := weakDtNVal_eventuallyEq_dtnPairing hL hc hE hH G' K'
  have hevGG := weakDtNVal_eventuallyEq_dtnPairing hL hc hE hH G' G'
  have han : AnalyticAt ℝ (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G K) 0 :=
    (MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.analyticAt_dtnPairing
      hL hc hE hM hH G' K').congr hevGK.symm
  have hd2 : iteratedDeriv 2 (fun t : ℝ => weakDtNVal L (fun x => A₀ x + t • H x) G G) 0 =
      iteratedDeriv 2 (fun t : ℝ =>
        MathlibExt.Analysis.Scattering.SmoothAnisotropicFrechetAndGaugeBdry3D.dtnPairing L
          (fun x => A₀ x + t • H x) G' G') 0 :=
    Filter.EventuallyEq.iteratedDeriv_eq 2 hevGG
  refine ⟨han, ?_, ?_⟩
  · rw [hd2]
    exact MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.secondDeriv_dtnPairing_diag_nonpos
      hL hc hE hM hH G'
  · rw [hd2,
      MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.secondDeriv_dtnPairing_diag_eq_zero_iff
        hL hc hE hM hH G']
    constructor
    · intro hall U hU_harm hU_sub E hE0
      obtain ⟨hU_mem, hU_h⟩ := (isWeakHarmonic_iff hL A₀ U).mp hU_harm
      obtain ⟨_, hU_0⟩ := (mem_H10Box3_iff hL _).mp hU_sub
      have hU_eq : U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas
          hL hc hE G').1 :=
        congrArg Subtype.val
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_unique
            hL hc hE hU_0 hU_h)
      obtain ⟨hE1, hE0'⟩ := (mem_H10Box3_iff hL E).mp hE0
      rw [hU_eq]
      exact hall ⟨E, hE1⟩ hE0'
    · intro hall e he
      let u := MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas
        hL hc hE G'
      let G0 : H1Ambient L := G'.1
      let u0 : H1Ambient L := u.1
      have hu_harm : IsWeakH1AnisoHarmonic L A₀ u0 :=
        (isWeakHarmonic_iff hL A₀ u0).mpr ⟨u.2,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_harmonic
            hL hc hE G'⟩
      have hu_sub : u0 - G0 ∈ H10Box3 L :=
        (mem_H10Box3_iff hL _).mpr ⟨(u - G').2,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D.weakAnisoDirichletLiftMeas_sub_mem
            hL hc hE G'⟩
      exact hall u0 hu_harm hu_sub e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)

theorem exists_orderN_bdryNormal_diffeo_3D {L c C δ : ℝ} (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A x i j))
    (hE : IsAnisoElliptic c C A) (N : ℕ) :
    ∃ Φ Ψ : R3 → R3,
      IsGlobalBoxDiffeo L Φ Ψ ∧
      IsOrderNBdryNormalGauge L x₀ δ N (boxDiffeoPush Φ Ψ A) ∧
      ∀ x' ∈ Metric.ball x₀ δ, ∀ k ≤ N,
        iterDirDerivR 2 k (fun x => boxDiffeoPush Φ Ψ A x 0 2) (pt3 x' (-L / 2)) = 0 ∧
        iterDirDerivR 2 k (fun x => boxDiffeoPush Φ Ψ A x 1 2) (pt3 x' (-L / 2)) = 0 ∧
        iterDirDerivR 2 k (fun x => boxDiffeoPush Φ Ψ A x 0 0 * boxDiffeoPush Φ Ψ A x 1 1 -
          boxDiffeoPush Φ Ψ A x 0 1 ^ 2 - 1) (pt3 x' (-L / 2)) = 0 := by
  obtain ⟨Φ, Ψ, hD, hBNG⟩ :=
    MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.exists_orderN_bdryNormal_diffeo_3D
      hL hc hδ hx0 hx1 hA hE N
  obtain ⟨_, _, _, _, hE_push⟩ :=
    MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.exists_isAnisoElliptic_boxDiffeoPush
      hc hD hE
  have hent :=
    MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.isOrderNBdryNormalGauge_entries
      (MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.contDiff_boxDiffeoPush hD hA)
      hE_push hBNG
  refine ⟨Φ, Ψ, isGlobalBoxDiffeo_ofExt hD, isOrderNBdryNormalGauge_ofExt hBNG, fun x' hx' k hk => ?_⟩
  have h := hent x' hx' k hk
  simp only [iterDirDerivR_eq_ext]
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

theorem gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) (N : ℕ) :
    ∃ Φ₁ Ψ₁ Φ₂ Ψ₂ : R3 → R3,
      IsGlobalBoxDiffeo L Φ₁ Ψ₁ ∧ IsGlobalBoxDiffeo L Φ₂ Ψ₂ ∧
      IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) (boxDiffeoPush Φ₁ Ψ₁ A₁) ∧
      IsOrderNBdryNormalGauge L x₀ δ (2 * N + 5) (boxDiffeoPush Φ₂ Ψ₂ A₂) ∧
      ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
        iterDirDerivR 2 m (fun x => boxDiffeoPush Φ₁ Ψ₁ A₁ x i j) (pt3 x' (-L / 2)) =
          iterDirDerivR 2 m (fun x => boxDiffeoPush Φ₂ Ψ₂ A₂ x i j) (pt3 x' (-L / 2)) := by
  obtain ⟨Φ₁, Ψ₁, Φ₂, Ψ₂, hD₁, hD₂, hBNG₁, hBNG₂, hjet⟩ :=
    MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.gauge_free_lee_uhlmann_bdry_jet_determination_3D_H1
      hL hc hδ hx0 hx1 hA₁ hA₂ hE₁ hE₂
      (hasEqualWeakH1AnisoDtN_toExt hL hc (fun i j => (hA₁ i j).continuous)
        (fun i j => (hA₂ i j).continuous) hE₁ hE₂ hdtn) N
  refine ⟨Φ₁, Ψ₁, Φ₂, Ψ₂, isGlobalBoxDiffeo_ofExt hD₁, isGlobalBoxDiffeo_ofExt hD₂,
    isOrderNBdryNormalGauge_ofExt hBNG₁, isOrderNBdryNormalGauge_ofExt hBNG₂,
    fun m hm x' hx' i j => ?_⟩
  simp only [iterDirDerivR_eq_ext]
  exact hjet m hm x' hx' i j

theorem gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1 {L c C δ : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hδ : 0 < δ)
    {x₀ : R2} (hx0 : |x₀ 0| + δ < L / 2) (hx1 : |x₀ 1| + δ < L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₁ x i j))
    (hA₂ : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c C A₁) (hE₂ : IsAnisoElliptic c C A₂)
    (hdtn : HasEqualWeakH1AnisoDtN L A₁ A₂) (N : ℕ) :
    ∃ Φ Ψ : R3 → R3,
      IsGlobalBoxDiffeo L Φ Ψ ∧
      ∀ m ≤ N, ∀ x' ∈ Metric.ball x₀ δ, ∀ i j : Fin 3,
        iterDirDerivR 2 m (fun x => boxDiffeoPush Φ Ψ A₁ x i j) (pt3 x' (-L / 2)) =
          iterDirDerivR 2 m (fun x => A₂ x i j) (pt3 x' (-L / 2)) := by
  obtain ⟨Φ, Ψ, hD, hjet⟩ :=
    MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.gauge_free_lee_uhlmann_rel_diffeo_jet_3D_H1
      hL hc hδ hx0 hx1 hA₁ hA₂ hE₁ hE₂
      (hasEqualWeakH1AnisoDtN_toExt hL hc (fun i j => (hA₁ i j).continuous)
        (fun i j => (hA₂ i j).continuous) hE₁ hE₂ hdtn) N
  refine ⟨Φ, Ψ, isGlobalBoxDiffeo_ofExt hD, fun m hm x' hx' i j => ?_⟩
  simp only [iterDirDerivR_eq_ext]
  exact hjet m hm x' hx' i j

theorem tiltedVaryingCond_witness :
    (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x => tiltedVaryingCond x i j)) ∧
    IsAnisoElliptic (1 / 8) 7 tiltedVaryingCond ∧
    tiltedVaryingCond (pt3 0 (-1)) 0 2 ≠ 0 ∧
    tiltedVaryingCond (pt3 0 (-1)) 1 2 ≠ 0 ∧
    tiltedVaryingCond (pt3 0 (-1)) 0 0 * tiltedVaryingCond (pt3 0 (-1)) 1 1 -
      tiltedVaryingCond (pt3 0 (-1)) 0 1 ^ 2 ≠ 1 ∧
    iterDirDerivR 2 1 (fun x => tiltedVaryingCond x 0 2) (pt3 0 (-1)) ≠ 0 ∧
    (∀ N : ℕ, ∃ (c' C' : ℝ) (_ : 0 < c') (Φ Ψ : R3 → R3),
      IsGlobalBoxDiffeo 2 Φ Ψ ∧
      IsAnisoElliptic c' C' (boxDiffeoPush Φ Ψ tiltedVaryingCond) ∧
      IsAnisoElliptic c' C' tiltedVaryingCond ∧
      IsOrderNBdryNormalGauge 2 0 (1 / 2) N (boxDiffeoPush Φ Ψ tiltedVaryingCond) ∧
      HasEqualWeakH1AnisoDtN 2 (boxDiffeoPush Φ Ψ tiltedVaryingCond) tiltedVaryingCond ∧
      boxDiffeoPush Φ Ψ tiltedVaryingCond (pt3 0 (-1)) ≠ tiltedVaryingCond (pt3 0 (-1))) := by
  obtain ⟨hsm, hE, h02, h12, hdet, hd02, hcomp⟩ :=
    MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.tiltedVaryingCond_witness
  refine ⟨hsm, hE, h02, h12, hdet, ?_, fun N => ?_⟩
  · rw [iterDirDerivR_eq_ext]; exact hd02
  · obtain ⟨c', C', hc', Φ, Ψ, hD, hE1, hE2, hBNG, hdtn, hne⟩ := hcomp N
    exact ⟨c', C', hc', Φ, Ψ, isGlobalBoxDiffeo_ofExt hD, hE1, hE2,
      isOrderNBdryNormalGauge_ofExt hBNG,
      hasEqualWeakH1AnisoDtN_ofExt (by norm_num : (0 : ℝ) < 2) hc'
        (fun i j => (MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.contDiff_boxDiffeoPush
          hD hsm i j).continuous)
        (fun i j => (hsm i j).continuous) hE1 hE2 hdtn, hne⟩

theorem secondDeriv_weakDtN_strict_neg_witness :
    let A₀ : AnisoMatR 3 := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let H : AnisoMatR 3 := fun x => (x 0) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let G : H1Ambient 2 := embJet 2 (fun x => x 0)
    IsMeasurableAnisoElliptic 2 1 1 A₀ ∧
    IsBddSymmPert 2 1 H ∧
    AnalyticAt ℝ (fun t : ℝ => weakDtNVal 2 (fun x => A₀ x + t • H x) G G) 0 ∧
    iteratedDeriv 2 (fun t : ℝ => weakDtNVal 2 (fun x => A₀ x + t • H x) G G) 0 < 0 := by
  intro A₀ H G
  have hL : (0 : ℝ) < 2 := by norm_num
  have hg : ContDiff ℝ 1 (fun x : R3 => x 0) :=
    (MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.contDiff_coord3 0).of_le le_top
  obtain ⟨hE0, hH, han, hneg⟩ :=
    MathlibExt.Analysis.Scattering.GaugeFreeAnisoBdryJetAndAnalyticDtN3D.secondDeriv_dtnPairing_strict_neg_witness
  have hev := weakDtNVal_eventuallyEq_dtnPairing hL zero_lt_one hE0 hH
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 2 hL (fun x => x 0) hg)
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 2 hL (fun x => x 0) hg)
  have hG : G = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 2 hL (fun x => x 0) hg).1 :=
    embJet_eq_embH1 hL hg
  rw [hG]
  refine ⟨hE0, hH, han.congr hev.symm, ?_⟩
  rw [Filter.EventuallyEq.iteratedDeriv_eq 2 hev]
  exact hneg

end GaugeFreeAnisoBdryJet3DChallenge
end
