module

public import P.M47837
public import P.M67200
public import P.M74262
public import P.M76341
public import P.M86677
public import P.M78089
public import P.M31527
public import P.M87874

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w904492

theorem w081803 {R : Type} [CommRing R] {M : w322504.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    w322504.w553964 (A ⊓ B.v663963 t) = w322504.w553964 A - w322504.w553964 (A.map t) + w322504.w553964 (A.map t ⊓ B) := by
  have h1 := w322504.w361357 t (A ⊓ B.v663963 t)
  have h2 := w322504.w361357 t A
  rw [v747052.Sub.w394889] at h1
  have h3 : A ⊓ B.v663963 t ⊓ v747052.Sub.v663963 t ⊥ = A ⊓ v747052.Sub.v663963 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (v747052.Sub.v698166 t bot_le)]
  rw [h3] at h1
  linarith

theorem w796054 {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M) (h : 𝔟.w015542) (p : K × K) :
    (w040767.w644337 𝔟 h).v892529 p = w560912.v777704 (𝔟.v892529 p) := by
  apply w560912.ext
  funext a
  simp only [w569116.v892529, w023178.w120855, w560912.w340612, w040767.w644337]
  split_ifs <;> simp [w657597.w166962]

theorem w553190 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {𝔟 : w657597 M} (h : 𝔟.w015542)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : w327685 z R) :
    𝔟.w625229 g z R ≤ w530770 (w560912.v777704 (𝔟.v892529 (-g 0 1, g 0 0))) z := by
  have hb := (w072233 hg (w040767.w644337 𝔟 h) z R hz).2
  rw [w796054, w044525] at hb
  have hc : (w040767.w644337 𝔟 h).w625229 g z R = 𝔟.w625229 g z R := by
    unfold w569116.w625229
    have hae : (fun a : ℝ => ((w040767.w644337 𝔟 h).step a).w625229 g z R - if a < 0 then z.v463997 else 0)
        =ᵐ[MeasureTheory.volume] (Set.Ioc (0 : ℝ) 1).indicator fun _ => 𝔟.w625229 g z R := by
      have h0 : ∀ᵐ a : ℝ ∂MeasureTheory.volume, a ≠ 0 :=
        MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
      filter_upwards [h0] with a ha
      simp only [w040767.w644337, Set.indicator, Set.mem_Ioc]
      rcases lt_or_gt_of_ne ha with ha | ha
      · simp only [ha.le, ha, if_true, not_lt.2 ha.le, false_and, if_false]
        rw [w043232.w968896 hg hz, w560912.w259590]; ring
      · by_cases h1 : a ≤ 1
        · simp [not_le.2 ha, not_lt.2 ha.le, h1, ha]
        · simp only [not_le.2 ha, not_lt.2 ha.le, h1, if_false, and_false, sub_zero]
          rw [w043232.w968896 hg hz, w925553.w510089]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
    simp
  linarith [hc ▸ hb]

def w978651 (u : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * w741098 !![(1 : ℤ), u; 0, 1] e

theorem w562468 {K : Type} [Field K] (c : K) (q e : ℕ) :
    w194193 !![1, -c; 0, 1] q e = trunc K q e * w741098 !![1, c; 0, 1] e := by
  unfold w194193
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [← w582074]
  have : (!![1, c; 0, 1] * !![1, -c; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, w593872]

theorem w147417 {K : Type} [Field K] (u : ℤ) (q e : ℕ) :
    w837720 K (w978651 u q e) = trunc K q e * w741098 !![1, (u : K); 0, 1] e := by
  unfold w978651 w837720
  rw [show (Int.cast : ℤ → K) = ⇑(Int.castRingHom K) from rfl, Matrix.map_mul, w902598]
  congr 1
  · ext i j; simp [trunc]
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem w970031 (u : ℤ) (q e : ℕ) : w194193 (w320320 u) q e = w837720 ℚ (w978651 u q e) := by
  rw [w147417, w320320, w562468]

theorem w233088 (P : Nat.Primes) (u : ℤ) (q e : ℕ) :
    w194193 (w004295 (w155892 P (u : ZMod P))) q e = w837720 (w637941 P) (w978651 u q e) := by
  have hk : w392221 P (u : ZMod P) = (u : w637941 P) := by
    unfold w392221
    rw [ZMod.natCast_val, ZMod.cast_intCast (dvd_refl _)]
  rw [w147417, ← hk, w155892, w004295, OnePoint.elim_some, w562468]

theorem w973589 (P : Nat.Primes) (v : ZMod P) : w110438 (w004295 (w155892 P v)) = (w392221 P v, 1) := by
  simp [w110438, w155892, w004295]

theorem w733569 {K : Type} [Field K] {M : w322504.{0} K} (𝔟 : w657597 M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (w194193 g q e) ≤ 𝔟.w324956 g q := by
  have hF : IsUnit (w741098 g e).det := isUnit_iff_ne_zero.2 (w879700 hg e)
  have h1 : (w741098 g e)⁻¹ * w741098 g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : w741098 g e * (w741098 g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold w194193
  rw [← v747052.Sub.v708928, v747052.Sub.w922803 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).v663963 (w741098 g e)).map (trunc K q e)) e

end w883580
