module

public import P.M69642
public import P.M50779
public import P.M15486
import P.M07929
import P.M33949
import P.M38654

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

theorem w438137 {K : Type} [Field K] {M : w322504.{0} K} {y : M.F} {R : ℕ} :
    w510657 y 1 R ↔ w904492.w327685 y R := by
  simp only [w510657, w904492.w327685, div_one, one_mul]
  refine and_congr_right fun h => and_congr_right fun _ =>
    ⟨fun h' => h' _ (by linarith), fun h' a ha => ?_⟩
  have h1 : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h a, eq_bot_iff, ← h']
  exact y.anti (by exact_mod_cast h1)
theorem w510657.box {L : Type} [w694147 L] {y z : w560912 L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : w510657 y δ R)
    (hz : w510657 z δ R') : w510657 (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp only [w510657.w074669 hδ hy hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [eq_top_iff, w560912.w823686]
    refine le_iInf₂ fun c hc => le_iSup_of_le (-R) ?_
    simp only [hy.2.1, top_inf_eq]
    exact hz.2.1.symm.trans_le (z.anti (by linarith [Set.mem_Iio.1 hc]))
  · obtain ⟨c, hc, hca⟩ := exists_between ha
    rw [w560912.w823686, eq_bot_iff]
    refine (iInf₂_le c hca).trans (iSup_le fun b => ?_)
    rcases lt_or_ge R b with h | h
    · simp [hy.2.2 b h]
    · simp [hz.2.2 (c - b) (by linarith)]
theorem w510657.w823686 {L : Type} [w694147 L] {y z : w560912 L} {δ R : ℝ} (hδ : 0 < δ) (hy : w510657 y δ R)
    (hz : w510657 z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) *
          δ) := by
  rw [w510657.w074669 hδ hy hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]; rfl
theorem w510657.w266065 {L : Type} [w694147 L] {y : w560912 L} {δ R : ℝ} (hδ : 0 < δ) (hy : w510657 y δ
    R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  refine (congrArg _ (funext fun a => congrArg χ (hy.v200390 a))).trans
    (w449887 hδ (fun i : ℤ => χ (y.step (i * δ))) _ fun i hi => ?_)
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hi
  rcases hi with hi | hi
  · have : (i : ℝ) ≤ -r := by exact_mod_cast hi
    rw [eq_top_iff.2 (hy.2.1.symm.trans_le (y.anti (by nlinarith))), h₁]
  · have : (r : ℝ) < i := by exact_mod_cast hi
    rw [hy.2.2 _ (by nlinarith), h₀]

namespace v746865
variable {A : v746865} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem w643934 (y z : A.M.F) : 0 ≤ A.v345744 ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

private def w170336 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.w199037 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.w199037 ℓ (y.step a ⊓
      z.step (c - a)))

private theorem w844219 (y z : A.M.F) : A.v345744 ℓ y z = ∫ c, (w170336 ℓ y z c).toReal := rfl

private theorem w531769 {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : w170336 ℓ y' z' c = w170336 ℓ y z (θ c) := by
  simp only [w170336, hy, hz, h, w560912.w181919 θ hφ hy hz h]
  exact w413131 (fun S => (A.pl ℓ).T.rel _ S)
    (fun b => A.w199037 ℓ (y.step b ⊓ z.step (θ c - b))) hφ

private theorem w602675 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R) :
    A.v345744 ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).v777704 ℓ).toReal := by
  have hY := hy.w616492 hδ le_rfl
  have w512847 := hz.w616492 hδ le_rfl
  refine (congrArg _ (funext fun c => congrArg ENNReal.toReal ?_)).trans
    (w449887 hδ (fun i => ((w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step
        (j * δ)) i).v777704 ℓ).toReal) _ fun i hi => ?_)
  · rw [w510657.w074669 hδ hy hz, w882117.v777704, w084239]
    refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ =>
        (j : ℝ) * δ)
      (le_of_eq ?_)) (le_iInf fun s => (A.pl ℓ).T.w895721 _ (Finset.sup_le fun a _ => ?_))
    · rw [Finset.sup_image, w645236]; simp only [Function.comp_def, hz.w789773 hδ c]
    · refine ((A.w199037 ℓ).mono (w510657.w316778 hδ hy c a)).trans ?_
      rw [hz.w789773 hδ c, w569206]
      exact (v631890.w235135 (w103253 hY.1) (w103253 w512847.1).anti ⌈c / δ⌉ ⌈a / δ⌉).2 ℓ
  rw [Finset.mem_Ioc, not_and_or] at hi
  rw [w882117.v777704, w084239, (A.pl ℓ).T.w644840, ENNReal.toReal_zero]
  rcases hi with hi | hi
  · have hz' : z.step ((i - -(⌊R / δ⌋₊ : ℤ) : ℤ) * δ) = ⊤ :=
      eq_top_iff.2 (w512847.2.symm.trans_le (w512847.1.anti (by omega)))
    rw [w645236]
    refine ((A.w199037 ℓ).mono le_top).trans (le_of_eq_of_le ?_ (Finset.le_sup (Finset.mem_Icc.2
        ⟨le_rfl, by omega⟩)))
    simp only [hY.2, hz', inf_idem]
  · rw [v631890.w641582 w512847.1 (by omega), w422231]
    exact bot_le

private theorem w692678 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R) (i : ℤ) :
    (w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).v777704 ℓ = (A.pl
        ℓ).T.rel (A.w199037 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => A.w199037 ℓ (y.step (j * δ) ⊓ z.step ((i -
          j : ℤ) * δ))) := by
  rw [w882117.v777704, w084239, w645236, w510657.w823686 hδ hy hz] <;> rfl

theorem w195639 (y z : A.M.F) (c c' : ℝ) : A.v345744 ℓ (y.v933416 c) (z.v933416 c') = A.v345744 ℓ y
    z := by
  simp_rw [w844219, w531769 ℓ (OrderIso.subRight (c + c')) (OrderIso.subRight c).surjective
      (w560912.w328518 y c)
    (w560912.w328518 z c') fun x a => show x - a - c' = x - (c + c') - (a - c) by ring]
  exact integral_sub_right_eq_self (fun x => (w170336 ℓ y z x).toReal) (c + c')

theorem w094154 (ξ : ℝ≥0) (y z : A.M.F) : A.v345744 ℓ (ξ • y) (ξ • z) = ξ * A.v345744 ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [w560912.v050755, w560912.w276333, ← w560912.v974325, w602675 ℓ one_pos w510657.v665726
      w510657.v665726]
  have w474137 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  simp_rw [w844219, w531769 ℓ (OrderIso.divRight₀ (ξ : ℝ) w474137) (OrderIso.divRight₀ (ξ : ℝ)
      w474137).surjective
    (w560912.w927538 hξ y) (w560912.w927538 hξ z) fun x a => sub_div x a (ξ : ℝ)]
  refine (Measure.integral_comp_div (fun x => (w170336 ℓ y z x).toReal) ξ).trans ?_
  rw [abs_of_pos w474137, smul_eq_mul]

theorem w844771 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R) :
    A.v345744 ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((A.pl ℓ).T.rel (A.w199037 ℓ ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.w199037 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  simp only [w602675 ℓ hδ hy hz, w692678 ℓ hδ hy hz]
end v746865

namespace v622112
variable {A : v746865} (d : v622112 A) {y z : A.M.F} {δ R : ℝ}
include d
open v746865

private theorem w516065 (δ R : ℝ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (i : ℤ) :
    (w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).w767388 :=
  w432028 d (fun j => ⟨w971534.2 _, w001209.2 _⟩) i

private theorem w845449 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz :
    w510657 z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.v345744 ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ∑' ℓ, w ℓ * ((w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).v777704
          ℓ).toReal) := by
  convert (hasSum_sum (s := Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊)) fun i _ =>
    ((w516065 d δ R w971534 w001209 i).fin.v261534 hw).hasSum).mul_left δ using 1
  funext ℓ
  simp only [w602675 ℓ hδ hy hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w320968 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) 
    (hz : w510657 z δ R) (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.w199037 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.w199037 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ := by
  rw [← w692678 ℓ hδ hy hz]
  exact (w516065 d _ _ w971534 w001209 i).fin.v254817 ℓ

theorem w729384 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) 
    (hz : w510657 z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.v345744 ℓ y z := by
  exact (w845449 d hδ w971534 w001209 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem v908000 (hδ : 0 < δ) (hR : δ ≤ R) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz :
    w510657 z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c *
        Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.v968609 S → A.v968609 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.w640768 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.v345744 ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨q, hq, hq'⟩ := w619842 ((one_le_div hδ).2 hR)
  have hY := hy.w616492 hδ le_rfl
  have w512847 := hz.w616492 hδ le_rfl
  have key := w806752 d hY.1 w512847.1 hq (hY.2.trans w512847.2.symm) (fun j => ⟨w971534.2 _, w001209.2 _⟩)
      χ h₀ hw hχ
  have h2 : 24 * (R / δ) * Real.log (2 * (R / δ)) * (δ * e) = 24 * R * Real.log (2 * R / δ) * e :=
      by
    rw [← mul_div_assoc]; field_simp
  simp only [v631890.conv] at key
  simp only [w510657.w823686 hδ hy hz, (w845449 d hδ w971534 w001209 hy hz hw).tsum_eq]
  linarith [mul_le_mul_of_nonneg_left key hδ.le, mul_le_mul_of_nonneg_right hq' (mul_nonneg hδ.le
      he)]

end v622112
end w357961
