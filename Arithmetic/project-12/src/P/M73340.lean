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
  refine and_congr_right fun h => and_congr_right fun _ => ⟨fun h' => h' _ (lt_add_one _), fun h' a ha => ?_⟩
  have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact le_bot_iff.1 ((h a).le.trans ((y.anti (by exact_mod_cast this)).trans h'.le))
theorem w510657.box {L : Type} [w694147 L] {y z : w560912 L} {δ R R' : ℝ} (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R') :
    w510657 (y ⊞₂ z) δ (R + R') := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy.w074669 hδ hz, hy.w074669 hδ hz, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [w560912.w823686]
    refine top_le_iff.1 (le_iInf₂ fun c hc => le_iSup_of_le (-R) (le_inf hy.2.1.ge (hz.2.1.ge.trans (z.anti ?_))))
    linarith [Set.mem_Iio.1 hc]
  · obtain ⟨c, h₁, h₂⟩ := exists_between ha
    rw [w560912.w823686]
    refine le_bot_iff.1 (iInf₂_le_of_le c h₂ (iSup_le fun b => ?_))
    rcases lt_or_ge R b with h | h
    · exact inf_le_of_left_le (hy.2.2 b h).le
    · exact inf_le_of_right_le (hz.2.2 _ (by linarith)).le
theorem w510657.w823686 {L : Type} [w694147 L] {y z : w560912 L} {δ R : ℝ} (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (i : ℤ) : (y ⊞₂ z).step (i * δ) =
      (Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j => y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ) := by
  rw [hy.w074669 hδ hz, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast, v631890.conv]
theorem w510657.w266065 {L : Type} [w694147 L] {y : w560912 L} {δ R : ℝ} (hδ : 0 < δ) (hy : w510657 y δ R) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {r : ℕ} (hr : R ≤ r * δ) :
    ∫ a, χ (y.step a) = δ * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, χ (y.step (i * δ)) := by
  obtain ⟨hY, htop⟩ := hy.w616492 hδ (Nat.floor_le_of_le ((div_le_iff₀ hδ).2 hr))
  rw [← w449887 hδ (fun i => χ (y.step (i * δ))) _ fun i hi => ?_]
  · simp only [← hy.v200390]
  · rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
    · rw [top_le_iff.1 (htop.ge.trans (hY.anti (not_lt.1 h))), h₁]
    · rw [hY.bot i (not_le.1 h), h₀]

namespace v746865
variable {A : v746865} (ℓ : Nat.Primes) {y z : A.M.F} {δ R : ℝ}
theorem w643934 (y z : A.M.F) : 0 ≤ A.v345744 ℓ y z := integral_nonneg fun _ => ENNReal.toReal_nonneg

private def w170336 (y z : A.M.F) (c : ℝ) : ℝ≥0∞ :=
  ⨅ s : Finset ℝ, (A.pl ℓ).T.rel (A.w199037 ℓ ((y ⊞₂ z).step c)) (s.sup fun a => A.w199037 ℓ (y.step a ⊓ z.step (c - a)))

private theorem w844219 (y z : A.M.F) : A.v345744 ℓ y z = ∫ c, (w170336 ℓ y z c).toReal := rfl

private theorem w531769 {y' z' : A.M.F} {φ ψ : ℝ → ℝ} (θ : ℝ ≃o ℝ) (hφ : Function.Surjective φ)
    (hy : ∀ a, y'.step a = y.step (φ a)) (hz : ∀ b, z'.step b = z.step (ψ b))
    (h : ∀ c a, ψ (c - a) = θ c - φ a) (c : ℝ) : w170336 ℓ y' z' c = w170336 ℓ y z (θ c) := by
  simp only [w170336, w560912.w181919 θ hφ hy hz h, hy, hz, h]
  exact w413131 _ (fun a => A.w199037 ℓ (y.step a ⊓ z.step (θ c - a))) hφ

private theorem w516417 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R) (c : ℝ) : w170336 ℓ y z c =
    (w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) ⌈c / δ⌉).v777704 ℓ := by
  classical
  rw [w170336, w882117.v777704, w084239, ← hy.w074669 hδ hz]
  refine le_antisymm (iInf_le_of_le ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).image fun j : ℤ => j * δ) ?_)
    (le_iInf fun s => (A.pl ℓ).T.w895721 _ (Finset.sup_le fun a _ => ?_))
  · simp only [w645236, Finset.sup_image, Function.comp_def, hz.w789773 hδ, le_refl]
  · refine ((A.w199037 ℓ).mono (hy.w316778 hδ c a)).trans ?_
    rw [hz.w789773 hδ, w569206]
    exact (v631890.w235135 (w103253 (hy.w616492 hδ le_rfl).1) (w103253 (hz.w616492 hδ le_rfl).1).anti _ _).2 ℓ

private theorem w602675 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R) :
    A.v345744 ℓ y z = δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊),
      ((w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).v777704 ℓ).toReal := by
  obtain ⟨hY, hy'⟩ := hy.w616492 hδ le_rfl
  obtain ⟨w512847, hz'⟩ := hz.w616492 hδ le_rfl
  simp only [w844219, w516417 ℓ hδ hy hz]
  refine w449887 hδ (fun i => ((w839409 _ _ _ i).v777704 ℓ).toReal) _ fun i hi => ?_
  refine (congrArg _ ((A.pl ℓ).T.w644840 ?_)).trans ENNReal.toReal_zero
  rcases not_and_or.1 (mt Finset.mem_Ioc.2 hi) with h | h
  · refine le_trans ?_ ((v631890.w235135 (w103253 hY) (w103253 w512847).anti i (-⌊R / δ⌋₊)).2 ℓ)
    exact le_inf ((A.w199037 ℓ).mono (le_top.trans hy'.ge))
      ((A.w199037 ℓ).mono (le_top.trans (hz'.ge.trans (w512847.anti (by omega)))))
  · rw [w084239, v631890.w641582 w512847 (not_le.1 h), w422231]
    exact bot_le

private theorem w692678 (hδ : 0 < δ) (hy : w510657 y δ R) (hz : w510657 z δ R) (i : ℤ) :
    (w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).v777704 ℓ =
      (A.pl ℓ).T.rel (A.w199037 ℓ ((y ⊞₂ z).step (i * δ))) ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.w199037 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) := by
  rw [w882117.v777704, w084239, w645236, hy.w823686 hδ hz, v631890.conv]

theorem w195639 (y z : A.M.F) (c c' : ℝ) : A.v345744 ℓ (y.v933416 c) (z.v933416 c') = A.v345744 ℓ y z := by
  have h := w531769 ℓ (y := y) (z := z) (OrderIso.subRight (c + c')) (Equiv.subRight c).surjective
    (y.w328518 c) (z.w328518 c') fun a b => by simp; ring
  simp only [w844219, h]
  exact integral_sub_right_eq_self (fun a => (w170336 ℓ y z a).toReal) (c + c')

theorem w094154 (ξ : ℝ≥0) (y z : A.M.F) : A.v345744 ℓ (ξ • y) (ξ • z) = ξ * A.v345744 ℓ y z := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [w903466.zero_smul', w903466.zero_smul', w602675 ℓ one_pos w510657.v665726 w510657.v665726]
    simp
  have hpos : (0 : ℝ) < ξ := NNReal.coe_pos.2 hξ.pos
  have h := w531769 ℓ (y := y) (z := z) (OrderIso.divRight₀ (ξ : ℝ) hpos)
    (OrderIso.divRight₀ (ξ : ℝ) hpos).surjective (w560912.w927538 hξ y) (w560912.w927538 hξ z) fun a b => sub_div a b _
  simp only [w844219, h]
  exact (Measure.integral_comp_div (fun a => (w170336 ℓ y z a).toReal) ξ).trans (by rw [abs_of_pos hpos, smul_eq_mul])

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

private theorem w516065 (w971534 : A.w152852 y) (w001209 : A.w152852 z) (i : ℤ) :
    (w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).w767388 :=
  w432028 d (fun _ => ⟨w971534.2 _, w001209.2 _⟩) i

private theorem w845449 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R)
    {w : Nat.Primes → ℝ} {c : ℝ} (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.v345744 ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((w839409 ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).v777704 ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((d.w516065 w971534 w001209 i).fin.v261534 hw).hasSum).mul_left δ).congr_fun
    fun ℓ => ?_
  rw [w602675 ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

theorem w320968 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (ℓ : Nat.Primes) (i : ℤ) : (A.pl ℓ).T.rel (A.w199037 ℓ ((y ⊞₂ z).step (i * δ)))
      ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
        A.w199037 ℓ (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ))) ≠ ∞ :=
  w692678 ℓ hδ hy hz i ▸ (d.w516065 w971534 w001209 i).fin.v254817 ℓ
theorem w729384 (hδ : 0 < δ) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.v345744 ℓ y z :=
  (d.w845449 hδ w971534 w001209 hy hz (c := 1) fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]).summable

theorem v908000 (hδ : 0 < δ) (hR : δ ≤ R) (w971534 : A.w152852 y) (w001209 : A.w152852 z) (hy : w510657 y δ R) (hz : w510657 z δ R)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (w : Nat.Primes → ℝ) (c : ℝ) (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ)
    (e : ℝ) (he : 0 ≤ e) (hχ : ∀ S S', A.v968609 S → A.v968609 S' →
      χ S + χ S' + ∑' ℓ, w ℓ * A.w640768 ℓ S S' - e ≤ χ (S ⊔ S') + χ (S ⊓ S')) :
    δ * ∑ i ∈ Finset.Ioc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊, (χ (y.step (i * δ)) + χ (z.step (i * δ))) +
        ∑' ℓ, w ℓ * A.v345744 ℓ y z - 24 * R * Real.log (2 * R / δ) * e ≤
      δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), χ ((y ⊞₂ z).step (i * δ)) := by
  obtain ⟨hY, hy'⟩ := hy.w616492 hδ le_rfl
  obtain ⟨w512847, hz'⟩ := hz.w616492 hδ le_rfl
  obtain ⟨q, hq, w725415⟩ := w619842 ((one_le_div hδ).2 hR)
  have w325299 := w806752 d hY w512847 hq (hy'.trans hz'.symm) (fun _ => ⟨w971534.2 _, w001209.2 _⟩) χ h₀ hw hχ
  have w575453 : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have := mul_le_mul_of_nonneg_left w325299 hδ.le
  simp only [(d.w845449 hδ w971534 w001209 hy hz hw).tsum_eq, hy.w823686 hδ hz]
  simp only [v631890.conv, mul_sub, mul_add] at this
  linarith

end v622112
end w357961
