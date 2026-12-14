module
public import P.M04735
public import P.M51302
public import P.M76334
import P.M00188

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {A : v746865} {d : v622112 A}

namespace w483996

theorem w732390 {L : Type} [w694147 L] {x : w560912 L} {R : ℝ} (h : w032032 x R) : x ≤ w560912.const R := by
  intro a
  rw [w560912.w683294]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem w901276 {L : Type} [w694147 L] {x : w560912 L} {R : ℝ} (h : w032032 x R) : w560912.const (-R) ≤ x := by
  intro a
  rw [w560912.w683294]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem w577488 (y : A.M.F) (c : ℝ) : d.D (y.v933416 c) = d.D y := by
  simp only [v622112.D, w560912.w328518]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => d.deg (y.step a)) c]

theorem w905795 (hA : d.w339979 2000) {y : A.M.F} {R B δ : ℝ} (hy : IsRat d y R B) (hδ : 0 < δ) :
    ∃ y', A.w152852 y' ∧ w510657 y' δ (R + 2 * δ) ∧ d.D y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.v463997| ≤ 2 * δ ∧
      y.v933416 (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : v296260 (A.M.Sub Unit) = 1 := w280452 A
  obtain ⟨θ, hθ, hD⟩ := d.w277124 hy.fin hδ
  have hdist : dist ((y.v189190 δ θ hδ).v933416 (-θ)) y ≤ 2 * δ := by
    have h1 := w560912.w287306 hm (y.v189190 δ θ hδ) (-θ)
    have h2 := w560912.w756577 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.v189190 δ θ hδ).v933416 (-θ)) (y.v189190 δ θ hδ) y
    rw [dist_comm (y.v189190 δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.v189190 δ θ hδ).v933416 (-θ), (hy.fin.v189190 θ hδ).v933416 _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [w560912.w328518, w560912.w722726, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [w560912.w328518, w560912.w722726, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : A.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' : δ * ⌈-(R + 2 * δ) / δ⌉ < δ * (-(R + 2 * δ) / δ + 1) := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      linarith [hθ.2]
    · simp only [w560912.w328518, w560912.w722726, sub_neg_eq_add, add_sub_cancel_right]
      apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      linarith [hθ.1]
  · rw [w577488]; exact hD.trans hy.ht
  · exact ((w080701.w473092 hm _ hy.mean).2).trans hdist
  · intro a
    simp only [w560912.w328518, w560912.w722726, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' : δ * ⌈a / δ⌉ < δ * (a / δ + 1) := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    linarith [hθ.2]
  · intro a
    simp only [w560912.w328518, w560912.w722726, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    linarith [hθ.1]

theorem w873406 {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (w221876 : 0 ≤ R) (w887233 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have w309076 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans w221876 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num


theorem w246126 {S δ ρ B B' L Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (w401770 : 0 < ρ) (w753317 : ρ ≤ 2 * S)
    (hB0 : 0 ≤ B) (w632791 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (w262360 : 0 ≤ L) (hL : L ≤ 3 * Real.log S)
    (hΛ : S ^ 10 ≤ Λ) : (B + B' + 2000 * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w604852 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have w911673 : ρ * L ≤ 2 * S * (3 * S) := mul_le_mul w753317 (hL.trans (by linarith)) w262360 (by positivity)
  have w962639 : S ≤ S ^ 2 := by nlinarith
  have hN : B + B' + 2000 * ρ * L ≤ 13000 * S ^ 2 := by nlinarith
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
  have a1 : 32 * ρ * (B + B' + 2000 * ρ * L) ≤ 32 * (2 * S) * (13000 * S ^ 2) :=
    mul_le_mul (by linarith) hN (by positivity) (by positivity)
  have a3 : 832000 * S ^ 3 ≤ S ^ 7 := by
    calc 832000 * S ^ 3 ≤ S ^ 4 * S ^ 3 := mul_le_mul_of_nonneg_right (by norm_num at h4; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have w560602 : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  nlinarith

end w483996

open w483996 in
set_option maxHeartbeats 400000 in
theorem w453803 (hA : d.w339979 2000) (ω : v052466) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      w038385 (R' + δ) w y ∧
      ω.w953472 δ fun P => dist (A.w420401 P w) (A.w420401 P y ⊞₂ A.w420401 P z) ≤ δ ∧
        dist y z ≤ dist (A.w420401 P y) (A.w420401 P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : v296260 (A.M.Sub Unit) = 1 := w280452 A
  have w221876 : 0 ≤ R := hy.range.v827238 hm
  have w887233 : 0 ≤ R' := hz.range.v827238 hm
  have hB0 : 0 ≤ B := (d.w285291 hy.fin).trans hy.ht
  have w632791 : 0 ≤ B' := (d.w285291 hz.fin).trans hz.ht
  obtain ⟨w653026, w753317, w463900⟩ := w873406 hS hδ hδ₁ w221876 w887233 hR hR'
  have w579870 : 0 < δ / 40 := by positivity
  obtain ⟨y', w971534, my, w157196, w738747, w445233, ly, uy⟩ := w905795 hA hy w579870
  obtain ⟨z', w001209, w646542, w094225, w833574, w337609, w652651, w986091⟩ := w905795 hA hz w579870
  have w944736 := le_max_left R R'
  have w660781 := le_max_right R R'
  generalize w782590 : max R R' + 2 * (δ / 40) = ρ at w653026 w753317 w463900
  have w803402 : w510657 y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have w126343 : w510657 z' (δ / 40) ρ := ⟨w646542.1, top_le_iff.1 (w646542.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => w646542.2.2 a (by linarith)⟩
  have hyr : w032032 y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : w032032 z' (R' + 2 * (δ / 40)) := ⟨w646542.2.1, w646542.2.2⟩
  have w672488 : δ / 40 ≤ ρ := by linarith
  have w083854 : 0 < ρ := lt_of_lt_of_le w579870 w672488
  have w046396 := hA.box y' z' (δ / 40) ρ w579870 w672488 w971534 w001209 w803402 w126343
  have hsum := d.w729384 w579870 w971534 w001209 w803402 w126343
  have w009632 : ∀ P : Nat.Primes, 0 ≤ A.v345744 P y' z' := fun P => v746865.w643934 P y' z'
  have w011886 : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have w351687 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.v345744 ℓ y' z' :=
    tsum_nonneg fun ℓ => mul_nonneg (w011886 ℓ) (w009632 ℓ)
  have hD0 := d.w285291 (w971534.box w001209)
  have key : d.D (y' ⊞₂ z') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.v345744 ℓ y' z' ≤
      B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    unfold v622112.w354763 at w046396; linarith
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w262360 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ w579870]; linarith)
  have w275444 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left w463900 w083854.le).trans (mul_le_mul_of_nonneg_right w653026 (by positivity))
  have w850081 : (y ⊞₂ z).v463997 = 0 := by rw [w560912.w115079, hy.mean, hz.mean]; ring
  have w917417 : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := w903466.w933315 y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').w219048 (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((w080701.w473092 hm (y' ⊞₂ z') w850081).1).trans w917417
  have w380046 : |(y' ⊞₂ z').v463997| ≤ 4 * (δ / 40) := by
    rw [w560912.w115079]; have := abs_add_le y'.v463997 z'.v463997; linarith
  have w888608 : z' ≤ w560912.const (R' + 2 * (δ / 40)) := w732390 hzr
  have w771916 : w560912.const (-(R' + 2 * (δ / 40))) ≤ z' := w901276 hzr
  have w829029 : (y' ⊞₂ z').w219048 = (y' ⊞₂ z').v933416 (-(y' ⊞₂ z').v463997) := rfl
  have w960052 := abs_le.1 w380046
  have hlo : y.v933416 (-(R' + δ)) ≤ (y' ⊞₂ z').w219048 := by
    rw [w829029]; intro a
    have h1 : y'.v933416 (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← w560912.w618397]; exact w560912.w570544 le_rfl w771916
    have e1 := h1 (a + (y' ⊞₂ z').v463997)
    have e2 := ly (a + (y' ⊞₂ z').v463997 + (R' + 2 * (δ / 40)))
    simp only [w560912.w328518, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').v463997 + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ y'.step (a + (y' ⊞₂ z').v463997 + (R' + 2 * (δ / 40))) := e2
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').v463997) := e1
  have hhi : (y' ⊞₂ z').w219048 ≤ y.v933416 (R' + δ) := by
    rw [w829029]; intro a
    have h1 : y' ⊞₂ z' ≤ y'.v933416 (R' + 2 * (δ / 40)) := by
      rw [← w560912.w618397]; exact w560912.w570544 le_rfl w888608
    have e1 := h1 (a + (y' ⊞₂ z').v463997)
    have e2 := uy (a + (y' ⊞₂ z').v463997 - (R' + 2 * (δ / 40)))
    simp only [w560912.w328518, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').v463997)
        ≤ y'.step (a + (y' ⊞₂ z').v463997 - (R' + 2 * (δ / 40))) := e1
      _ ≤ y.step (a + (y' ⊞₂ z').v463997 - (R' + 2 * (δ / 40))) := e2
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').w219048, ?_, by linarith, fun a => ⟨?_, ?_⟩, ?_⟩
  · refine (IsRat.w219048 hA (w971534.box w001209) (hyr.box hzr)).mono ?_ ?_
    · linarith
    · nlinarith
  · have h := hlo a
    simp only [w560912.w328518, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [w560912.w328518] at h
    exact h
  have w541066 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  have w209319 : ∑ P ∈ ω.S, A.v345744 P y' z' * Real.log P ≤ B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    have hs : Summable fun P : Nat.Primes => A.v345744 P y' z' * Real.log P :=
      hsum.congr fun P => mul_comm _ _
    calc ∑ P ∈ ω.S, A.v345744 P y' z' * Real.log P ≤ ∑' P : Nat.Primes, A.v345744 P y' z' * Real.log P :=
          hs.sum_le_tsum ω.S fun P _ => mul_nonneg (w009632 P) (w011886 P)
      _ = ∑' ℓ : Nat.Primes, Real.log ℓ * A.v345744 ℓ y' z' := tsum_congr fun P => mul_comm _ _
      _ ≤ _ := by linarith
  have w062960 := ω.w965994 (fun P => A.v345744 P y' z') w009632 w541066 w209319
  have hε := w246126 hS hδ w083854 w753317 hB0 w632791 hB hB' w262360 w463900 hΛ
  refine v052466.w953472.mono ω w062960 hε fun P _ hP => ?_
  have hP' : A.v345744 P y' z' < δ ^ 2 / (32 * ρ) := hP
  have hb := d.w462413 w579870 w971534 w001209 w803402 w126343 P
  have hfK : 8 * ρ * A.v345744 P y' z' < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have w932241 : dist (A.w420401 P y') (A.w420401 P y) ≤ 2 * (δ / 40) := (w586893 P y' y).trans w738747
  have w505982 : dist (A.w420401 P z') (A.w420401 P z) ≤ 2 * (δ / 40) := (w586893 P z' z).trans w833574
  constructor
  · have h1 : dist (A.w420401 P (y' ⊞₂ z').w219048) (A.w420401 P (y' ⊞₂ z')) ≤ 8 * (δ / 40) := by
      refine (w586893 P _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').w219048 (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (A.w420401 P (y' ⊞₂ z')) (A.w420401 P y' ⊞₂ A.w420401 P z') < δ / 2 := by
      have hsq : dist (A.w420401 P (y' ⊞₂ z')) (A.w420401 P y' ⊞₂ A.w420401 P z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb.1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := w903466.w933315 (A.w420401 P y') (A.w420401 P z') (A.w420401 P y) (A.w420401 P z)
    have := dist_triangle4 (A.w420401 P (y' ⊞₂ z').w219048) (A.w420401 P (y' ⊞₂ z')) (A.w420401 P y' ⊞₂ A.w420401 P z')
      (A.w420401 P y ⊞₂ A.w420401 P z)
    linarith
  · have e1 := w903466.v758105 y' z'
    have e2 := w903466.v758105 (A.w420401 P y') (A.w420401 P z')
    rw [v746865.w466093, v746865.w466093] at e2
    have hD := dist_nonneg (x := A.w420401 P y') (y := A.w420401 P z')
    have hsq : dist y' z' ^ 2 < (dist (A.w420401 P y') (A.w420401 P z') + δ / 2) ^ 2 := by
      nlinarith [hb.2]
    have hle : dist y' z' < dist (A.w420401 P y') (A.w420401 P z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (A.w420401 P y') (A.w420401 P y) (A.w420401 P z) (A.w420401 P z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have w915672 := dist_comm (A.w420401 P z) (A.w420401 P z')
    linarith

end w883580
