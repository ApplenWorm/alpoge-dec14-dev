module
public import P.M33057
public import P.M51302
public import P.M76334
public import P.M34081
import P.M88122
import P.M00188

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086.w514036

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w483996

theorem w577488 (w : w178017 L) (y : w.W.M.F) (c : ℝ) : w.v319926 (y.v933416 c) = w.v319926 y := by
  simp only [Ext.v319926, w560912.w328518]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => w.w445346 (y.step a)) c]

theorem w905795 (w : w178017 L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.w152852 y' ∧ w510657 y' δ (R + 2 * δ) ∧ w.v319926 y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.v463997| ≤ 2 * δ ∧
      y.v933416 (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : v296260 (w.W.M.Sub Unit) = 1 := w596072 w
  obtain ⟨θ, hθ, hD⟩ := Ext.w277124 (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.v189190 δ θ hδ).v933416 (-θ)) y ≤ 2 * δ := by
    have h1 := w560912.w287306 hm (y.v189190 δ θ hδ) (-θ)
    have h2 := w560912.w756577 (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.v189190 δ θ hδ).v933416 (-θ)) (y.v189190 δ θ hδ) y
    rw [dist_comm (y.v189190 δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.v189190 δ θ hδ).v933416 (-θ), w251824 w (Ext.w717532 (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [w560912.w328518, w560912.w722726, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [w560912.w328518, w560912.w722726, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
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

theorem w436478 {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (w401770 : 0 < ρ)
    (w753317 : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (w632791 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (w262360 : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (w579870 : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have w437587 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have w604852 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have w549761 : c * ρ ≤ S * (2 * S) := mul_le_mul hc w753317 w401770.le hS0.le
  have w283654 : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    mul_le_mul w549761 (hL.trans (by linarith)) w262360 (by positivity)
  have w962639 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have w727708 : S * (2 * S) * (3 * S) = 6 * S ^ 3 := by ring
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have w595136 : 0 ≤ B + B' + c * ρ * L := by positivity
  have w490760 : d * (B + B' + c * ρ * L) ≤ S * (8 * S ^ 3) := mul_le_mul hd hN w595136 hS0.le
  have w312176 : 0 ≤ d * (B + B' + c * ρ * L) := mul_nonneg w579870 w595136
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    mul_le_mul (by linarith) w490760 w312176 (by positivity)
  have h2 : (100 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := mul_le_mul_of_nonneg_right (by norm_num at h2; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have w560602 : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  have w531508 : 32 * (2 * S) * (S * (8 * S ^ 3)) = 512 * S ^ 5 := by ring
  have w142267 : d * (B + B' + c * ρ * L) * (32 * ρ) = 32 * ρ * (d * (B + B' + c * ρ * L)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end w483996

open w483996 in
set_option maxHeartbeats 400000 in
theorem w453803 (w : w178017 L) (ω : v052466) (hω : w.w231743 ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.w809109 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.w809109 * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      w038385 (R' + δ) v y ∧
      ω.w953472 δ fun P => dist (w.v040221 P v) (w.v040221 P y ⊞₂ w.v040221 P z) ≤ δ ∧
        dist y z ≤ dist (w.v040221 P y) (w.v040221 P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have w522544 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : v296260 (w.W.M.Sub Unit) = 1 := w596072 w
  have w221876 : 0 ≤ R := hy.range.v827238 hm
  have w887233 : 0 ≤ R' := hz.range.v827238 hm
  have hB0 : 0 ≤ B := (Ext.w488754 (h := w.toExt) hy.fin).trans hy.ht
  have w632791 : 0 ≤ B' := (Ext.w488754 (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.w809109 := le_trans (by norm_num) w.w949725.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  obtain ⟨w653026, w753317, w463900⟩ := w873406 hS hδ hδ₁ w221876 w887233 hR hR'
  have w579870 : 0 < δ / 40 := by positivity
  obtain ⟨y', w971534, my, w157196, w738747, w445233, ly, uy⟩ := w905795 w hy w579870
  obtain ⟨z', w001209, w646542, w094225, w833574, w337609, w652651, w986091⟩ := w905795 w hz w579870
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
  have fb : w.w152852 (y' ⊞₂ z') := Ext.w939227 (h := w.toExt) w971534 w001209
  have key : ∀ s : Finset (v921748 L), w.v319926 (y' ⊞₂ z') + ∑ q ∈ s, w.w866283 q * w.w046855 q y' z' ρ ≤
      B + B' + w.w809109 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.w949725.box y' z' (δ / 40) ρ w579870 w672488 w971534 w001209 w803402 w126343 (w079723 w) s
      (by intro _ _ _ hq; simp [w079723] at hq)
    simp only [w038400] at k
    linarith
  have hD0 := Ext.w488754 (h := w.toExt) fb
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have w262360 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ w579870]; linarith)
  have w275444 : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left w463900 w083854.le).trans (mul_le_mul_of_nonneg_right w653026 (by positivity))
  have w684511 : w.w809109 * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.w809109 * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left w275444 hc0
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
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.w219048 (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have w728137 : 0 ≤ w.w809109 * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [w560912.w328518, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [w560912.w328518] at h
    exact h
  have w541066 : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P => if hP : P ∈ w.w467740 then w.w046855 (w.w526876 P hP) y' z' ρ else 0 with hf
  have w029106 : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (w694894 w _ w971534 w001209 w083854).1
    · exact le_rfl
  have hSp : ∀ P ∈ ω.S, P ∈ w.w467740 := fun P hP => hω (Finset.mem_coe.2 hP)
  have hfP : ∀ P (hP : P ∈ w.w467740), f P = w.w046855 (w.w526876 P hP) y' z' ρ := by
    intro P hP; simp only [hf, dif_pos hP]
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (v921748 L) := ω.S.attach.image fun P => w.w526876 P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.w526876 a.1 (hSp a.1 a.2) = w.w526876 b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab => Subtype.ext (congrArg (fun q : v921748 L => q.1.P) hab)
  have w516159 : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.w866283 q * w.w046855 q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.w866283 (w.w526876 P.1 (hSp P.1 P.2)) * w.w046855 (w.w526876 P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.w866283 (w.w526876 P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          rw [hw]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.w866283 q * w.w046855 q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have w209319 : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.w809109 * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [w516159]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have w062960 := ω.w965994 f w029106 w541066 w209319
  have hε := w436478 hS hδ w083854 w753317 hB0 w632791 hB hB' w262360 w463900 hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine v052466.w953472.mono ω w062960 hε fun P w572634 hP => ?_
  have w472005 := hSp P w572634
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P w472005] at hP'
  obtain ⟨-, hb1, hb2⟩ := w694894 w (w.w526876 P w472005) w971534 w001209 w083854
  simp only [w374367 w w472005]
  have hfK : 8 * ρ * w.w046855 (w.w526876 P w472005) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have w932241 : dist (w.w420401 (w.w526876 P w472005) y') (w.w420401 (w.w526876 P w472005) y) ≤ 2 * (δ / 40) :=
    (v166225.w586893 (h := w.tov166225) (p := w.w526876 P w472005) y' y).trans w738747
  have w505982 : dist (w.w420401 (w.w526876 P w472005) z') (w.w420401 (w.w526876 P w472005) z) ≤ 2 * (δ / 40) :=
    (v166225.w586893 (h := w.tov166225) (p := w.w526876 P w472005) z' z).trans w833574
  constructor
  · have h1 : dist (w.w420401 (w.w526876 P w472005) (y' ⊞₂ z').w219048) (w.w420401 (w.w526876 P w472005) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (v166225.w586893 (h := w.tov166225) (p := w.w526876 P w472005) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').w219048 (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.w420401 (w.w526876 P w472005) (y' ⊞₂ z'))
        (w.w420401 (w.w526876 P w472005) y' ⊞₂ w.w420401 (w.w526876 P w472005) z') < δ / 2 := by
      have hsq : dist (w.w420401 (w.w526876 P w472005) (y' ⊞₂ z'))
          (w.w420401 (w.w526876 P w472005) y' ⊞₂ w.w420401 (w.w526876 P w472005) z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := w903466.w933315 (w.w420401 (w.w526876 P w472005) y') (w.w420401 (w.w526876 P w472005) z')
      (w.w420401 (w.w526876 P w472005) y) (w.w420401 (w.w526876 P w472005) z)
    have := dist_triangle4 (w.w420401 (w.w526876 P w472005) (y' ⊞₂ z').w219048) (w.w420401 (w.w526876 P w472005) (y' ⊞₂ z'))
      (w.w420401 (w.w526876 P w472005) y' ⊞₂ w.w420401 (w.w526876 P w472005) z')
      (w.w420401 (w.w526876 P w472005) y ⊞₂ w.w420401 (w.w526876 P w472005) z)
    have w977972 : dist (w.w420401 (w.w526876 P w472005) y' ⊞₂ w.w420401 (w.w526876 P w472005) z')
        (w.w420401 (w.w526876 P w472005) y ⊞₂ w.w420401 (w.w526876 P w472005) z) ≤
        dist (w.w420401 (w.w526876 P w472005) y') (w.w420401 (w.w526876 P w472005) y) +
          dist (w.w420401 (w.w526876 P w472005) z') (w.w420401 (w.w526876 P w472005) z) := h3
    show dist (w.w420401 (w.w526876 P w472005) (y' ⊞₂ z').w219048)
      (w.w420401 (w.w526876 P w472005) y ⊞₂ w.w420401 (w.w526876 P w472005) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.w420401 (w.w526876 P w472005) y') (y := w.w420401 (w.w526876 P w472005) z')
    have hsq : dist y' z' ^ 2 < (dist (w.w420401 (w.w526876 P w472005) y') (w.w420401 (w.w526876 P w472005) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.w420401 (w.w526876 P w472005) y') (w.w420401 (w.w526876 P w472005) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.w420401 (w.w526876 P w472005) y') (w.w420401 (w.w526876 P w472005) y)
      (w.w420401 (w.w526876 P w472005) z) (w.w420401 (w.w526876 P w472005) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have w915672 := dist_comm (w.w420401 (w.w526876 P w472005) z) (w.w420401 (w.w526876 P w472005) z')
    show dist y z ≤ dist (w.w420401 (w.w526876 P w472005) y) (w.w420401 (w.w526876 P w472005) z) + δ
    linarith

end w883580.Field.v690086
