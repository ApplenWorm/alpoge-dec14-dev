module
public import P.M25131
public import P.M70143
public import P.M34987
public import P.M15813
public import P.M54775

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace w883580.Field
open w357961 w903466 v767560 w080701
namespace w888500
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w172953 : ∃ c : ℝ, ∀ w809109 ≥ c, h.w045862 w809109 := by
  classical
  obtain ⟨cF, hcF, hG⟩ := w569962.w871342 (h := h)
  obtain ⟨w229224, hcR, hR⟩ := w569962.w947080 (h := h)
  refine ⟨5 * w229224 + 8 * cF + 1, fun w809109 w916902 => ?_⟩
  intro k E hk h₀ s W hW m hm
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have w917250 : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, w904492.w327685 (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.v892529 (0, 1) with hF
  have w461042 : h.w152852 F := w569962.w066382 E h₀
  have w768789 : w904492.w327685 F (m * sg) := w569962.w390988 E h₀ hm
  set g : ℤ → ℝ := fun j => h.w445346 (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => h.w445346 (w569962.w868010 E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => h.w445346 (w569962.w868010 E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), h.w445346 ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with w512847
  set w : ℤ → ℝ := fun j => w322504.w553964 (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set w494742 := Real.log (24 * (sg : ℝ)) with w940824
  have w431676 : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - cF * c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := w569962.w101022 hG E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - w229224 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - w229224 * sg * w494742 ≤
      a (n + 1) := fun n => hR hk E h₀ hW n
  have hD : h.v319926 F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j :=
    w569962.w464840 w461042 w768789
  have w031928 : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      intro t
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, w086091, w313639, w460794]
    symm
    apply w390710
    · push_cast; nlinarith
    · push_cast; nlinarith
    · intro x hx
      exact w569962.w777859 w768789 x (by push_cast at hx ⊢; omega)
  have w230187 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, h.v319926 (E.z v) := by
    simp only [w512847]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [w569962.w464840 (E.fin v) (hm v), neg_neg]
    set w600593 : ℤ → ℝ := fun x => h.w445346 ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        h.w445346 ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), w600593 (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => w600593 (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ => hrefl t, w086091, w313639, w460794]
    symm
    apply w390710
    · push_cast; omega
    · push_cast; nlinarith [hW.pos v]
    · intro x hx
      exact w569962.w777859 (hm v) x (by push_cast at hx ⊢; omega)
  have w427663 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ => a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ => b (-(m : ℤ) + t))]
    have e1 : ∀ t : ℕ, a (-(m : ℤ) + (t + 1 : ℕ)) = a (-(m : ℤ) + t + 1) := by
      intro t; congr 1; push_cast; ring
    have e2 : b (-(m : ℤ) + ((2 * m + 3 : ℕ) : ℤ)) = b ((m + 3 : ℕ) : ℤ) := by congr 1; push_cast; ring
    simp only [e1, e2, Nat.cast_zero, add_zero]
    ring
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [w569962.w709819 E hm, h.w415814]
  have w055743 : b ((m + 3 : ℕ) : ℤ) ≤ 0 := h.w587097 _ (w569962.w683103 E s _ _)
  have w735190 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * (cF * c1) ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← w031928]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - cF * c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := w431676 (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have w104920 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      w229224 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (w229224 * sg * w494742) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        w229224 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - w229224 * sg * w494742 ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have w623079 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h5 := w454272 w (fun j => w322504.w847496 _) (fun j => w569962.w927633 _) (-(m : ℤ) - 3)
      (2 * m + 3)
    calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
          apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
      _ ≤ 5 := h5
  have hL2 : 0 ≤ L2 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have w940824 : 0 ≤ w494742 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast w917250
    linarith
  have hc1 : c1 ≤ 4 * sg * w494742 := w441875 w917250
  have w163748 : 0 ≤ (sg : ℝ) * w494742 := mul_nonneg (Nat.cast_nonneg _) w940824
  have hsq : 0 ≤ (sg : ℝ) ^ 2 * L2 := by positivity
  have w403374 : ((2 * m + 4 : ℕ) : ℝ) * (cF * c1) ≤ ((2 * m + 4 : ℕ) : ℝ) * (cF * (4 * sg * w494742)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hcF) (Nat.cast_nonneg _)
  have w839396 : w229224 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ w229224 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left w623079 (by positivity)
  have w304552 : (0 : ℝ) ≤ (m + 2) * ((sg : ℝ) * w494742) := mul_nonneg (by positivity) w163748
  have w173639 : 5 * w229224 * ((sg : ℝ) ^ 2 * L2) ≤ w809109 * ((sg : ℝ) ^ 2 * L2) :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have w005232 : (2 * w229224 + 8 * cF) * ((m + 2) * ((sg : ℝ) * w494742)) ≤ w809109 * ((m + 2) * ((sg : ℝ) * w494742)) :=
    mul_le_mul_of_nonneg_right (by linarith) w304552
  rw [hD]
  push_cast at w403374 w735190 w104920 ⊢
  nlinarith [w735190, w104920, w427663, ha0, w055743, w230187, w403374, w839396, w163748, w173639, w005232]

end w888500
end w883580.Field
