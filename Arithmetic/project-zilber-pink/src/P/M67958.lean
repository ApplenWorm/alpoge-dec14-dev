module
public import P.M04735
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112

theorem w339671 (Ω v w : ℕ) :
    ((Finset.range (Ω * v)).filter fun a => Ω ≤ a % Ω + w).card ≤ w * v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Finset.card_filter] at ih ⊢
    rw [Nat.mul_succ, Finset.sum_range_add]
    have h2 : (∑ x ∈ Finset.range Ω, if Ω ≤ (Ω * v + x) % Ω + w then 1 else 0) ≤ w := by
      have hc : ∀ x ∈ Finset.range Ω,
          (if Ω ≤ (Ω * v + x) % Ω + w then 1 else 0) = if Ω ≤ x + w then 1 else 0 := by
        intro x hx
        rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (Finset.mem_range.mp hx)]
      rw [Finset.sum_congr rfl hc, ← Finset.card_filter]
      calc ((Finset.range Ω).filter fun x => Ω ≤ x + w).card ≤ (Finset.Ico (Ω - w) Ω).card := by
            apply Finset.card_le_card
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx
            simp only [Finset.mem_Ico]
            omega
        _ ≤ w := by simp only [Nat.card_Ico]; omega
    calc _ ≤ w * v + w := Nat.add_le_add ih h2
      _ = w * (v + 1) := by ring

theorem w184912 {Ω v a w : ℕ} (ha : a < Ω * v) (h : a % Ω + w < Ω) :
    (a + w) % (Ω * v) / Ω = a / Ω := by
  have w976298 : 0 < Ω := lt_of_le_of_lt (Nat.zero_le _) h
  have hsplit : a + w = (a % Ω + w) + Ω * (a / Ω) := by
    conv_lhs => rw [← Nat.mod_add_div a Ω]
    ring
  have h1 : (a + w) / Ω = a / Ω := by
    rw [hsplit, Nat.add_mul_div_left _ _ w976298, Nat.div_eq_of_lt h, zero_add]
  have hq : a / Ω + 1 ≤ v := Nat.div_lt_of_lt_mul ha
  have h2 : a + w < Ω * v := by
    calc a + w = (a % Ω + w) + Ω * (a / Ω) := hsplit
      _ < Ω + Ω * (a / Ω) := Nat.add_lt_add_right h _
      _ = Ω * (a / Ω + 1) := by ring
      _ ≤ Ω * v := Nat.mul_le_mul_left _ hq
  rw [Nat.mod_eq_of_lt h2, h1]

theorem w345515 {q Ω v : ℕ} [NeZero q] (hq : q = Ω * v) {X : w131897 → ZMod q} (hX : w369767 X) {w847231 : w131897 → ℤ}
    (hI : Indep X w847231) {B : ℝ} (hW : ∀ ω, 0 ≤ w847231 ω ∧ (w847231 ω : ℝ) < B) :
    v780494 (fun ω => ((((v156606 X w847231 ω).val / Ω : ℕ) : ZMod v)) ≠ (((X ω).val / Ω : ℕ) : ZMod v)) ≤ B / Ω := by
  classical
  have w190203 : q ≠ 0 := NeZero.ne q
  have w961853 : v ≠ 0 := right_ne_zero_of_mul (by rw [← hq]; exact w190203)
  have w725415 : ∀ w : ℤ, 0 ≤ w → ((Finset.univ : Finset (ZMod q)).filter fun x =>
      (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v)).card ≤ w.toNat * v := by
    intro w hw
    have hsub : ((Finset.univ : Finset (ZMod q)).filter fun x =>
        (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v)).map
          ⟨ZMod.val, ZMod.val_injective q⟩ ⊆ (Finset.range (Ω * v)).filter fun a => Ω ≤ a % Ω + w.toNat := by
      intro a ha
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨(by rw [← hq]; exact ZMod.val_lt x), ?_⟩
      by_contra hlt
      push_neg at hlt
      apply hx
      have hw' : (w : ZMod q) = ((w.toNat : ℕ) : ZMod q) := by
        conv_lhs => rw [← Int.toNat_of_nonneg hw]
        push_cast
        rfl
      have hxw : (x + (w : ZMod q)).val = (x.val + w.toNat) % q := by
        rw [hw', ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
      have key : (x.val + w.toNat) % q / Ω = x.val / Ω := by
        have := w184912 (a := x.val) (w := w.toNat) ((by rw [← hq]; exact ZMod.val_lt x)) hlt
        rwa [← hq] at this
      rw [hxw, key]
    exact (Finset.card_map _).symm.le.trans ((Finset.card_le_card hsub).trans (w339671 Ω v w.toNat))
  obtain ⟨s, hs⟩ := w063112.w620169 hI.2.1
  have hs' : ∀ ω, w847231 ω ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B) :=
    fun ω => Finset.mem_filter.mpr ⟨hs ω, hW ω⟩
  have w820612 : Loc (fun ω => (((X ω + (w847231 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v)) := by
    obtain ⟨I, hXI, w694585⟩ := v724198.w181075 hX.1 hI.2.1
    exact ⟨I, fun x y h => by simp only [hXI h, w694585 h]⟩
  have step : ∀ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B),
      v780494 (fun ω => (((X ω + (w847231 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧ w847231 ω = w) ≤
        B * v / q * v780494 (fun ω => w847231 ω = w) := by
    intro w hw
    obtain ⟨-, hw0, hwB⟩ := Finset.mem_filter.mp hw
    have hsplit := w063112.w880111 hI (fun x => (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v))
      (fun c => c = w)
    have w963259 : v780494 (fun ω => (((X ω + (w847231 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧
        w847231 ω = w) = v780494 (fun ω => (((X ω + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧
        w847231 ω = w) := by
      apply w262259
      intro ω
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [← h2]; exact h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [h2]; exact h1, h2⟩
    beta_reduce at hsplit
    rw [w963259, hsplit]
    apply mul_le_mul_of_nonneg_right _ (w814336 _)
    have hu := w063112.w134808 hX (fun x => (((x + (w : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ ((x.val / Ω : ℕ) : ZMod v))
    beta_reduce at hu
    rw [hu]
    unfold w932335.v780494
    rw [ZMod.card]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hc := w725415 w hw0
    refine le_trans (le_of_eq (by congr)) ((Nat.cast_le.mpr hc).trans ?_)
    have hwr : ((w.toNat : ℕ) : ℝ) = (w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hw0
    rw [Nat.cast_mul, hwr]
    exact mul_le_mul_of_nonneg_right hwB.le (Nat.cast_nonneg _)
  calc v780494 (fun ω => ((((v156606 X w847231 ω).val / Ω : ℕ) : ZMod v)) ≠ (((X ω).val / Ω : ℕ) : ZMod v))
      = ∑ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B), v780494 (fun ω =>
          (((X ω + (w847231 ω : ZMod q)).val / Ω : ℕ) : ZMod v) ≠ (((X ω).val / Ω : ℕ) : ZMod v) ∧ w847231 ω = w) :=
        v724198.w658072 w820612 hI.2.1 hs'
    _ ≤ ∑ w ∈ s.filter (fun w : ℤ => 0 ≤ w ∧ (w : ℝ) < B), B * v / q * v780494 (fun ω => w847231 ω = w) :=
        Finset.sum_le_sum step
    _ = B * v / q := by rw [← Finset.mul_sum, w063112.w710407 hI.2.1 hs', mul_one]
    _ = B / Ω := by
        rw [hq, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr w961853)]

end w883580
