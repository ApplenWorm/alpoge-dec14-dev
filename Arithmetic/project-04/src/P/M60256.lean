module
public import P.M50325

@[expose] public section

noncomputable section

namespace w439130.w611278

open Finset

section Derivation

variable {K L' Γ : Type*} [Field K] [Field L'] [Algebra L' K]
  [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) (D : Derivation L' K K)

private theorem w431697 (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

private theorem w980111 (α : K) (n : ℕ) : α * D (α ^ n) = n * α ^ n * D α := by
  rw [Derivation.leibniz_pow]
  rcases n with _ | n
  · simp
  · simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
    ring

private theorem w254027 (F : Set K) (l c : ℕ)
    (hF : ∀ a ∈ F, v ((l : K) ^ c * D a) ≤ v a) {α : K} (hα : α ≠ 0) (b : ℕ → K)
    (hb : ∀ i, b i ∈ F) (w724196 : α ^ l = ∑ i ∈ range l, b i * α ^ i)
    (w639332 : ∀ i ∈ range l, v (b i * α ^ i) ≤ v (α ^ l))
    (w197245 : v (l : K) * v (α ^ l) ≤
      v ((l : K) * α ^ l - ∑ i ∈ range l, (i : K) * b i * α ^ i)) :
    v ((l : K) ^ (c + 1) * D α) ≤ v α := by
  set E := (l : K) * α ^ l - ∑ i ∈ range l, (i : K) * b i * α ^ i with hE
  have w036682 : E * D α = α * ∑ i ∈ range l, α ^ i * D (b i) := by
    have h1 := congrArg (fun y => α * D y) w724196
    simp only [map_sum, Derivation.leibniz, smul_eq_mul, mul_add, Finset.mul_sum] at h1
    rw [w980111] at h1
    have h2 : ∀ i ∈ range l, α * (b i * D (α ^ i)) = (i : K) * b i * α ^ i * D α := by
      intro i _
      rw [← mul_assoc, mul_comm α, mul_assoc, w980111]
      ring
    rw [Finset.sum_congr rfl fun i hi => by rw [h2 i hi]] at h1
    rw [hE, sub_mul, h1, Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hsum : v ((l : K) ^ c * ∑ i ∈ range l, α ^ i * D (b i)) ≤ v (α ^ l) := by
    rw [Finset.mul_sum]
    refine v.map_sum_le fun i hi => ?_
    calc v ((l : K) ^ c * (α ^ i * D (b i))) = v (α ^ i) * v ((l : K) ^ c * D (b i)) := by
          rw [mul_left_comm, v.map_mul]
      _ ≤ v (α ^ i) * v (b i) := mul_le_mul' le_rfl (hF _ (hb i))
      _ = v (b i * α ^ i) := by rw [v.map_mul, mul_comm]
      _ ≤ v (α ^ l) := w639332 i hi
  have hpos : 0 < v (α ^ l) := by
    rw [zero_lt_iff]; exact (v.ne_zero_iff).2 (pow_ne_zero _ hα)
  have w137697 : v ((l : K) ^ (c + 1) * D α) * v (α ^ l) ≤ v α * v (α ^ l) := by
    calc v ((l : K) ^ (c + 1) * D α) * v (α ^ l)
        = v ((l : K) ^ c * D α) * (v (l : K) * v (α ^ l)) := by
          rw [pow_succ, v.map_mul, v.map_mul, v.map_mul]
          simp only [mul_comm, mul_left_comm]
      _ ≤ v ((l : K) ^ c * D α) * v E := mul_le_mul' le_rfl w197245
      _ = v α * v ((l : K) ^ c * ∑ i ∈ range l, α ^ i * D (b i)) := by
          rw [← v.map_mul, ← v.map_mul]
          congr 1
          linear_combination (↑l ^ c : K) * w036682
      _ ≤ v α * v (α ^ l) := mul_le_mul' le_rfl hsum
  exact (mul_le_mul_iff_left₀ hpos).1 w137697

private theorem w886887 (F : Set K) (l c : ℕ) (hl : v (l : K) ≤ 1)
    (hF : ∀ a ∈ F, v ((l : K) ^ c * D a) ≤ v a) {α : K} (hα : α ≠ 0)
    (w533637 : v ((l : K) ^ (c + 1) * D α) ≤ v α) (y : K) (a : ℕ → K) (ha : ∀ i, a i ∈ F)
    (hy : y = ∑ i ∈ range l, a i * α ^ i) (w220495 : ∀ i ∈ range l, v (a i * α ^ i) ≤ v y) :
    v ((l : K) ^ (c + 1) * D y) ≤ v y := by
  have w036682 : α * ((l : K) ^ (c + 1) * D y) = ∑ i ∈ range l,
      (α * ((l : K) * (α ^ i * ((l : K) ^ c * D (a i)))) +
        (i : K) * (a i * α ^ i) * ((l : K) ^ (c + 1) * D α)) := by
    rw [hy, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h := w980111 D α i
    linear_combination (↑l ^ (c + 1) * a i) * h
  have w137697 : v α * v ((l : K) ^ (c + 1) * D y) ≤ v α * v y := by
    rw [← v.map_mul, w036682]
    refine v.map_sum_le fun i hi => (v.map_add _ _).trans (max_le ?_ ?_)
    · rw [v.map_mul, v.map_mul, v.map_mul]
      refine mul_le_mul' le_rfl ?_
      calc v (l : K) * (v (α ^ i) * v ((l : K) ^ c * D (a i))) ≤ 1 * (v (α ^ i) * v (a i)) :=
            mul_le_mul' hl (mul_le_mul' le_rfl (hF _ (ha i)))
        _ = v (a i * α ^ i) := by rw [one_mul, v.map_mul, mul_comm]
        _ ≤ v y := w220495 i hi
    · rw [v.map_mul, v.map_mul, mul_comm (v α)]
      calc v (i : K) * v (a i * α ^ i) * v ((l : K) ^ (c + 1) * D α) ≤ 1 * v y * v α :=
            mul_le_mul' (mul_le_mul' (w431697 v i) (w220495 i hi)) w533637
        _ = v y * v α := by rw [one_mul]
  have hpos : 0 < v α := zero_lt_iff.2 ((v.ne_zero_iff).2 hα)
  rw [mul_comm (v α), mul_comm (v α)] at w137697
  exact (mul_le_mul_iff_left₀ hpos).1 w137697

end Derivation

section Generator

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem w065088 (l : ℕ) (hl : l.Prime)
    (F M : IntermediateField L' K) (O : ValuationSubring K) {α : K} (w860583 : α ∈ M)
    (w477261 : ∀ y ∈ M, ∃ a : ℕ → K, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ range l, a i * α ^ i)
    (w118788 : ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i)) :
    ∃ b : ℕ → K, (∀ i, b i ∈ F) ∧ α ^ l = ∑ i ∈ range l, b i * α ^ i ∧
      (∀ i ∈ range l, O.valuation (b i * α ^ i) ≤ O.valuation (α ^ l)) ∧
      O.valuation (l : K) * O.valuation (α ^ l) ≤
        O.valuation ((l : K) * α ^ l - ∑ i ∈ range l, (i : K) * b i * α ^ i) ∧
      ∀ y ∈ M, ∃ a : ℕ → K, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ range l, a i * α ^ i ∧
        ∀ i ∈ range l, O.valuation (a i * α ^ i) ≤ O.valuation y := by
  obtain ⟨b, hb, w724196⟩ := w477261 _ (pow_mem w860583 l)
  set v := O.valuation
  have w639332 : ∀ i ∈ range l, v (b i * α ^ i) ≤ v (α ^ l) := fun i hi => by
    rw [w724196]; exact w118788 b hb i hi
  have w055743 : v (α ^ l) ≤ v (b 0) := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by have := hl.one_lt; omega⟩
    set a' : ℕ → K := fun j => if j = m then 1 else -b (j + 1) with ha'
    have w084670 : ∀ j, a' j ∈ F := fun j => by
      simp only [ha']
      split_ifs
      · exact F.one_mem
      · exact F.neg_mem (hb _)
    have hw : ∑ j ∈ range (m + 1), a' j * α ^ j =
        ∑ j ∈ range m, -b (j + 1) * α ^ j + α ^ m := by
      rw [Finset.sum_range_succ]
      simp only [ha', ↓reduceIte, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjm : j ≠ m := by simp at hj; omega
      simp [hjm]
    have hS : α * ∑ j ∈ range m, -b (j + 1) * α ^ j =
        -∑ j ∈ range m, b (j + 1) * α ^ (j + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hp := w724196
    rw [Finset.sum_range_succ', pow_zero, mul_one] at hp
    have w374401 : α * ∑ j ∈ range (m + 1), a' j * α ^ j = b 0 := by
      rw [hw]
      linear_combination hS + hp
    have hm := w118788 a' w084670 m (Finset.self_mem_range_succ m)
    simp only [ha', ↓reduceIte, one_mul] at hm
    calc v (α ^ (m + 1)) = v α * v (α ^ m) := by rw [pow_succ, v.map_mul, mul_comm]
      _ ≤ v α * v (∑ j ∈ range (m + 1), a' j * α ^ j) := mul_le_mul' le_rfl hm
      _ = v (b 0) := by rw [← v.map_mul, w374401]
  refine ⟨b, hb, w724196, w639332, ?_, fun y hy => ?_⟩
  · have hE : (l : K) * α ^ l - ∑ i ∈ range l, (i : K) * b i * α ^ i =
        ∑ i ∈ range l, ((l : K) - i) * b i * α ^ i := by
      conv_lhs => rw [w724196]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hmem : ∀ i, ((l : K) - i) * b i ∈ F := fun i =>
      F.mul_mem (F.sub_mem (F.natCast_mem l) (F.natCast_mem i)) (hb i)
    have h0 := w118788 (fun i => ((l : K) - i) * b i) hmem 0
      (Finset.mem_range.2 hl.pos)
    rw [hE]
    simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one] at h0
    calc v (l : K) * v (α ^ l) ≤ v (l : K) * v (b 0) := mul_le_mul' le_rfl w055743
      _ = v ((l : K) * b 0) := (v.map_mul _ _).symm
      _ ≤ _ := h0
  · obtain ⟨a, ha, hya⟩ := w477261 y hy
    exact ⟨a, ha, hya, fun i hi => by rw [hya]; exact w118788 a ha i hi⟩

end Generator

private theorem w409846 {L' K : Type} [Field L'] [Field K] [Algebra L' K]
    (O : ValuationSubring K) (D : Derivation L' K K) (t : K) {y : K} (hy : y ≠ 0) :
    t * (y⁻¹ * D y) ∈ O ↔ O.valuation (t * D y) ≤ O.valuation y := by
  have hpos : 0 < O.valuation y := zero_lt_iff.2 ((O.valuation.ne_zero_iff).2 hy)
  rw [← O.valuation_le_one_iff, show t * (y⁻¹ * D y) = t * D y / y by ring, map_div₀,
    div_le_one₀ hpos]

def w227672 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    ∃ α ∈ M, α ≠ 0 ∧
      (∀ y ∈ M, ∃ a : ℕ → K, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ range l, a i * α ^ i) ∧
      ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
        O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i)

def w928539 : Prop :=
  w254701 → w227672

def w943723 : Prop := w227672 → w269133

theorem w460786 : w943723 := by
  intro hP L' K _ _ _ _ l c hl F M O w630093 w257657 w476806 hrank w924802 _ D _ _ w700477
  have hF : ∀ a ∈ (F : Set K), O.valuation ((l : K) ^ c * D a) ≤ O.valuation a := by
    intro a ha
    by_cases h0 : a = 0
    · simp [h0]
    · exact (w409846 O D _ h0).1 (w700477 a ha h0)
  have hlv : O.valuation (l : K) ≤ 1 := (O.valuation_le_one_iff _).2 w924802
  obtain ⟨α, w860583, hα, w477261, w118788⟩ := hP L' K l hl F M O w630093 w257657 w476806 hrank
  obtain ⟨b, hb, w724196, w639332, w197245, w354342⟩ :=
    w065088 l hl F M O w860583 w477261 w118788
  have w533637 := w254027 O.valuation D (F : Set K) l c hF hα b hb w724196
    w639332 w197245
  intro y hy hy0
  obtain ⟨a, ha, hya, w220495⟩ := w354342 y hy
  exact (w409846 O D _ hy0).2 (w886887 O.valuation D
    (F : Set K) l c hlv hF hα w533637 y a ha hya w220495)

end w439130.w611278
