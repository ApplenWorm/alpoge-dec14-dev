module

public import P.M95856
public import P.M09036

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560

theorem w886015 (σ : ℕ → ℝ) {t n : ℕ} (h : t ≤ n) :
    ∑ a ∈ Finset.Ico t n, (σ a - σ (a + 1)) = σ t - σ n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih]
    ring

theorem w296659 {r a b : ℕ} (ha : a < r) (_hb : b < r) :
    ((min a b + 1 : ℕ) : ℝ) = ∑ t ∈ Finset.range r, if t ≤ a ∧ t ≤ b then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]
  congr 1
  have : (Finset.range r).filter (fun t => t ≤ a ∧ t ≤ b) = Finset.range (min a b + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem w938161 (σ : ℕ → ℝ) (r : ℕ) (h0 : ∀ j, r ≤ j → σ j = 0) :
    ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ) =
      ∑ t ∈ Finset.range r, σ t ^ 2 := by
  have key : ∀ t ∈ Finset.range r,
      ∑ a ∈ Finset.range r, (if t ≤ a then σ a - σ (a + 1) else 0) = σ t := by
    intro t ht
    rw [Finset.mem_range] at ht
    rw [← Finset.sum_filter]
    have hf : (Finset.range r).filter (fun a => t ≤ a) = Finset.Ico t r := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [hf, w886015 σ ht.le, h0 r le_rfl, sub_zero]
  calc ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r,
        (σ a - σ (a + 1)) * (σ b - σ (b + 1)) * ((min a b + 1 : ℕ) : ℝ)
      = ∑ a ∈ Finset.range r, ∑ b ∈ Finset.range r, ∑ t ∈ Finset.range r,
          (if t ≤ a then σ a - σ (a + 1) else 0) * (if t ≤ b then σ b - σ (b + 1) else 0) := by
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb' => ?_
        rw [w296659 (Finset.mem_range.1 ha) (Finset.mem_range.1 hb'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h1 : t ≤ a <;> by_cases h2 : t ≤ b <;> simp [h1, h2]
    _ = ∑ t ∈ Finset.range r, (∑ a ∈ Finset.range r, (if t ≤ a then σ a - σ (a + 1) else 0)) *
          (∑ b ∈ Finset.range r, (if t ≤ b then σ b - σ (b + 1) else 0)) := by
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
        simp_rw [Finset.sum_mul_sum]
    _ = ∑ t ∈ Finset.range r, σ t ^ 2 := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [key t ht, sq]

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

theorem w449324 {𝒦 : Set X} (h : w062227 𝒦) {σ' : Type} (s : Finset σ') (c : σ' → ℝ≥0)
    (u : σ' → X) (hu : ∀ a ∈ s, u a ∈ 𝒦) :
    w225675 (w381257 s fun a => c a • u a) ^ 2 =
      ∑ a ∈ s, ∑ b ∈ s, (c a : ℝ) * c b * w530770 (u a) (u b) := by
  have hcu : ∀ a ∈ s, c a • u a ∈ 𝒦 := fun a ha => h.smul _ _ (hu a ha)
  have hP : (w381257 s fun a => c a • u a) ∈ 𝒦 := (w368836.w734597 h).w381257 hcu
  rw [← w206583, w368836.w862793 h hP hcu]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [w044525, w368836.w862793 h (hcu a ha) hcu]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [w335579]

end w920300.w541013.w777362

end
