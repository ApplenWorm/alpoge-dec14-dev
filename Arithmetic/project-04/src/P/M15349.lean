import P.M43977
set_option autoImplicit false

noncomputable section
namespace w258468.w416438.W
open Set w803620
open w955610 (w874281)
open Fintype (card)
open w740347.w196953.J (w707046)
theorem v676901 {α : Type} [Nonempty α] {S : Set α} {s : ℕ} (h : S.encard ≤ s) : ∃ f : Fin s → α, S ⊆ range f := by
  have := (finite_of_encard_le_coe h).fintype
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (α := S) (β := Fin s) (by
    rw [encard_eq_coe_toFinset_card, Nat.cast_le, toFinset_card] at h
    rwa [Fintype.card_fin])
  exact ⟨Function.extend g Subtype.val fun _ => Classical.arbitrary α, fun a m => ⟨g ⟨a, m⟩, g.injective.extend_apply _ _ _⟩⟩
theorem w546767 {κ : Type} [Fintype κ] {N : ℕ} (C : ℕ) (h : card κ ≤ N) (Q : Fin (2 ^ N * C + 1) → κ → Prop) : ∃ f : Fin (C + 1) ↪o Fin (2 ^ N * C + 1), ∀ i j, Q (f i) = Q (f j) := by
  classical
  obtain ⟨y, l⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card Q (n := C) (by
    rw [Fintype.card_fun, Fintype.card_prop, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right C (Nat.pow_le_pow_right two_pos h)))
  have m := fun i => (Finset.mem_filter.1 (Finset.orderEmbOfCardLe_mem _ (Nat.succ_le_of_lt l) i)).2
  exact ⟨_, fun i j => (m i).trans (m j).symm⟩
variable {k K σ ι β : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype β] {O : ValuationSubring K} {π : K}
theorem w411932 (un : w369767 O π) {a w : K} (h : O.valuation a < O.valuation w) : O.valuation a ≤ O.valuation (π * w) := by
  have p := zero_le.trans_lt h
  have := un.2.2 (a / w) (by rw [map_div₀]; exact (div_lt_one₀ p).2 h)
  rwa [map_div₀, div_le_iff₀ p, ← map_mul] at this
def w856118 (D : σ → Derivation k K K) (x : ι → K) (c m : ℕ) (p : K) (U : β → K) (O : ValuationSubring K) (ρ : ℕ) : Prop :=
  ∃ π, w369767 O π ∧ ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (p * π ^ ρ) * (ht x O ^ c * O.valuation (w707046 D u) ^ m) ≤ w874281 O U
theorem v224196 {D : σ → Derivation k K K} {x : ι → K} {c m m' : ℕ} {p p' X : K} {U U' : β → K} {v : σ → K} (un : w369767 O π) (w370381 : ∀ j, v j ∈ O)
    (w382937 : ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (w707046 D u) ≤ O.valuation (w707046 D v)) (e : ht x O = O.valuation X) (up : w874281 O U ≤ O.valuation (p * (X ^ c * w707046 D v ^ m))) (r : ℕ)
    (h : w856118 D x c m' p' U' O r) (tr : ∀ ρ < r, w856118 D x c m p U O ρ → w856118 D x c m' p' U' O ρ) :
    ∃ ρ, O.valuation (p' * π ^ ρ * (X ^ c * w707046 D v ^ m')) ≤ w874281 O U' ∧ w874281 O U ≤ O.valuation (p * π ^ ρ * (X ^ c * w707046 D v ^ m)) := by
  have lo : ∀ ρ, w856118 D x c m' p' U' O ρ → O.valuation (p' * π ^ ρ * (X ^ c * w707046 D v ^ m')) ≤ w874281 O U' := fun ρ ⟨π', u', q⟩ => by
    have := q v w370381
    simp only [map_mul, map_pow, e, le_antisymm (un.2.2 _ u'.2.1) (u'.2.2 _ un.2.1)] at this ⊢
    exact this
  induction r with
  | zero => exact ⟨0, lo 0 h, by rwa [pow_zero, mul_one]⟩
  | succ r ih =>
    by_cases q : w856118 D x c m p U O r
    · exact ih (tr r r.lt_succ_self q) fun ρ l => tr ρ (l.trans r.lt_succ_self)
    obtain ⟨u, w736026, l⟩ : ∃ u : σ → K, (∀ j, u j ∈ O) ∧ w874281 O U < O.valuation (p * π ^ r) * (ht x O ^ c * O.valuation (w707046 D u) ^ m) := by
      by_contra! n
      exact q ⟨π, un, n⟩
    refine ⟨r + 1, lo _ h, Finset.sup_le fun a _ => (w411932 un (w := p * π ^ r * (X ^ c * w707046 D v ^ m)) ((w975473 O U a).trans_lt (l.trans_le ?_))).trans_eq (congrArg _ (by ring))⟩
    rw [map_mul _ (p * π ^ r), map_mul _ (X ^ c), map_pow _ X, map_pow _ (w707046 D v), e]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' (w382937 u w736026) m))
end w258468.w416438.W
