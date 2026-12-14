module

public import P.M67531

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w693706

section w933840
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}

theorem w783136 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ w539481 T v := Real.log_natCast_nonneg _

theorem w252597 (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) : w539481 T v ≤ c := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  rw [w539481, Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x₀ v, by simpa using ⟨x₀, hx₀, rfl⟩⟩))]
  refine le_trans (Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)) hc
  obtain ⟨x, hx, rfl⟩ := (mem_filter.1 ha).2
  exact h x hx

theorem w702854 {v : Bool ⊕ E} {α : Type} [Fintype α] (f : α → X v) (hf : Function.Injective f)
    (h : ∀ a, ∃ x, T x ≠ 0 ∧ x v = f a) : Real.log (Fintype.card α) ≤ w539481 T v :=
  w949677 (card_le_card_of_injOn f (fun a _ => by simpa using h a) hf.injOn)

end w933840

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {j n : ℕ}
  {s : w911996 w656522 ρ κ} {τ : w992292 E → κ ⊕ ρ → ℕ}

theorem w479087 (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp

theorem w664834 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (w731238 I j) :=
  let ⟨r, i, ω, _⟩ := w561592 h
  ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem w803578 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w539481 (w136502 s I E j n τ) (.inl false) ≤ n * w156585 I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, _, _⟩ := w664834 hn h
  refine w252597 h (univ : Finset ((Fin n → w731238 I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).w501155 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, -, rfl⟩ := w401990 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [card_univ, Fintype.card_prod, Nat.cast_mul, w479087, w479087, Real.exp_add, w156585]

private theorem w325048 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) (W : Finset (Fin n → ρ))
    (hW : ∀ r, w361913 (fun a => a) r = w110606 τ → r ∈ W) {c : ℝ} (hc : #W ≤ Real.exp c) :
    w539481 (w136502 s I E j n τ) (.inl true) ≤ n * w156585 I j + c := by
  obtain ⟨-, -, _⟩ := w664834 hn h
  refine w252597 h ((univ : Finset (Fin n → w731238 I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).w501155 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := w401990 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r ho.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, w479087, Real.exp_add, w156585]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem w124274 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w539481 (w136502 s I E j n τ) (.inl true) ≤ n * w156585 I j + n * ∑ r, Real.negMulLog (w110606 τ r / n) := by
  classical
  exact w325048 hn h {r | w361913 (fun a => a) r = w110606 τ} (by simp)
    (w459724 hn _ _ fun _ hr => (mem_filter.1 hr).2)

theorem w961759 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w539481 (w136502 s I E j n τ) (.inl true) ≤ n * w156585 I j + n * Real.log (Fintype.card ρ) := by
  classical
  obtain ⟨_, -, -⟩ := w664834 hn h
  exact w325048 hn h univ (by simp) (w479087 ρ n).le

theorem w182835 (h : w136502 s I E j n τ ≠ 0) : n * w156585 I j ≤ w539481 (w136502 s I E j n τ) (.inl true) := by
  obtain ⟨r, i, -, ho⟩ := w561592 h
  have := w702854 (T := w136502 s I E j n τ) (fun ω : Fin n → w731238 I j => v493246 s E r i ω (.inl true))
    (fun _ _ e => (w578343 e).2) fun ω => ⟨_, ho.w997894 ω, rfl⟩
  simpa [w156585] using this

theorem w101764 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) (e : E) :
    w539481 (w136502 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, w297801 τ c * w856124 (s.x c e) I j := by
  classical
  obtain ⟨-, _, _⟩ := w664834 hn h
  let w501155 : κ → Finset (w199009 I j) := fun c => univ.image (w731238.w501155 (s.x c e))
  let W : Finset (Fin n → κ) := {i | w361913 (fun a => a) i = w297801 τ}
  refine w252597 h (W.sigma fun i => Fintype.piFinset fun k => w501155 (i k))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, ho, rfl⟩ := w401990 hx
    refine ⟨⟨i, fun k => (ω k).w501155 (s.x (i k) e)⟩, mem_sigma.2 ⟨by simpa [W] using ho.v345744, ?_⟩, rfl⟩
    exact Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ _)
  · have w833458 (c : κ) : (#(w501155 c) : ℝ) = Real.exp (w856124 (s.x c e) I j) :=
      (Real.exp_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _)))).symm
    have w220495 : ∀ i ∈ W, (#(Fintype.piFinset fun k => w501155 (i k)) : ℝ) =
        Real.exp (∑ c, w297801 τ c * w856124 (s.x c e) I j) := fun i hi => by
      rw [Fintype.card_piFinset, Nat.cast_prod, prod_congr rfl fun k _ => w833458 (i k), ← Real.exp_sum,
        w508539 (fun a => a) i fun c => w856124 (s.x c e) I j, (mem_filter.1 hi).2]
      simp only [mul_comm]
    rw [card_sigma, Nat.cast_sum, sum_congr rfl w220495, sum_const, nsmul_eq_mul, Real.exp_add, ← w479087]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_le_univ _)) (Real.exp_pos _).le

theorem w849464 (j : ℕ) : v489123 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem w490731 (j : ℕ) : v489123 j ^ 2 ≤ 2 := by
  rw [w849464]
  exact div_le_self zero_le_two (one_le_pow₀ one_le_two)

theorem w433810 (j : ℕ) : v489123 j ≤ 2 := by nlinarith [w490731 j, w529570 j]

theorem w541717 (I : Finset w656522) (j : ℕ) : w156585 I j * v489123 j ^ 2 ≤ 2 * Real.log (Fintype.card (v176951 I)) := by
  have h : w156585 I j ≤ 2 ^ j * Real.log (Fintype.card (v176951 I)) := by
    have := w949677 (Fintype.card_le_of_injective (fun ω : w731238 I j => ω.1) Subtype.val_injective)
    rwa [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_two] at this
  rw [w849464]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp

end w357961.v174784.w693706
