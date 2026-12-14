module

public import P.M67531

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w693706

section w933840
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}

theorem w783136 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ w539481 T v :=
  Real.log_natCast_nonneg _

theorem w252597 (h0 : T ≠ 0) {v : Bool ⊕ E} {α : Type} (S : Finset α) (f : α → X v)
    (h : ∀ x, T x ≠ 0 → ∃ a ∈ S, f a = x v) {c : ℝ} (hc : #S ≤ Real.exp c) :
    w539481 T v ≤ c := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine (Real.log_le_iff_le_exp (Nat.cast_pos.2 (card_pos.2 ⟨x v, ?_⟩))).2
    ((Nat.cast_le.2 (card_le_card_of_surjOn f fun a ha => ?_)).trans hc)
  · exact mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  · obtain ⟨-, y, hy, rfl⟩ := mem_filter.1 (mem_coe.1 ha)
    exact h y hy

end w933840

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset w656522} {E : Finset ℝ} {j n : ℕ}
  {s : w911996 w656522 ρ κ} {τ : w992292 E → κ ⊕ ρ → ℕ}

theorem w479087 (A : Type) [Fintype A] [Nonempty A] (n : ℕ) :
    (Fintype.card (Fin n → A) : ℝ) = Real.exp (n * Real.log (Fintype.card A)) := by
  rw [Real.exp_nat_mul, Real.exp_log (Nat.cast_pos.2 Fintype.card_pos)]
  simp [Fintype.card_fun]

theorem w664834 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    Nonempty ρ ∧ Nonempty κ ∧ Nonempty (w731238 I j) := by
  obtain ⟨r, i, ω, -⟩ := w561592 h
  exact ⟨⟨r ⟨0, hn⟩⟩, ⟨i ⟨0, hn⟩⟩, ⟨ω ⟨0, hn⟩⟩⟩

theorem w803578 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w539481 (w136502 s I E j n τ) (.inl false) ≤ n * w156585 I j + n * Real.log (Fintype.card κ) := by
  obtain ⟨-, hκ, hW⟩ := w664834 hn h
  refine w252597 h (univ : Finset ((Fin n → w731238 I j) × (Fin n → κ)))
    (fun p k => (.inl (p.2 k), (p.1 k).w501155 ⊥)) (fun x hx => ?_) (le_of_eq ?_)
  · obtain ⟨r, i, ω, -, rfl⟩ := w401990 hx
    exact ⟨(ω, i), mem_univ _, rfl⟩
  · rw [w156585, card_univ, Fintype.card_prod, Nat.cast_mul, w479087, w479087,
      Real.exp_add]

private theorem w325048 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0)
    (W : Finset (Fin n → ρ)) (hW : ∀ r, w361913 (fun a => a) r = w110606 τ → r ∈ W) {c : ℝ}
    (hc : #W ≤ Real.exp c) :
    w539481 (w136502 s I E j n τ) (.inl true) ≤ n * w156585 I j + c := by
  obtain ⟨-, -, hω⟩ := w664834 hn h
  refine w252597 h ((univ : Finset (Fin n → w731238 I j)) ×ˢ W)
    (fun p k => (.inr (p.2 k), (p.1 k).w501155 ⊥)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := w401990 hx
    exact ⟨(ω, r), mem_product.2 ⟨mem_univ _, hW r hr.row⟩, rfl⟩
  · rw [card_product, card_univ, Nat.cast_mul, w479087, Real.exp_add]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

theorem w124274 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w539481 (w136502 s I E j n τ) (.inl true) ≤
      n * w156585 I j + n * ∑ r, Real.negMulLog (w110606 τ r / n) :=
  w325048 hn h {u | w361913 (fun a => a) u = w110606 τ}
    (fun r hr => mem_filter.2 ⟨mem_univ r, hr⟩)
    (w459724 hn _ _ fun u hu => (mem_filter.1 hu).2)

theorem w961759 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) :
    w539481 (w136502 s I E j n τ) (.inl true) ≤ n * w156585 I j + n * Real.log (Fintype.card ρ) := by
  obtain ⟨hρ, -, -⟩ := w664834 hn h
  exact w325048 hn h univ (fun r _ => mem_univ r)
    (le_of_eq (by rw [card_univ, w479087]))

theorem w182835 (h : w136502 s I E j n τ ≠ 0) :
    n * w156585 I j ≤ w539481 (w136502 s I E j n τ) (.inl true) := by
  classical
  obtain ⟨r, i, -, hr⟩ := w561592 h
  rw [w539481, filter_congr_decidable]
  refine Eq.trans_le ?_ (w949677 (card_le_card_of_injOn (s := univ)
    (fun ω => v493246 s E r i ω (.inl true))
    (fun ω _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, _, hr.w997894 ω, rfl⟩))
    fun ω _ ω' _ e => (w578343 e).2))
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, w156585]

theorem w101764 (hn : 0 < n) (h : w136502 s I E j n τ ≠ 0) (e : E) :
    w539481 (w136502 s I E j n τ) (.inr e) ≤
      n * Real.log (Fintype.card κ) + ∑ c, w297801 τ c * w856124 (s.x c e) I j := by
  obtain ⟨-, hκ, hω⟩ := w664834 hn h
  simp only [mul_comm (w297801 τ _ : ℝ)]
  refine w252597 h (({i | w361913 (fun a => a) i = w297801 τ} : Finset (Fin n → κ)).sigma
    fun i => Fintype.piFinset fun k => univ.image (w731238.w501155 (s.x (i k) e)))
    (fun p k => (.inl (p.1 k), p.2 k)) (fun x hx => ?_) ?_
  · obtain ⟨r, i, ω, hr, rfl⟩ := w401990 hx
    exact ⟨⟨i, _⟩, mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, hr.v345744⟩,
      Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ (mem_univ (ω k))⟩, rfl⟩
  rw [card_sigma, Nat.cast_sum, Real.exp_add]
  refine (sum_le_card_nsmul _ _ (Real.exp (∑ c, w856124 (s.x c e) I j * w297801 τ c))
    fun i hi => le_of_eq ?_).trans ?_
  · rw [Fintype.card_piFinset, Nat.cast_prod, ← (mem_filter.1 hi).2, ← w508539,
      Real.exp_sum]
    exact prod_congr rfl fun k _ =>
      (Real.exp_log (Nat.cast_pos.2 (univ_nonempty.image _).card_pos)).symm
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.2 (card_le_univ _)).trans (w479087 κ n).le) (Real.exp_pos _).le

theorem w849464 (j : ℕ) : v489123 j ^ 2 = 2 / 2 ^ j :=
  Real.sq_sqrt (by positivity)

theorem w490731 (j : ℕ) : v489123 j ^ 2 ≤ 2 :=
  (w849464 j).trans_le (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem w433810 (j : ℕ) : v489123 j ≤ 2 := by
  nlinarith [w490731 j, w529570 j]

theorem w541717 (I : Finset w656522) (j : ℕ) :
    w156585 I j * v489123 j ^ 2 ≤ 2 * Real.log (Fintype.card (v176951 I)) := by
  have := w949677 (Fintype.card_le_of_injective
    (Subtype.val : w731238 I j → Fin (2 ^ j) → v176951 I) Subtype.val_injective)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  rw [w849464, mul_div_left_comm, w156585]
  gcongr
  rw [div_le_iff₀ (by positivity)]
  exact this.trans_eq (mul_comm _ _)

end w357961.v174784.w693706
