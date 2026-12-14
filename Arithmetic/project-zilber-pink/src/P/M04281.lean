module

public import P.M67777

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w826812

variable {ρ κ ρ' κ' : Type} {I : Finset w656522} {E : Finset ℝ} {J : w473935 w656522} {W : ℝ}

def w098372 [Fintype ρ] [Fintype κ] (J : w473935 w656522) (W : ℝ) (s : w911996 w656522 ρ κ) (r : ℝ) : Prop :=
  ∀ sh w, w049128 J s sh → w492976 s.v sh w → r + w082968 s.v w ≤ W * J s

section sum
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'}
  {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

private theorem w770304 (h : w492976 (s.v078602 s').v sh w) :
    w492976 s.v (fun i => sh (.inl i)) w.toBlocks₁₁ ∧
      w492976 s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ ∧
      w082968 (s.v078602 s').v w = w082968 s.v w.toBlocks₁₁ + w082968 s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun _ _ => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun _ _ => h.supp _ _ rfl
  refine ⟨⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inl j) (.inl i), fun j => ?_, fun i => ?_⟩,
    ⟨fun _ _ => h.nonneg _ _, fun j i => h.supp (.inr j) (.inr i), fun j => ?_, fun i => ?_⟩, ?_⟩
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₁₁] using h.row (.inl j)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₁₁] using h.col (.inl i)
  · simpa [Fintype.sum_sum_type, h₂, Matrix.toBlocks₂₂] using h.row (.inr j)
  · simpa [Fintype.sum_sum_type, h₁, Matrix.toBlocks₂₂] using h.col (.inr i)
  · simp [w082968, Fintype.sum_sum_type, h₁, h₂, w911996.v078602, w911996.v108763, Matrix.toBlocks₁₁,
      Matrix.toBlocks₂₂, Real.negMulLog_zero]

variable [DecidableEq ρ] [DecidableEq ρ'] (w081924 : w597304 I E J) (hs : s.v225906 (v349236 I E))
  (hs' : s'.v225906 (v349236 I E))
include w081924 hs hs'

theorem w590892 (h : w049128 J (s.v078602 s') sh) : w049128 J s fun i => sh (.inl i) := by
  intro β
  have := h (Sum.elim β s'.β)
  rw [w081924 s s' hs hs', show (s.v078602 s').w232864 (Sum.elim β s'.β) = (s.w232864 β).v078602 s' from rfl,
    w081924 (s.w232864 β) s' hs hs'] at this
  simp [Fintype.sum_sum_type, w911996.v078602, w911996.v108763] at this
  beta_reduce
  linarith

theorem w998251 (h : w049128 J (s.v078602 s') sh) : w049128 J s' fun i => sh (.inr i) := by
  intro β
  have := h (Sum.elim s.β β)
  rw [w081924 s s' hs hs', show (s.v078602 s').w232864 (Sum.elim s.β β) = s.v078602 (s'.w232864 β) from rfl,
    w081924 s (s'.w232864 β) hs hs'] at this
  simp [Fintype.sum_sum_type, w911996.v078602, w911996.v108763] at this
  beta_reduce
  linarith

theorem w098372.v078602 {r r' : ℝ} (h : w098372 J W s r) (h' : w098372 J W s' r') :
    w098372 J W (s.v078602 s') (r + r') := by
  intro sh w w800729 hw
  obtain ⟨h₁, h₂, hc⟩ := w770304 hw
  have := h _ _ (w590892 w081924 hs hs' w800729) h₁
  have := h' _ _ (w998251 w081924 hs hs' w800729) h₂
  rw [hc, w081924 s s' hs hs', mul_add]
  linarith

end sum

theorem w904767 [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : w492976 (1 : Matrix ρ ρ ℤ) sh w) : w082968 (1 : Matrix ρ ρ ℤ) w = 0 := by
  have hoff : ∀ j i, j ≠ i → w j i = 0 := fun j i hji => h.supp j i (Matrix.one_apply_ne hji)
  have hdiag : ∀ j, w j j = 1 := fun j =>
    (sum_eq_single j (fun i _ hi => hoff j i (Ne.symm hi)) (absurd (mem_univ j))).symm.trans
      (h.row j)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  rcases eq_or_ne j i with rfl | hji
  · simp [hdiag, Real.negMulLog_one]
  · simp [hoff j i hji, Real.negMulLog_zero]

theorem w814187 [Fintype ρ] [DecidableEq ρ] (hdiag : w700316 I E J) {x : ρ → w142571 w656522}
    (hx : ∀ j, v349236 I E (x j)) (β : ρ → ℝ) : w098372 J W (w911996.v930599 x β) (W * ∑ j, β j) := by
  intro sh w _ hw
  have h0 : w082968 (w911996.v930599 x β).v w = 0 := w904767 hw
  simp [h0, hdiag x β hx]

theorem w578240 {P : Finset ℕ} {Δ : ℕ → w473935 w656522} : w679511 I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 w656522 ρ κ),
      s.v225906 (v349236 I E) →
      ∀ r, w098372 J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  have key : ∀ {ρ κ : Type} (s : w911996 w656522 ρ κ), ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) =
      (∑ ℓ ∈ P, Real.log ℓ) * J s - ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := fun _ => by
    simp only [mul_sub, sum_sub_distrib, sum_mul]
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, w800729, hw, hc⟩ := h s hs ε hε
    have := hr sh w w800729 hw
    rw [key] at hc
    linarith
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra w713276
    push_neg at w713276
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w w800729 hw => by
      have := w713276 sh w w800729 hw
      rw [key] at this
      linarith
    linarith

def w831979 (w081924 : w597304 I E J) (hdiag : w700316 I E J) (W : ℝ) :
    AddSubmonoid (w263970 I E × ℝ) where
  carrier := {x | ∃ a : w856221 I E, x.1 = v500975 a.valid ∧ w098372 J W a.s x.2}
  zero_mem' := ⟨⟨w379920⟩, rfl, by
    simpa [v509967] using w814187 (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨w772941 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, w019671],
      h.v078602 w081924 a.valid b.valid h'⟩

end w357961.v174784.w826812
