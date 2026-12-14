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
variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} {sh : κ ⊕ κ' → ℝ}
  {w : Matrix (ρ ⊕ ρ') (κ ⊕ κ') ℝ}

theorem w919166 (h : w492976 (s.v078602 s').v sh w) : w492976 s.v (fun i => sh (.inl i)) w.toBlocks₁₁ where
  nonneg j i := h.nonneg _ _
  supp j i w573381 := h.supp (.inl j) (.inl i) w573381
  row j := by
    have := h.row (.inl j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inl j) (.inr i) rfl, add_zero] at this
  col i := by
    have := h.col (.inl i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inr j) (.inl i) rfl, add_zero] at this

theorem w465903 (h : w492976 (s.v078602 s').v sh w) : w492976 s'.v (fun i => sh (.inr i)) w.toBlocks₂₂ where
  nonneg j i := h.nonneg _ _
  supp j i w573381 := h.supp (.inr j) (.inr i) w573381
  row j := by
    have := h.row (.inr j)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun i _ => h.supp (.inr j) (.inl i) rfl, zero_add] at this
  col i := by
    have := h.col (.inr i)
    rwa [Fintype.sum_sum_type, sum_eq_zero fun j _ => h.supp (.inl j) (.inr i) rfl, zero_add] at this

theorem w298321 (h : w492976 (s.v078602 s').v sh w) :
    w082968 (s.v078602 s').v w = w082968 s.v w.toBlocks₁₁ + w082968 s'.v w.toBlocks₂₂ := by
  have h₁ : ∀ j i, w (.inl j) (.inr i) = 0 := fun j i => h.supp _ _ rfl
  have h₂ : ∀ j i, w (.inr j) (.inl i) = 0 := fun j i => h.supp _ _ rfl
  simp only [w082968, Fintype.sum_sum_type, h₁, h₂, zero_mul, Real.negMulLog_zero, add_zero, sum_const_zero,
    zero_add]
  rfl

variable [DecidableEq ρ] [DecidableEq ρ'] (w081924 : w597304 I E J) (hs : s.v225906 (v349236 I E))
  (hs' : s'.v225906 (v349236 I E))
include w081924 hs hs'

theorem w590892 (h : w049128 J (s.v078602 s') sh) : w049128 J s fun i => sh (.inl i) := fun β => by
  have h₁ := h (Sum.elim β s'.β)
  have h₂ : J ((s.v078602 s').w232864 (Sum.elim β s'.β)) = J (s.w232864 β) + J s' := w081924 (s.w232864 β) s' hs hs'
  have h₃ : J (s.v078602 s') = J s + J s' := w081924 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [w911996.v078602, w911996.v108763, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem w998251 (h : w049128 J (s.v078602 s') sh) : w049128 J s' fun i => sh (.inr i) := fun β => by
  have h₁ := h (Sum.elim s.β β)
  have h₂ : J ((s.v078602 s').w232864 (Sum.elim s.β β)) = J s + J (s'.w232864 β) := w081924 s (s'.w232864 β) hs hs'
  have h₃ : J (s.v078602 s') = J s + J s' := w081924 s s' hs hs'
  simp only [h₂, h₃, Fintype.sum_sum_type] at h₁
  simp only [w911996.v078602, w911996.v108763, Sum.elim_inl, Sum.elim_inr, sub_self, mul_zero, sum_const_zero] at h₁
  linarith

theorem w098372.v078602 {r r' : ℝ} (h : w098372 J W s r) (h' : w098372 J W s' r') : w098372 J W (s.v078602 s') (r + r') := by
  intro sh w w800729 hw
  have h₁ := h _ _ (w590892 w081924 hs hs' w800729) (w919166 hw)
  have h₂ := h' _ _ (w998251 w081924 hs hs' w800729) (w465903 hw)
  rw [w298321 hw, w081924 s s' hs hs']
  linarith

end sum

theorem w904767 [Fintype ρ] [DecidableEq ρ] {sh : ρ → ℝ} {w : Matrix ρ ρ ℝ}
    (h : w492976 (1 : Matrix ρ ρ ℤ) sh w) : w082968 (1 : Matrix ρ ρ ℤ) w = 0 := by
  have off : ∀ j i, i ≠ j → w j i = 0 := fun j i w713276 => h.supp j i (Matrix.one_apply_ne w713276.symm)
  refine sum_eq_zero fun j _ => sum_eq_zero fun i _ => ?_
  by_cases hij : i = j
  · subst hij
    have := h.row i
    rw [sum_eq_single i (fun i' _ w713276 => off i i' w713276) (by simp)] at this
    simp [this]
  · simp [off j i hij]

theorem w814187 [Fintype ρ] [DecidableEq ρ] (hdiag : w700316 I E J) {x : ρ → w142571 w656522}
    (hx : ∀ j, v349236 I E (x j)) (β : ρ → ℝ) : w098372 J W (w911996.v930599 x β) (W * ∑ j, β j) := fun sh w _ hw => by
  have : w082968 (w911996.v930599 x β).v w = 0 := w904767 hw
  rw [this, hdiag x β hx, add_zero]

theorem w578240 {P : Finset ℕ} {Δ : ℕ → w473935 w656522} : w679511 I E J P Δ ↔
    ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : w911996 w656522 ρ κ), s.v225906 (v349236 I E) →
      ∀ r, w098372 J (∑ ℓ ∈ P, Real.log ℓ) s r → r ≤ ∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s := by
  constructor
  · intro h ρ κ _ _ _ s hs r hr
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨sh, w, w800729, hw, hle⟩ := h s hs ε hε
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hle
    linarith [hr sh w w800729 hw]
  · intro h ρ κ _ _ _ s hs ε hε
    by_contra w713276
    have := h s hs (∑ ℓ ∈ P, Real.log ℓ * Δ ℓ s + ε) fun sh w w800729 hw => by
      have hlt := not_le.1 fun hle => w713276 ⟨sh, w, w800729, hw, hle⟩
      simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hlt
      linarith
    linarith

def w831979 (w081924 : w597304 I E J) (hdiag : w700316 I E J) (W : ℝ) : AddSubmonoid (w263970 I E × ℝ) where
  carrier := {x | ∃ a : w856221 I E, x.1 = v500975 a.valid ∧ w098372 J W a.s x.2}
  zero_mem' := ⟨⟨w379920⟩, rfl, by
    simpa [v509967] using w814187 (W := W) hdiag (x := Empty.elim) (fun j => j.elim) Empty.elim⟩
  add_mem' := by
    rintro x y ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    exact ⟨⟨w772941 a.valid b.valid⟩, by rw [Prod.fst_add, ha, hb, w019671], h.v078602 w081924 a.valid b.valid h'⟩

end w357961.v174784.w826812
