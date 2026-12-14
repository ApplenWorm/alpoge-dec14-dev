import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.w179820
open Matrix
open Fintype (card)
open w810138 (w654877)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem w377246 {c : ℝ} {Q : Matrix ι ι ℝ} {Q' : Matrix κ κ ℝ} {w : ι → ℝ} {w' : κ → ℝ}
    (h : w654877 c Q w) (h' : w654877 c Q' w') : w654877 c (fromBlocks Q 0 0 Q') (Sum.elim w w') := by
  obtain ⟨s, p, e, q⟩ := h
  obtain ⟨s', p', e', q'⟩ := h'
  refine ⟨s.fromBlocks (by simp) s', ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact p i
    · exact p' i
  · rintro (i | i) (j | j)
    · simpa using e i j
    · simpa using (p i).le
    · simpa using (p' i).le
    · simpa using e' i j
  · intro m
    have hm := q (m ∘ Sum.inl)
    have hm' := q' (m ∘ Sum.inr)
    have key : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      simp only [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec,
        add_zero, zero_add, Function.comp_apply]
    rw [key, Fintype.sum_sum_type, mul_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hm hm'

theorem w504261 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * M) :
    M.toBlocks₂₁ * A = D' * M.toBlocks₂₁ := by
  have := congrArg toBlocks₂₁ h
  rw [← fromBlocks_toBlocks M] at this
  simpa [fromBlocks_multiply] using this

theorem w651514 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (C : Matrix κ ι R) (h : C * A = D' * C) :
    fromBlocks 0 0 C 0 * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * fromBlocks 0 0 C 0 := by
  simp [fromBlocks_multiply, h]

variable {Γ : Type} [Group Γ] {L : w911996 Γ ι} {L' : w911996 Γ κ} {Δ : Subgroup Γ}

theorem w561213 {R : Type} [Ring R] (b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : v930430 R b.toBlocks₂₁ = (v930430 R b).toBlocks₂₁ := by
  ext; rfl

theorem w658981 {R : Type} [Ring R] (a : Matrix κ ι ℤ) :
    v930430 R (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = fromBlocks 0 0 (v930430 R a) 0 := by
  simp [v930430, fromBlocks_map]

theorem w339541 {b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hb : b ∈ Hom (L.v078602 L') (L.v078602 L') Δ) :
    b.toBlocks₂₁ ∈ Hom L L' Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [w561213]; exact w504261 (v930430 ℝ b) hb.1
  · rw [w561213]; exact w504261 (v930430 w603599 b) (hb.2 s hs)

theorem w179668 {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' Δ) :
    (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) ∈ Hom (L.v078602 L') (L.v078602 L') Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [w658981]; exact w651514 (v930430 ℝ a) ha.1
  · rw [w658981]; exact w651514 (v930430 w603599 a) (ha.2 s hs)

def low : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ →+ Matrix κ ι ℤ where
  toFun M := M.toBlocks₂₁
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem w514360 (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ) :
    (L.v078602 L').jᵀ * v930430 ℝ (fromBlocks E 0 0 E') = fromBlocks (L.jᵀ * v930430 ℝ E) 0 0 (L'.jᵀ * v930430 ℝ E') := by
  simp [w911996.v078602, v930430, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_map]

end w872523.P.w179820

open w872523 Matrix in
theorem w872523.P.w750059 (w499162 : w872523.w733392) (w321877 : w872523.w243231) (w540175 : w872523.w780492) : w872523.w933428 := by
  unfold w933428 v033979
  intro Γ ι κ _ _ _ _ _ L L' R N c χ E E' w w' Δ hR hcard hc hc' hE w745764 hw hw' hP
  have w845739 := (w499162 Γ ι κ L L').2.2.2.2 χ E E' hE w745764
  have hA := (w321877 Γ (ι ⊕ κ) (L.v078602 L') χ _ Δ w845739).1
  have hS := w540175 (ι ⊕ κ) R N c ((L.v078602 L').jᵀ * v930430 ℝ (fromBlocks E 0 0 E')) (Sum.elim w w')
    (Hom (L.v078602 L') (L.v078602 L') Δ) hR (by rw [Fintype.card_sum]; exact hcard) hc hc'
    (by rw [w872523.P.w179820.w514360]; exact w872523.P.w179820.w377246 hw hw') hA hP
  intro a ha
  have h2 := AddSubgroup.mem_map_of_mem w872523.P.w179820.low (hS (w872523.P.w179820.w179668 ha))
  rw [AddMonoidHom.map_closure] at h2
  have h3 : w872523.P.w179820.low (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = a := toBlocks_fromBlocks₂₁ _ _ _ _
  rw [h3] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨w872523.P.w179820.w339541 hb, fun i j => hb' (Sum.inr i) (Sum.inl j)⟩
