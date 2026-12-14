module

public import P.M30288
public import P.M89896
import P.M79016

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {F : Flat} {I : Finset w656522} {E : Finset ℝ}

section context
open w114273
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem w772941 {Q : w142571 w656522 → Prop} {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v225906 Q)
    (hs' : s'.v225906 Q) : (s.v078602 s').v225906 Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [w911996.v078602, w911996.v108763, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [w911996.v078602, w911996.v108763, hi]⟩

private theorem w143035 (hE : ∀ a ∈ E, 0 < a) : v349236 I E w142571.v665726 :=
  ⟨⟨⟨∅, w359708.w413883⟩, fun t ht => by rw [w359708.v036177, ite_eq_left ht]⟩,
    w359708.w423538 w359708.w413883 (empty_subset _), hE, fun s t hs hst _ => by
      rw [w359708.v036177, w359708.v036177, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem w404291 (x : w142571 w656522) : x.add w142571.v665726 = x := funext fun t => by
  rw [w142571.add, w359708.v036177]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem w928997.w194887 (Φ : w928997 F I E) (p : ℕ × ℕ) : w683969 (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.w254167 p S).trans (F.w385255 _)

private theorem w928997.w276041 {I₁ I₂ : Finset w656522} (hd : Disjoint I₁ I₂) (Φ : w928997 F (I₁ ∪ I₂) E)
    {s : w911996 w656522 ρ κ} {s' : w911996 w656522 ρ' κ'} (hs : s.v225906 (v349236 (I₁ ∪ I₂) E)) (hs' : s'.v225906 (v349236 (I₁ ∪ I₂) E))
    (h : s.w662836 I₁) {x' x'' : w142571 w656522} (hx' : v349236 (I₁ ∪ I₂) E x') (h' : x'.w892331 I₂)
    (hx'' : v349236 (I₁ ∪ I₂) E x'') (h'' : x''.w892331 I₂) :
    Tendsto (fun p : ℕ × ℕ => w926334 (Φ.Φ p) ((s.w809305 fun x => x.add x').v078602 s') (I₁ ∪ I₂) p.2 p.1 -
      w926334 (Φ.Φ p) ((s.w809305 fun x => x.add x'').v078602 s') (I₁ ∪ I₂) p.2 p.1) w652370 (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [w926334, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := w053928 (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := w053928 (ρ := ρ) hd hs.1 hx'' h h''
  have w032394 := ((w165876 K₁ K₁').add (w165876 K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at w032394
  refine squeeze_zero_norm' ((w166800 (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) w032394
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have w713276 : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (w297075 s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (w731238.v221347 hj').some), by simp [w297075, hi]⟩
  have e₁ := h₁ p.2 p.1 (w419720 (Φ.Φ p) s.v s' _ p.2 w713276) s.β hj (by exact_mod_cast hL) (Φ.w194887 p)
  have e₂ := h₂ p.2 p.1 (w419720 (Φ.Φ p) s.v s' _ p.2 w713276) s.β hj (by exact_mod_cast hL) (Φ.w194887 p)
  rw [w926334, w926334, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    w822257 _ (s.w809305 _) s' hj' w713276, w822257 _ (s.w809305 _) s' hj' w713276]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem w928997.w104765 (Φ : w928997 F I E) : w940818 I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.w276041 hd' hs hs' (fun i => w359708.w423538 (h i) hI') hx' h' (w143035 hx'.2.2.1)
    (w359708.w423538 w359708.w413883 (empty_subset _))
  have w579418 : (s.w809305 fun x => x.add w142571.v665726) = s := by simp only [w404291, w911996.w809305]
  have w573381 : (s.w809305 fun x => x.add x').v225906 (v349236 (I' ∪ I₂) E) := ⟨fun i => w535423 (hs.1 i) hx', hs.2⟩
  rw [w579418] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.w168369 (w772941 w573381 hs')).sub (Φ.w168369 (w772941 hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end w357961.v174784
