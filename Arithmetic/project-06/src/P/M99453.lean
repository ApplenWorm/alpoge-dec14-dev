module

public import Mathlib

@[expose] public section

namespace w357961.w694434

variable {V : Type*} [AddCommGroup V]

def w716136 (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem w716136.v067215 {S : AddSubmonoid (V × ℝ)} (hS : w716136 S) :
    ∃ M, S ≤ M ∧ Maximal w716136 M := by
  refine zorn_le_nonempty₀ {M | w716136 M} (fun C hC hchain M hM => ?_) S hS
  refine ⟨sSup C, fun t ht => ?_, fun N hN => le_sSup hN⟩
  obtain ⟨N, hN, w187204⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨M, hM⟩ hchain.directedOn).1 ht
  exact hC hN t w187204

theorem w027651 {M : AddSubmonoid (V × ℝ)} (hM : Maximal w716136 M) {x : V × ℝ} (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have w169087 : ¬ w716136 (M ⊔ AddSubmonoid.multiples x) := fun h =>
    hx (hM.le_of_ge h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.mem_multiples x)))
  simp only [w716136, not_forall, not_le] at w169087
  obtain ⟨ε, hmem, hε⟩ := w169087
  obtain ⟨s, hs, y, ⟨k, rfl⟩, hsum⟩ := AddSubmonoid.mem_sup.1 hmem
  refine ⟨s, hs, k, Nat.pos_of_ne_zero ?_, ε, hε, hsum⟩
  rintro rfl
  have hs0 : s = (0, ε) := by simpa using hsum
  exact absurd (hM.prop ε (hs0 ▸ hs)) (not_le.2 hε)

theorem w047722 {M : AddSubmonoid (V × ℝ)} (hM : Maximal w716136 M) (x : V × ℝ) : x ∈ M ∨ -x ∈ M := by
  by_contra hnot
  obtain ⟨hx, hx'⟩ := not_or.1 hnot
  obtain ⟨s, hs, k, hk, ε, hε, h⟩ := w027651 hM hx
  obtain ⟨s', hs', k', hk', ε', hε', h'⟩ := w027651 hM hx'
  have hsum : k' • s + k • s' = (0, k' * ε + k * ε') := by
    calc k' • s + k • s' = k' • (s + k • x) + k • (s' + k' • -x) := by
          rw [smul_add, smul_add, smul_neg, smul_neg, smul_comm k k' x]; abel
      _ = (0, k' * ε + k * ε') := by rw [h, h']; simp
  have hle := hM.prop _ (hsum ▸ M.add_mem (M.nsmul_mem hs k') (M.nsmul_mem hs' k))
  have hpos : (0 : ℝ) < k' * ε + k * ε' := by positivity
  exact absurd hle (not_le.2 hpos)

theorem w716136.v754272 {M : AddSubmonoid (V × ℝ)} (hM : w716136 M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using M.add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : w716136 M) (w264725 : ∀ v, ∃ t, (v, t) ∈ M)
include hM w264725

theorem w610165 {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := w264725 (-v)
  exact le_csSup ⟨-t', fun u hu => by linarith [hM.v754272 hu ht']⟩ h

omit hM in
theorem w351029 {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  have w573381 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le (w264725 v) fun t ht => by linarith [h t t' ht ht']
  have hw : top M w ≤ r - top M v := csSup_le (w264725 w) fun t' ht' => by linarith [w573381 t' ht']
  linarith

theorem w917136 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  w351029 w264725 fun _ _ h h' => w610165 hM w264725 (M.add_mem h h')

end Top

theorem w318700 {M : AddSubmonoid (V × ℝ)} (hM : Maximal w716136 M) (w264725 : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 := w351029 w264725 fun _ _ h h' => hM.prop.v754272 h h'
  have w112245 : -top M (-v) ≤ top M v := by
    refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    rcases w047722 hM (v, t) with h | h
    · exact absurd (w610165 hM.prop w264725 h) (not_le.2 ht)
    · linarith [w610165 hM.prop w264725 (v := -v) (t := -t) h]
  linarith

theorem w716136.w872582 {S : AddSubmonoid (V × ℝ)} (hS : w716136 S) (w264725 : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.v067215
  have w259793 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (w264725 v).imp fun t ht => hSM ht
  have w081924 : ∀ v w, top M (v + w) = top M v + top M w := fun v w => by
    have h₁ := w917136 hM.prop w259793 v w
    have h₂ := w917136 hM.prop w259793 (-v) (-w)
    rw [← neg_add, w318700 hM w259793, w318700 hM w259793, w318700 hM w259793] at h₂
    linarith
  exact ⟨AddMonoidHom.mk' (top M) w081924, fun v t h => w610165 hM.prop w259793 (hSM h)⟩

end w357961.w694434
