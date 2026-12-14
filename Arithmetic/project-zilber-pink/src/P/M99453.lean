module

public import Mathlib

@[expose] public section

namespace w357961.w694434

variable {V : Type*} [AddCommGroup V]

def w716136 (S : AddSubmonoid (V × ℝ)) : Prop := ∀ t : ℝ, ((0 : V), t) ∈ S → t ≤ 0

theorem w716136.v067215 {S : AddSubmonoid (V × ℝ)} (hS : w716136 S) :
    ∃ M, S ≤ M ∧ Maximal w716136 M := by
  refine zorn_le_nonempty₀ {M : AddSubmonoid (V × ℝ) | w716136 M} ?_ S hS
  intro c hc hch N hN
  refine ⟨sSup c, fun t ht => ?_, fun _ hP => le_sSup hP⟩
  obtain ⟨P, hP, htP⟩ := (AddSubmonoid.mem_sSup_of_directedOn ⟨N, hN⟩ hch.directedOn).1 ht
  exact hc hP t htP

theorem w027651 {M : AddSubmonoid (V × ℝ)} (hM : Maximal w716136 M) {x : V × ℝ}
    (hx : x ∉ M) :
    ∃ s ∈ M, ∃ k : ℕ, 0 < k ∧ ∃ ε : ℝ, 0 < ε ∧ s + k • x = (0, ε) := by
  have hng : ¬ w716136 (M ⊔ AddSubmonoid.closure {x}) := fun h =>
    hx (hM.2 h le_sup_left (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)))
  simp only [w716136, not_forall, not_le] at hng
  obtain ⟨t, ht, hpos⟩ := hng
  obtain ⟨s, hs, y, hy, hsum⟩ := AddSubmonoid.mem_sup.1 ht
  obtain ⟨k, rfl⟩ := AddSubmonoid.mem_closure_singleton.1 hy
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [zero_smul, add_zero] at hsum
    exact absurd (hM.1 t (hsum ▸ hs)) (not_le.2 hpos)
  · exact ⟨s, hs, k, hk, t, hpos, hsum⟩

theorem w047722 {M : AddSubmonoid (V × ℝ)} (hM : Maximal w716136 M) (x : V × ℝ) :
    x ∈ M ∨ -x ∈ M := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨s, hs, k, hk, ε, hε, h1⟩ := w027651 hM hc.1
  obtain ⟨s', hs', k', hk', ε', hε', h2⟩ := w027651 hM hc.2
  have hmem : k' • s + k • s' ∈ M := add_mem (nsmul_mem hs _) (nsmul_mem hs' _)
  have heq : k' • s + k • s' = ((0 : V), (k' * ε + k * ε' : ℝ)) := by
    have : k' • (s + k • x) + k • (s' + k' • -x) = k' • s + k • s' := by
      simp only [smul_add, smul_neg]
      rw [smul_comm k' k x]
      abel
    rw [← this, h1, h2]
    ext <;> simp
  have hle := hM.1 _ (heq ▸ hmem)
  have w578897 : (0 : ℝ) < k := by exact_mod_cast hk
  have w053627 : (0 : ℝ) < k' := by exact_mod_cast hk'
  nlinarith [mul_pos w053627 hε, mul_pos w578897 hε']

theorem w716136.v754272 {M : AddSubmonoid (V × ℝ)} (hM : w716136 M) {v : V} {t t' : ℝ}
    (h : (v, t) ∈ M) (h' : (-v, t') ∈ M) : t + t' ≤ 0 :=
  hM _ (by simpa using add_mem h h')

noncomputable def top (M : AddSubmonoid (V × ℝ)) (v : V) : ℝ := sSup {t | (v, t) ∈ M}

section Top

variable {M : AddSubmonoid (V × ℝ)} (hM : w716136 M) (w264725 : ∀ v, ∃ t, (v, t) ∈ M)
include hM w264725

theorem w610165 {v : V} {t : ℝ} (h : (v, t) ∈ M) : t ≤ top M v := by
  obtain ⟨t', ht'⟩ := w264725 (-v)
  exact le_csSup ⟨-t', fun s (hs : (v, s) ∈ M) => by linarith [hM.v754272 hs ht']⟩ h

omit hM in
theorem w351029 {v w : V} {r : ℝ} (h : ∀ t t', (v, t) ∈ M → (w, t') ∈ M → t + t' ≤ r) :
    top M v + top M w ≤ r := by
  obtain ⟨a, ha⟩ := w264725 v
  obtain ⟨b, hb⟩ := w264725 w
  have h1 : ∀ t', (w, t') ∈ M → top M v ≤ r - t' := fun t' ht' =>
    csSup_le ⟨a, ha⟩ fun t (ht : (v, t) ∈ M) => by linarith [h t t' ht ht']
  have h2 : top M w ≤ r - top M v :=
    csSup_le ⟨b, hb⟩ fun t' (ht' : (w, t') ∈ M) => by linarith [h1 t' ht']
  linarith

theorem w917136 (v w : V) : top M v + top M w ≤ top M (v + w) :=
  w351029 w264725 fun _ _ ht ht' => w610165 hM w264725 (add_mem ht ht')

end Top

theorem w318700 {M : AddSubmonoid (V × ℝ)} (hM : Maximal w716136 M)
    (w264725 : ∀ v, ∃ t, (v, t) ∈ M) (v : V) :
    top M (-v) = -top M v := by
  have hle : top M v + top M (-v) ≤ 0 :=
    w351029 w264725 fun _ _ ht ht' => hM.1.v754272 ht ht'
  refine le_antisymm (by linarith) (le_of_not_gt fun hlt => ?_)
  obtain ⟨t, h1, h2⟩ := exists_between (show top M v < -top M (-v) by linarith)
  rcases w047722 hM (v, t) with h | h
  · linarith [w610165 hM.1 w264725 h]
  · linarith [w610165 hM.1 w264725 (show (-v, -t) ∈ M from h)]

theorem w716136.w872582 {S : AddSubmonoid (V × ℝ)} (hS : w716136 S)
    (w264725 : ∀ v, ∃ t, (v, t) ∈ S) :
    ∃ f : V →+ ℝ, ∀ v t, (v, t) ∈ S → t ≤ f v := by
  obtain ⟨M, hSM, hM⟩ := hS.v067215
  have w896373 : ∀ v, ∃ t, (v, t) ∈ M := fun v => (w264725 v).imp fun _ h => hSM h
  have w081924 : ∀ v w, top M (v + w) = top M v + top M w := by
    intro v w
    have h1 := w917136 hM.1 w896373 v w
    have h2 := w917136 hM.1 w896373 (-v) (-w)
    rw [← neg_add, w318700 hM w896373, w318700 hM w896373, w318700 hM w896373] at h2
    linarith
  exact ⟨AddMonoidHom.mk' (top M) w081924, fun v t h => w610165 hM.1 w896373 (hSM h)⟩

end w357961.w694434
