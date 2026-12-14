import P.M28213

noncomputable section

open Set Polynomial

namespace w439130.w705092.w494574.w561867
open w823593

private lemma w276731 {D : ℕ} (R : v352400 D) (b : v114827 D) : Function.Injective (R.y b) := by
  intro p q h
  apply (R.sorted b).injective
  simp [h]

private lemma w569602 {D : ℕ} (y : Fin D → ℂ) (z : ℂ) :
    (∏ p, (X - C (y p))).eval z = 0 ↔ ∃ p, y p = z := by
  rw [eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma w255073 {D e n : ℕ} {y : Fin D → ℂ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ∏ p, (X - C (y p)) = (∏ i, (X - C (a i))) * ∏ l, (X - C (x l))) (z : ℂ) :
    (∃ p, y p = z) ↔ (∃ i, a i = z) ∨ ∃ l, x l = z := by
  rw [← w569602, h, eval_mul, mul_eq_zero, w569602, w569602]

private lemma w476763 {e n : ℕ} {a : Fin e → ℂ} {x : Fin n → ℂ}
    (h : ((∏ i, (X - C (a i))) * ∏ l, (X - C (x l))).Separable) (i : Fin e) (l : Fin n) :
    a i ≠ x l := by
  intro w425870
  obtain ⟨f, g, hfg⟩ := h.isCoprime
  have h1 := congrArg (eval (a i)) hfg
  have ha : (∏ i, (X - C (a i))).eval (a i) = 0 := (w569602 a _).2 ⟨i, rfl⟩
  have hx : (∏ l, (X - C (x l))).eval (a i) = 0 := (w569602 x _).2 ⟨l, w425870.symm⟩
  simp [eval_add, eval_mul, ha, hx] at h1

theorem w711878 : w740612 := by
  intro hc hj w573381 k d n hk w453312
  classical
  obtain ⟨R⟩ := hc.w547772 (d + 2)
  obtain ⟨R'⟩ := hc.w547772 (d + n + 2)
  obtain ⟨S⟩ := hc.w348956 k (d + 2) hk
  choose ε hε using fun u : w823593.w767388 k (d + 2) => hc.w507186 k d R S u hk
  have hjl := hj k (d + 2) n (d + n + 2) hk (by omega)
  let joined : w514595 k (d + 2) n → v114827 (d + n + 2) := fun u => ⟨w802733 _ u.1, (hjl.2 u.1).2.1 u.2⟩
  have w728137 : ∀ u : w514595 k (d + 2) n, ∏ p, (X - C (R'.y (joined u) p)) =
      (∏ i, (X - C (R.y u.w482450.v717013 i))) * ∏ l, (X - C ((u.1.2 l).1)) := by
    intro u
    have h1 : v730958 (joined u).1 = _ := R'.prod (joined u)
    have h2 : v730958 u.1.1.2 = _ := R.prod u.w482450.v717013
    rw [← h1, ← h2]
    exact (hjl.2 u.1).1
  have hsep : ∀ u : w514595 k (d + 2) n,
      ((∏ i, (X - C (R.y u.w482450.v717013 i))) * ∏ l, (X - C ((u.1.2 l).1))).Separable := by
    intro u
    rw [← w728137 u, ← R'.prod (joined u)]
    exact (joined u).2
  have w026387 : ∀ (u : w514595 k (d + 2) n) i, ∃ p, R'.y (joined u) p = R.y u.w482450.v717013 i :=
    fun u i => (w255073 (w728137 u) _).2 (Or.inl ⟨i, rfl⟩)
  have w403467 : ∀ (u : w514595 k (d + 2) n) l, ∃ p, R'.y (joined u) p = (u.1.2 l).1 :=
    fun u l => (w255073 (w728137 u) _).2 (Or.inr ⟨l, rfl⟩)
  choose j₀ w095346 using w026387
  choose m hm using w403467
  have hmono : ∀ u, StrictMono (j₀ u) := by
    intro u i i' hii'
    have := R.sorted u.w482450.v717013 hii'
    simp only at this
    rw [← w095346 u i, ← w095346 u i'] at this
    exact (R'.sorted (joined u)).lt_iff_lt.1 this
  choose w944199 hvx using fun (u : w514595 k (d + 2) n) l =>
    (w573381 k (d + 2) S u.1.1 hk (u.1.2 l) (u.2.2.1 l)).1.exists
  let ε' : w514595 k (d + 2) n → Fin (d + n + 2) → Sym2 (Fin k) := fun u p =>
    if h : ∃ i, j₀ u i = p then ε u.w482450 h.choose
    else if h' : ∃ l, m u l = p then s(w944199 u h'.choose, w944199 u h'.choose) else s(⟨0, hk⟩, ⟨0, hk⟩)
  have hjm : ∀ u i l, j₀ u i ≠ m u l := by
    intro u i l h
    apply w476763 (hsep u) i l
    rw [← w095346, ← hm, h]
  have w942979 : ∀ u, Function.Injective (m u) := by
    intro u l l' h
    apply u.2.2.2
    simp only [← hm, h]
  have w530255 : ∀ u i, ε' u (j₀ u i) = ε u.w482450 i := by
    intro u i
    have h : ∃ i', j₀ u i' = j₀ u i := ⟨i, rfl⟩
    simp only [ε', h, ↓reduceDIte]
    rw [(hmono u).injective h.choose_spec]
  have w413738 : ∀ u l, ε' u (m u l) = s(w944199 u l, w944199 u l) := by
    intro u l
    have h : ¬∃ i, j₀ u i = m u l := fun ⟨i, hi⟩ => hjm u i l hi
    have h' : ∃ l', m u l' = m u l := ⟨l, rfl⟩
    simp only [ε', h, h', ↓reduceDIte]
    rw [w942979 u h'.choose_spec]
  refine ⟨{
    R := R, S := S, ε := ε, edges := hε, pos := hk, w236986 := w453312, R' := R', «all» := joined,
    all_eq := fun u => rfl, j := fun u => OrderEmbedding.ofStrictMono (j₀ u) (hmono u), m := m,
    ε' := ε', branch := fun u i => w095346 u i, point := ?_, cover := ?_, extend := ?_ }⟩
  · intro u l
    exact ⟨hm u l, w944199 u l, hvx u l, w413738 u l⟩
  · intro u p
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range]
    constructor
    · intro hp
      rcases (w255073 (w728137 u) (R'.y (joined u) p)).1 ⟨p, rfl⟩ with ⟨i, hi⟩ | ⟨l, hl⟩
      · exact absurd ⟨i, w276731 R' _ ((w095346 u i).trans hi)⟩ hp
      · exact ⟨l, w276731 R' _ ((hm u l).trans hl)⟩
    · rintro ⟨l, rfl⟩ ⟨i, hi⟩
      exact hjm u i l hi
  · intro u
    refine ⟨fun i => ⟨w530255 u i, (hε u.w482450).1.1 i⟩, ?_⟩
    intro p hp
    simp only [OrderEmbedding.coe_ofStrictMono, mem_range] at hp
    by_cases h' : ∃ l, m u l = p
    · obtain ⟨l, rfl⟩ := h'
      rw [w413738]
      exact Sym2.mk_isDiag_iff.2 rfl
    · simp only [ε', hp, h', ↓reduceDIte]
      exact Sym2.mk_isDiag_iff.2 rfl

end w439130.w705092.w494574.w561867
