import Mathlib
import R.M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

variable {α : Type*}

def v242878 (E : List α) (j : ℕ) : List α :=
  match E[j]? with
  | some a => a :: E.eraseIdx j
  | none => E

theorem w553888 (E : List α) (j : ℕ) (hj : j < E.length) :
    v242878 E j = (E[j]'hj) :: E.eraseIdx j := by
  simp [v242878, List.getElem?_eq_getElem hj]

theorem w018052 (E : List α) (j : ℕ) (hj : j < E.length) :
    (v242878 E j).length = E.length := by
  rw [w553888 E j hj, List.length_cons,
    List.length_eraseIdx_add_one hj]

def w051259 (j : ℕ) : ℕ → ℕ
  | 0 => j
  | (i + 1) => if i < j then i else i + 1

theorem w801884 (j : ℕ) : w051259 j 0 = j := rfl

theorem w026717 (j i : ℕ) : w051259 j (i + 1) = if i < j then i else i + 1 := rfl

theorem w572551 (j : ℕ) : Function.Injective (w051259 j) := by
  intro a b hab
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ i =>
      exfalso
      simp only [w051259] at hab
      split_ifs at hab <;> omega
  | succ i =>
    cases b with
    | zero =>
      exfalso
      simp only [w051259] at hab
      split_ifs at hab <;> omega
    | succ i' =>
      simp only [w051259] at hab
      split_ifs at hab <;> omega

theorem w949066 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) : w051259 j i < E.length := by
  cases i with
  | zero => exact hj
  | succ n =>
    show (if n < j then n else n + 1) < E.length
    split <;> omega

theorem w188217 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < (v242878 E j).length) :
    (v242878 E j)[i]'hi =
      E[w051259 j i]'(w949066 E j hj i (by
        rw [w018052 E j hj] at hi; exact hi)) := by
  have hi' : i < E.length := by rw [w018052 E j hj] at hi; exact hi
  have hlt : w051259 j i < E.length := w949066 E j hj i hi'
  have key : (v242878 E j)[i]? = E[w051259 j i]? := by
    rw [w553888 E j hj]
    cases i with
    | zero =>
      rw [List.getElem?_cons_zero, w801884, List.getElem?_eq_getElem hj]
    | succ m =>
      rw [List.getElem?_cons_succ, w026717]
      by_cases hm : m < j
      · rw [if_pos hm]
        simp [List.getElem?_eraseIdx_of_lt, hm]
      · rw [if_neg hm]
        have hm' : j ≤ m := by omega
        simp [List.getElem?_eraseIdx_of_ge, hm']
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt] at key
  exact Option.some.inj key

def w132478 (j : ℕ) (i : ℕ) : ℕ := if i = j then 0 else if i < j then i + 1 else i

theorem w127517 (j : ℕ) : w132478 j j = 0 := by
  simp [w132478]

theorem w412588 (j : ℕ) : Function.Injective (w132478 j) := by
  intro a b hab
  simp only [w132478] at hab
  split_ifs at hab <;> omega

theorem w260570 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ) (hi : i < E.length) :
    w132478 j i < (v242878 E j).length := by
  rw [w018052 E j hj]
  show (if i = j then 0 else if i < j then i + 1 else i) < E.length
  split_ifs <;> omega

theorem w157245 (E : List α) (j : ℕ) (hj : j < E.length) (i : ℕ)
    (hi : i < E.length) :
    E[i]'hi = (v242878 E j)[w132478 j i]'(w260570 E j hj i hi) := by
  rcases lt_trichotomy i j with h | h | h
  · have hb : w132478 j i = i + 1 := by
      simp only [w132478]
      split_ifs <;> omega
    simp [w553888 E j hj, hb, List.getElem_eraseIdx_of_lt, h]
  · subst h
    simp only [w553888 E _ hj, w127517, List.getElem_cons_zero]
  · have hb : w132478 j i = i := by
      simp only [w132478]
      split_ifs <;> omega
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hjk : j ≤ k := by omega
    simp [w553888 E j hj, hb, List.getElem_eraseIdx_of_ge, hjk]

theorem w187200 (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ v242878 E j) : D ∈ E := by
  rw [w553888 E j hj] at hD
  rcases List.mem_cons.mp hD with h1 | h2
  · subst h1
    simp
  · exact List.mem_of_mem_eraseIdx h2

private theorem w203785 {β : Type*} (l : List β) (j : ℕ) (a : β)
    (ha : a ∈ l) : l[j]? = some a ∨ a ∈ l.eraseIdx j := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  exact (eq_or_ne i j).imp (fun h => by rw [← h]; exact hi)
    (fun h => List.mem_eraseIdx_iff_getElem?.2 ⟨i, h, hi⟩)

theorem w643003 (E : List α) (j : ℕ) (hj : j < E.length) (D : α)
    (hD : D ∈ E) : D ∈ v242878 E j := by
  rw [w553888 E j hj]
  rcases w203785 E j D hD with h | h
  · rw [List.getElem?_eq_getElem hj] at h
    have w214820 : (E[j]'hj) = D := Option.some.inj h
    rw [w214820]
    exact List.mem_cons.mpr (Or.inl rfl)
  · exact List.mem_cons.mpr (Or.inr h)

theorem w875021 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (a : ℕ → Option (Fin m))
    (E E' : List X.IdealSheafData) (σ : ℕ → ℕ)
    (hinj : Function.Injective σ)
    (hlt : ∀ i, i < E'.length → σ i < E.length)
    (w214820 : ∀ i, ∀ h : i < E'.length, (E'[i]'h) = E[σ i]'(hlt i h))
    (hainj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ i, ∀ h : i < E.length, a i = none → w360251 (E[i]'h) U = ⊤)
    (hsome : ∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
      w360251 (E[i]'h) U = c.w230504 {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        (a ∘ σ) i = some t → (a ∘ σ) j = some t → i = j) ∧
      (∀ i, ∀ h : i < E'.length, (a ∘ σ) i = none → w360251 (E'[i]'h) U = ⊤) ∧
      (∀ i, ∀ h : i < E'.length, ∀ t : Fin m, (a ∘ σ) i = some t →
        w360251 (E'[i]'h) U = c.w230504 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t w571671 w268762
    simp only [Function.comp_apply] at w571671 w268762
    exact hinj (hainj (σ i) (hlt i hi) (σ j) (hlt j hj) t w571671 w268762)
  · intro i h hn
    simp only [Function.comp_apply] at hn
    rw [w214820 i h]
    exact hnone (σ i) (hlt i h) hn
  · intro i h t ht
    simp only [Function.comp_apply] at ht
    rw [w214820 i h]
    exact hsome (σ i) (hlt i h) t ht

theorem w581863 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : w059955 p E) :
    w059955 p (v242878 E j) := by
  refine ⟨?_, ?_⟩
  · intro D hD
    exact hE.1 D (w187200 E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    have hlen : (v242878 E j).length = E.length := w018052 E j hj
    have hlt : ∀ i, i < (v242878 E j).length → w051259 j i < E.length := by
      intro i hi
      refine w949066 E j hj i ?_
      rw [hlen] at hi
      exact hi
    have w214820 : ∀ i, ∀ h : i < (v242878 E j).length,
        ((v242878 E j)[i]'h) = E[w051259 j i]'(hlt i h) :=
      fun i h => w188217 E j hj i h
    obtain ⟨w456038, w475049, w303567⟩ := w875021 c a E (v242878 E j) (w051259 j)
      (w572551 j) hlt w214820 h1 h2 h3
    exact ⟨U, hxU, m, c, a ∘ w051259 j, w456038, w475049, w303567⟩

theorem w333460 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (j : ℕ)
    (hj : j < E.length) (hE : w059955 p (v242878 E j)) :
    w059955 p E := by
  obtain ⟨w387345, w167635⟩ := hE
  refine ⟨?_, ?_⟩
  · intro D hD
    exact w387345 D (w643003 E j hj D hD)
  · intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := w167635 x
    refine ⟨U, hxU, m, c, a ∘ w132478 j, ?_, ?_, ?_⟩
    · intro i hi i' hi' t hti w829122
      have hb := h1 (w132478 j i) (w260570 E j hj i hi) (w132478 j i')
        (w260570 E j hj i' hi') t hti w829122
      exact w412588 j hb
    · intro i hi hnone
      rw [w157245 E j hj i hi]
      exact h2 (w132478 j i) (w260570 E j hj i hi) hnone
    · intro i hi t hsome
      rw [w157245 E j hj i hi]
      exact h3 (w132478 j i) (w260570 E j hj i hi) t hsome

theorem w409017 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (w512847 : w537593 p Z E) :
    w537593 p Z (v242878 E j) := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, hZU⟩ := w512847 x hx
  have hlt : ∀ i, i < (v242878 E j).length → w051259 j i < E.length := by
    intro i hi
    rw [w018052 E j hj] at hi
    exact w949066 E j hj i hi
  have w214820 : ∀ i, ∀ h : i < (v242878 E j).length,
      ((v242878 E j)[i]'h) = E[w051259 j i]'(hlt i h) := by
    intro i h
    exact w188217 E j hj i h
  obtain ⟨w087246, w105579, w358612⟩ :=
    w875021 c a E (v242878 E j) (w051259 j) (w572551 j)
      hlt w214820 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ w051259 j, S, w087246, w105579, w358612, hZU⟩

theorem w919721 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    (E : List X.IdealSheafData) (j : ℕ) (hj : j < E.length)
    (w512847 : w537593 p Z (v242878 E j)) :
    w537593 p Z E := by
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := w512847 x hx
  have hlt : ∀ i, i < E.length → w132478 j i < (v242878 E j).length :=
    fun i hi => w260570 E j hj i hi
  have w214820 : ∀ i, ∀ h : i < E.length,
      (E[i]'h) = (v242878 E j)[w132478 j i]'(hlt i h) :=
    fun i h => w157245 E j hj i h
  obtain ⟨w456038, w475049, w303567⟩ := w875021 c a (v242878 E j) E (w132478 j)
    (w412588 j) hlt w214820 h1 h2 h3
  exact ⟨U, hxU, m, c, a ∘ w132478 j, S, w456038, w475049, w303567, h4⟩

end w947660
