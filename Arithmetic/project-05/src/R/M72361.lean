import Mathlib
import R.M86799
import R.M73645
import R.M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

variable {X : Scheme.{u}} {k : Type u} [Field k]

noncomputable def w265407 (E : List X.IdealSheafData) : List X.IdealSheafData :=
  E.filter (fun D => @decide (D ≠ ⊤) (Classical.propDecidable _))

private theorem w318949 : w265407 ([] : List X.IdealSheafData) = [] := rfl

private theorem w234547 (D : X.IdealSheafData) (T : List X.IdealSheafData)
    (h : D ≠ ⊤) : w265407 (D :: T) = D :: w265407 T := by
  simp [w265407, h]

private theorem w837390 (T : List X.IdealSheafData) :
    w265407 ((⊤ : X.IdealSheafData) :: T) = w265407 T := by
  simp [w265407]

private theorem w494186 {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (h : D ∈ w265407 E) : D ∈ E := by
  simp only [w265407, List.mem_filter] at h
  exact h.1

private theorem w294323 {D : X.IdealSheafData} {E : List X.IdealSheafData}
    (hD : D ∈ E) (h : D ≠ ⊤) : D ∈ w265407 E := by
  simp only [w265407, List.mem_filter]
  exact ⟨hD, by simpa using h⟩

private def w293152 (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i

private def w812299 (g₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => g₀ i + 1

private theorem w891302 (n : ℕ) :
    ∀ (E E' : List X.IdealSheafData),
    E.length + E'.length ≤ n → w265407 E' = w265407 E →
    ∃ g : ℕ → ℕ,
      (∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?) ∧
      (∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
        g i = g j → i = j) := by
  induction n with
  | zero =>
    intro E E' hlen _
    have h0 : E'.length = 0 := by omega
    exact ⟨id, fun i hi _ => absurd hi (by omega), fun i j hi _ _ _ _ => absurd hi (by omega)⟩
  | succ n ih =>
    intro E E' hlen w494584
    cases E' with
    | nil =>
      exact ⟨id, fun i hi _ => absurd hi (by simp), fun i j hi _ _ _ _ => absurd hi (by simp)⟩
    | cons D T' =>
      by_cases hD : D = ⊤
      · subst hD
        rw [w837390] at w494584
        have hlen' : E.length + T'.length ≤ n := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨g₀, h1, h2⟩ := ih E T' hlen' w494584
        refine ⟨w293152 g₀, ?_, ?_⟩
        · intro i hi w713276
          cases i with
          | zero => simp at w713276
          | succ i =>
            simp only [List.getElem?_cons_succ] at w713276
            simp only [List.length_cons] at hi
            simp only [w293152, List.getElem?_cons_succ]
            exact h1 i (by omega) w713276
        · intro i j hi hj hni hnj hgij
          cases i with
          | zero => simp at hni
          | succ i =>
            cases j with
            | zero => simp at hnj
            | succ j =>
              have e1 : w293152 g₀ (i + 1) = g₀ i := rfl
              have e2 : w293152 g₀ (j + 1) = g₀ j := rfl
              have hij : g₀ i = g₀ j := by omega
              simp only [List.getElem?_cons_succ] at hni hnj
              simp only [List.length_cons] at hi hj
              have := h2 i j (by omega) (by omega) hni hnj hij
              omega
      · rw [w234547 D T' hD] at w494584
        cases E with
        | nil =>
          rw [w318949] at w494584
          exact absurd w494584 (List.cons_ne_nil _ _)
        | cons C T =>
          by_cases hC : C = ⊤
          · subst hC
            rw [w837390] at w494584
            have hlen' : T.length + (D :: T').length ≤ n := by
              simp only [List.length_cons] at hlen ⊢
              omega
            have w072708 : w265407 (D :: T') = w265407 T := by
              rw [w234547 D T' hD]
              exact w494584
            obtain ⟨g₀, h1, h2⟩ := ih T (D :: T') hlen' w072708
            refine ⟨fun i => g₀ i + 1, ?_, ?_⟩
            · intro i hi w713276
              obtain ⟨ha, hb⟩ := h1 i hi w713276
              refine ⟨by simp only [List.length_cons]; omega, ?_⟩
              simpa using hb
            · intro i j hi hj hni hnj hgij
              have w541463 : g₀ i + 1 = g₀ j + 1 := hgij
              exact h2 i j hi hj hni hnj (by omega)
          · rw [w234547 C T hC] at w494584
            simp only [List.cons.injEq] at w494584
            obtain ⟨w134881, w414016⟩ := w494584
            have hlen' : T.length + T'.length ≤ n := by
              simp only [List.length_cons] at hlen
              omega
            obtain ⟨g₀, h1, h2⟩ := ih T T' hlen' w414016
            refine ⟨w812299 g₀, ?_, ?_⟩
            · intro i hi w713276
              cases i with
              | zero =>
                simp only [w812299]
                refine ⟨by simp, ?_⟩
                simp [w134881]
              | succ i =>
                simp only [List.getElem?_cons_succ] at w713276
                simp only [List.length_cons] at hi
                obtain ⟨ha, hb⟩ := h1 i (by omega) w713276
                simp only [w812299, List.getElem?_cons_succ]
                exact ⟨by simp only [List.length_cons]; omega, hb⟩
            · intro i j hi hj hni hnj hgij
              cases i with
              | zero =>
                cases j with
                | zero => rfl
                | succ j =>
                  have e1 : w812299 g₀ 0 = 0 := rfl
                  have e2 : w812299 g₀ (j + 1) = g₀ j + 1 := rfl
                  omega
              | succ i =>
                cases j with
                | zero =>
                  have e1 : w812299 g₀ 0 = 0 := rfl
                  have e2 : w812299 g₀ (i + 1) = g₀ i + 1 := rfl
                  omega
                | succ j =>
                  have e1 : w812299 g₀ (i + 1) = g₀ i + 1 := rfl
                  have e2 : w812299 g₀ (j + 1) = g₀ j + 1 := rfl
                  have hij : g₀ i = g₀ j := by omega
                  simp only [List.getElem?_cons_succ] at hni hnj
                  simp only [List.length_cons] at hi hj
                  have := h2 i j (by omega) (by omega) hni hnj hij
                  omega

open Classical in
private def w470371 {m : ℕ} (E' : List X.IdealSheafData) (a : ℕ → Option (Fin m))
    (g : ℕ → ℕ) : ℕ → Option (Fin m) :=
  fun i => if E'[i]? = some ⊤ then none else a (g i)

private theorem w968299 {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? = some ⊤) :
    w470371 E' a g i = none := by
  simp [w470371, h]

private theorem w464865 {m : ℕ} (E' : List X.IdealSheafData)
    (a : ℕ → Option (Fin m)) (g : ℕ → ℕ) (i : ℕ) (h : E'[i]? ≠ some ⊤) :
    w470371 E' a g i = a (g i) := by
  simp [w470371, h]

private theorem w269473 {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (E E' : List X.IdealSheafData) (a : ℕ → Option (Fin m)) (g : ℕ → ℕ)
    (hg1 : ∀ i, i < E'.length → E'[i]? ≠ some ⊤ → g i < E.length ∧ E[g i]? = E'[i]?)
    (hg2 : ∀ i j, i < E'.length → j < E'.length → E'[i]? ≠ some ⊤ → E'[j]? ≠ some ⊤ →
      g i = g j → i = j)
    (hinj : ∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j)
    (hnone : ∀ (i : ℕ) (hi : i < E.length), a i = none → w360251 E[i] U = ⊤)
    (hsome : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      w360251 E[i] U = c.w230504 {t}) :
    (∀ i < E'.length, ∀ j < E'.length, ∀ t : Fin m,
        w470371 E' a g i = some t → w470371 E' a g j = some t → i = j) ∧
      (∀ (i : ℕ) (hi : i < E'.length), w470371 E' a g i = none →
        w360251 E'[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < E'.length) (t : Fin m), w470371 E' a g i = some t →
        w360251 E'[i] U = c.w230504 {t}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj t hti w271128
    have hni : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [w968299 E' a g i hc] at hti
      simp at hti
    have hnj : E'[j]? ≠ some ⊤ := by
      intro hc
      rw [w968299 E' a g j hc] at w271128
      simp at w271128
    rw [w464865 E' a g i hni] at hti
    rw [w464865 E' a g j hnj] at w271128
    obtain ⟨hgi, -⟩ := hg1 i hi hni
    obtain ⟨w163131, -⟩ := hg1 j hj hnj
    exact hg2 i j hi hj hni hnj (hinj (g i) hgi (g j) w163131 t hti w271128)
  · intro i hi hn
    by_cases hc : E'[i]? = some ⊤
    · have he : E'[i] = ⊤ := by
        rw [List.getElem?_eq_getElem hi] at hc
        exact Option.some_inj.mp hc
      rw [he]
      exact Scheme.IdealSheafData.comap_top U.ι
    · rw [w464865 E' a g i hc] at hn
      obtain ⟨hgi, hb⟩ := hg1 i hi hc
      have he : E[g i] = E'[i] := by
        rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
        exact Option.some_inj.mp hb
      rw [← he]
      exact hnone (g i) hgi hn
  · intro i hi t hti
    have hc : E'[i]? ≠ some ⊤ := by
      intro hc
      rw [w968299 E' a g i hc] at hti
      simp at hti
    rw [w464865 E' a g i hc] at hti
    obtain ⟨hgi, hb⟩ := hg1 i hi hc
    have he : E[g i] = E'[i] := by
      rw [List.getElem?_eq_getElem hgi, List.getElem?_eq_getElem hi] at hb
      exact Option.some_inj.mp hb
    rw [← he]
    exact hsome (g i) hgi t hti

theorem w026240 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] :
    w208929 p (⊤ : X.IdealSheafData) := by
  refine w426211 (p := p) ⊤ ?_
  intro x
  obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := w313078 p x
  exact ⟨U, hxU, m, c, Or.inl (Scheme.IdealSheafData.comap_top U.ι)⟩

theorem w915314 (p : X ⟶ Spec (CommRingCat.of k))
    (E E' : List X.IdealSheafData) (h : w265407 E = w265407 E') (x : X)
    (hE : w914489 p E x) : w914489 p E' x := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hE.w196662
  obtain ⟨g, hg1, hg2⟩ :=
    w891302 (E.length + E'.length) E E' le_rfl h.symm
  obtain ⟨w456038, w475049, w303567⟩ := w269473 c E E' a g hg1 hg2 hinj hnone hsome
  exact w418904 ⟨U, hxU, m, c, w470371 E' a g, w456038, w475049, w303567⟩

theorem w949399 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (E E' : List X.IdealSheafData)
    (h : w265407 E = w265407 E') (hE : w059955 p E) :
    w059955 p E' := by
  rw [w992416] at hE ⊢
  obtain ⟨w387345, hpos⟩ := hE
  refine ⟨?_, fun x => w915314 p E E' h x (hpos x)⟩
  intro D hD
  by_cases w378312 : D = ⊤
  · rw [w378312]
    exact w026240 p
  · have h1 : D ∈ w265407 E' := w294323 hD w378312
    rw [← h] at h1
    exact w387345 D (w494186 h1)

theorem w958697 (p : X ⟶ Spec (CommRingCat.of k))
    (Z : X.IdealSheafData) (E E' : List X.IdealSheafData)
    (h : w265407 E = w265407 E') (hE : w537593 p Z E) :
    w537593 p Z E' := by
  obtain ⟨g, hg1, hg2⟩ :=
    w891302 (E.length + E'.length) E E' le_rfl h.symm
  refine w954014 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, w512847⟩ := hE.w196662 hx
  obtain ⟨w456038, w475049, w303567⟩ := w269473 c E E' a g hg1 hg2 hinj hnone hsome
  exact ⟨U, hxU, m, c, w470371 E' a g, S, w456038, w475049, w303567, w512847⟩

end w947660
