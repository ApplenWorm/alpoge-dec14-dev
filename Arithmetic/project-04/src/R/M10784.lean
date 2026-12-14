import Mathlib
import R.M86799
import R.M67315
import R.M73645
import R.M97060

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private def w954896 (j i : ℕ) : ℕ := if i < j then i else i + 1

private theorem w325449 (j i : ℕ) : w954896 j i ≠ j := by
  unfold w954896
  split_ifs with h <;> omega

private theorem w992753 (j i i' : ℕ) (h : w954896 j i = w954896 j i') : i = i' := by
  unfold w954896 at h
  split_ifs at h <;> omega

private theorem w116292 {α : Type u} (l : List α) (j i : ℕ)
    (hi : i < (l.eraseIdx j).length) (hs : w954896 j i < l.length) :
    (l.eraseIdx j)[i]'hi = l[w954896 j i]'hs := by
  unfold w954896 at hs ⊢
  rw [List.getElem_eraseIdx]
  split <;> simp [*]

private def w478141 (m : ℕ) (S : Finset (Fin m)) (s : Fin m) : Option (Fin (m - S.card)) :=
  if hs : s ∈ S then none else some (Classical.choose (w695951 m S hs))

private theorem w123753 (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (h : w478141 m S s = none) : s ∈ S := by
  by_contra hs
  unfold w478141 at h
  rw [dif_neg hs] at h
  simp at h

private theorem w411234 (m : ℕ) (S : Finset (Fin m)) (s : Fin m)
    (u : Fin (m - S.card)) (h : w478141 m S s = some u) : w677404 m S u = s := by
  by_cases hs : s ∈ S
  · exfalso
    unfold w478141 at h
    rw [dif_pos hs] at h
    simp at h
  · unfold w478141 at h
    rw [dif_neg hs] at h
    have hu : Classical.choose (w695951 m S hs) = u := Option.some.inj h
    rw [← hu]
    exact Classical.choose_spec (w695951 m S hs)

private def w839976 {m : ℕ} (S : Finset (Fin m)) (j : ℕ) (a : ℕ → Option (Fin m))
    (i : ℕ) : Option (Fin (m - S.card)) :=
  (a (w954896 j i)).bind (w478141 m S)

private theorem w013181 {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (u : Fin (m - S.card))
    (h : w839976 S j a i = some u) : a (w954896 j i) = some (w677404 m S u) := by
  rcases hs : a (w954896 j i) with _ | s
  · exfalso
    unfold w839976 at h
    rw [hs] at h
    simp at h
  · have h' : w478141 m S s = some u := by
      unfold w839976 at h
      rw [hs] at h
      exact h
    rw [w411234 m S s u h']

private theorem w575630 {m : ℕ} (S : Finset (Fin m)) (j : ℕ)
    (a : ℕ → Option (Fin m)) (i : ℕ) (h : w839976 S j a i = none) :
    a (w954896 j i) = none ∨ ∃ s, a (w954896 j i) = some s ∧ s ∈ S := by
  rcases hs : a (w954896 j i) with _ | s
  · exact Or.inl rfl
  · refine Or.inr ⟨s, rfl, ?_⟩
    have h' : w478141 m S s = none := by
      unfold w839976 at h
      rw [hs] at h
      exact h
    exact w123753 m S s h'

theorem w332129 {Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (L : List Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (_ : x ∈ U) (m : ℕ) (c : w624375 q U m)
      (a : ℕ → Option (Fin m)),
      (∀ i < L.length, ∀ i' < L.length, ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < L.length), a i = none → w360251 L[i] U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < L.length) (t : Fin m),
        a i = some t → w360251 L[i] U = c.w230504 {t})) :
    w059955 q L := by
  refine (w992416 q L).mpr ⟨?_, fun x => w418904 (h x)⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine w426211 _ ?_
  intro x
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h x
  refine ⟨U, hxU, m, c, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (h2 i hi hai)
  · exact Or.inr ⟨t, h3 i hi t hai⟩

theorem w405699 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : w059955 p E)
    (j : ℕ) (hj : j < E.length) (z : ↥((E[j]'hj).subscheme)) :
    ∃ (U : ((E[j]'hj).subscheme).Opens) (_ : z ∈ U) (m : ℕ)
      (c : w624375 ((E[j]'hj).subschemeι ≫ p) U m) (a : ℕ → Option (Fin m)),
      (∀ i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ i' < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length,
        ∀ t : Fin m, a i = some t → a i' = some t → i = i') ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        a i = none →
          w360251 (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U = ⊤) ∧
      (∀ (i : ℕ) (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length)
        (t : Fin m), a i = some t →
          w360251 (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]) U =
            c.w230504 {t}) := by
  classical
  obtain ⟨-, hpos⟩ := (w992416 p E).mp hE
  have hx : (E[j]'hj).subschemeι.base z ∈ (E[j]'hj).support := by
    have hmem : (E[j]'hj).subschemeι.base z ∈ Set.range (E[j]'hj).subschemeι.base :=
      Set.mem_range_self z
    simpa using hmem
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos ((E[j]'hj).subschemeι.base z)).w196662
  obtain ⟨V, w221249, hxV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
  have hV : IsAffineOpen V := w221249
  rcases haj : a j with _ | t
  · refine absurd hx ?_
    refine AlgebraicGeometry.Scheme.IdealSheafData.w640278 _ ?_ hxU
    rw [← w830706]
    exact h2 j hj haj
  · have w525093 : z ∈ (E[j]'hj).subschemeι ⁻¹ᵁ V := hxV
    have w553982 : ∀ (i : ℕ) (hi : i < E.length), a i = none → w360251 (E[i]'hi) V = ⊤ :=
      fun i hi hn => w723250 _ hVU (h2 i hi hn)
    have w342985 : ∀ (i : ℕ) (hi : i < E.length) (s : Fin m), a i = some s →
        w360251 (E[i]'hi) V = (c.v243971 hVU).w230504 {s} :=
      fun i hi s w387345 => w575961 hVU c (E[i]'hi) {s} (h3 i hi s w387345)
    have w259312 : w360251 (E[j]'hj) V = (c.v243971 hVU).w230504 {t} := w342985 j hj t haj
    have hlen : ∀ i, i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length →
        w954896 j i < E.length := by
      intro i hi
      rw [List.length_map] at hi
      have h0 := List.length_eraseIdx_add_one hj
      unfold w954896
      split_ifs with hc <;> omega
    have helem : ∀ (i : ℕ)
        (hi : i < ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).length),
        ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)[i]'hi =
          (E[w954896 j i]'(hlen i hi)).comap (E[j]'hj).subschemeι := by
      intro i hi
      have hi' : i < (E.eraseIdx j).length := by
        rw [List.length_map] at hi
        exact hi
      have he : (E.eraseIdx j)[i]'hi' = E[w954896 j i]'(hlen i hi) :=
        w116292 E j i hi' (hlen i hi)
      rw [List.getElem_map]
      exact congrArg (fun D => D.comap (E[j]'hj).subschemeι) he
    refine ⟨(E[j]'hj).subschemeι ⁻¹ᵁ V, w525093, m - ({t} : Finset (Fin m)).card,
      (c.v243971 hVU).w417310 hV (E[j]'hj) {t} w259312,
      w839976 {t} j a, ?_, ?_, ?_⟩
    · intro i hi i' hi' u hu hu'
      exact w992753 j i i'
        (h1 (w954896 j i) (hlen i hi) (w954896 j i') (hlen i' hi')
          (w677404 m {t} u) (w013181 {t} j a i u hu)
          (w013181 {t} j a i' u hu'))
    · intro i hi hn
      rw [helem i hi]
      rcases w575630 {t} j a i hn with hnone | ⟨s, hsome, w866345⟩
      · exact w475252 (E[j]'hj) V _
          (w553982 (w954896 j i) (hlen i hi) hnone)
      · exfalso
        have h0 : a (w954896 j i) = some t := by
          rw [hsome, Finset.mem_singleton.mp w866345]
        exact w325449 j i (h1 (w954896 j i) (hlen i hi) j hj t h0 haj)
    · intro i hi u hu
      rw [helem i hi]
      exact (c.v243971 hVU).w886291 hV (E[j]'hj) {t} w259312 u
        (E[w954896 j i]'(hlen i hi))
        (w342985 (w954896 j i) (hlen i hi) (w677404 m {t} u)
          (w013181 {t} j a i u hu))

theorem w028885 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : w059955 p E)
    (j : ℕ) (hj : j < E.length) :
    w059955 ((E[j]'hj).subschemeι ≫ p)
      ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι) :=
  w332129 ((E[j]'hj).subschemeι ≫ p)
    ((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι)
    (w405699 p E hE j hj)

theorem w544083 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : w059955 p E)
    (n : ℕ) : w059955 p (E.take n) := by
  obtain ⟨w387345, hpos⟩ := (w992416 p E).mp hE
  have hlen : (E.take n).length ≤ E.length := List.length_take_le' ..
  refine (w992416 p (E.take n)).mpr
    ⟨fun D hD => w387345 D (List.mem_of_mem_take hD), fun x => ?_⟩
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := (hpos x).w196662
  refine w418904 ⟨U, hxU, m, c, a, ?_, ?_, ?_⟩
  · intro i hi i' hi' t hai w207810
    exact h1 i (lt_of_lt_of_le hi hlen) i' (lt_of_lt_of_le hi' hlen) t hai w207810
  · intro i hi hn
    rw [List.getElem_take]
    exact h2 i _ hn
  · intro i hi t hai
    rw [List.getElem_take]
    exact h3 i _ t hai

theorem w537264 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : w059955 p E)
    (j : ℕ) (hj : j < E.length) (D : X.IdealSheafData) (hD : E[j]'hj = D) :
    w059955 (D.subschemeι ≫ p)
      ((E.eraseIdx j).map fun F => F.comap D.subschemeι) := by
  subst hD
  exact w028885 p E hE j hj

theorem w624253 {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (hE : w059955 p E)
    (j : ℕ) (hj : j < E.length) (n : ℕ) :
    w059955 ((E[j]'hj).subschemeι ≫ p)
      (((E.eraseIdx j).map fun D => D.comap (E[j]'hj).subschemeι).take n) :=
  w544083 _ _ (w028885 p E hE j hj) n

end w947660

end
