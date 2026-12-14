import P.M96740

namespace w439130.w705092.w823593
open w439130.w705092.Order

private lemma w358178 {d : ℕ} (col : Fin d → ℕ) (t : ℕ) :
    ∀ l : List (Fin d), l.Pairwise (fun i j => col i ≤ col j) →
      l.filter (fun i => decide (col i ≤ t)) =
        l.filter (fun i => decide (col i < t)) ++ l.filter (fun i => decide (col i = t))
  | [], _ => rfl
  | i :: l, hl => by
    rw [List.pairwise_cons] at hl
    have ih := w358178 col t l hl.2
    rcases lt_trichotomy (col i) t with h | h | h
    · have h1 : col i ≤ t := h.le
      have h2 : col i ≠ t := h.ne
      simp [h, h1, h2, ih]
    · have hnil : l.filter (fun i => decide (col i < t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have := hl.1 j hj
        simp only [decide_eq_true_eq, not_lt]
        omega
      rw [hnil] at ih
      simp [h, hnil, ih]
    · have h1 : ¬col i ≤ t := by omega
      have h2 : col i ≠ t := by omega
      have h3 : ¬col i < t := by omega
      simp [h1, h2, h3, ih]

private lemma w639748 {d : ℕ} (col : Fin d → ℕ) (hcol : Monotone col) (t : ℕ) :
    v394181 ({i | col i ≤ t} : Finset (Fin d)) =
      v394181 ({i | col i < t} : Finset (Fin d)) * v394181 ({i | col i = t} : Finset (Fin d)) := by
  unfold v394181
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [w358178 col t _ ((List.pairwise_lt_finRange d).imp fun h => hcol h.le)]
  simp [v333374, List.map_append, List.prod_append]

theorem w917560 : w682558 := by
  intro w046266 k d R x L a col φ ha hx hcols w009632 hφ t
  have hx' : Continuous fun θ => (x θ).v717013 :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp hx)) _
  have key : ∀ s : ℕ, φ (v394181 ({i | col i ≤ s} : Finset (Fin d))) = v394181 {i | col i ≤ s} := by
    intro s
    have avoid : ∀ θ i, (R.y (x θ).v717013 i).re ≠ a (s + 1) := by
      intro θ i heq
      obtain ⟨col', hc'⟩ := hcols θ
      have hb := (hc'.2 i).2
      rw [heq] at hb
      have h1 := ha.lt_iff_lt.mp hb.1
      have h2 := ha.lt_iff_lt.mp hb.2
      omega
    have h := (w046266 d R (fun θ => (x θ).v717013) (a (s + 1)) φ hx' avoid hφ).2
    have w181343 : (Finset.univ.filter fun i => (R.y (x 0).v717013 i).re < a (s + 1)) =
        Finset.univ.filter fun i => col i ≤ s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hb := (w009632.2 i).2
      constructor
      · intro hi
        by_contra hc
        have : a (s + 1) ≤ a (col i) := ha.monotone (by omega)
        linarith [hb.1]
      · intro hi
        have : a (col i + 1) ≤ a (s + 1) := ha.monotone (by omega)
        linarith [hb.2]
    rwa [w181343] at h
  have hlt : φ (v394181 ({i | col i < t} : Finset (Fin d))) = v394181 {i | col i < t} := by
    cases t with
    | zero =>
      have : (Finset.univ.filter fun i : Fin d => col i < 0) = ∅ := by ext i; simp
      rw [this]
      have h1 : v394181 (∅ : Finset (Fin d)) = 1 := by simp [v394181, v333374]
      rw [h1, map_one]
    | succ s =>
      have : (Finset.univ.filter fun i => col i < s + 1) = Finset.univ.filter fun i => col i ≤ s := by
        ext i; simp
      rw [this]
      exact key s
  refine ⟨key t, ?_⟩
  have h := key t
  rw [w639748 col w009632.1 t, map_mul, hlt] at h
  exact mul_left_cancel h

end w439130.w705092.w823593
