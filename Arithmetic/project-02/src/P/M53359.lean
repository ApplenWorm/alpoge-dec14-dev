import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593.w648576
open _root_.w439130.w705092.Order _root_.w439130.w705092.v256363 Complex

variable {k d : ℕ}

private theorem w522109 (Q : w032377 k (d + 2)) (w : w767388 k (d + 2)) (L : ℕ) (a : ℕ → ℝ)
    (col : Fin (d + 2) → ℕ) (t : ℕ) (ha : StrictMono a) (hcol : w291932 Q.R w L a col) (i : Fin (d + 2))
    (hi : (Q.R.y w.v717013 i).re ∈ Ioo (a t) (a (t + 1))) : col i = t := by
  obtain ⟨h₁, h₂⟩ := (hcol.2 i).2
  rcases lt_trichotomy (col i) t with hlt | heq | hgt
  · have : a (col i + 1) ≤ a t := ha.monotone (by omega)
    linarith [hi.1]
  · exact heq
  · have : a (t + 1) ≤ a (col i) := ha.monotone (by omega)
    linarith [hi.2]

theorem w452316 (w246779 : w958735) (w005401 : w024404) (Q : w032377 k (d + 2))
    (w : w767388 k (d + 2)) (L : ℕ) (a : ℕ → ℝ) (col : Fin (d + 2) → ℕ) (t : ℕ) (h' : ℝ) (ha : StrictMono a)
    (hcol : w291932 Q.R w L a col)
    (w168412 : ∀ v, ∀ g ∈ v121055 {i | col i = t}, ∃ n : ℕ,
      v380217 (Q.ε w) v g = v380217 (Q.ε w) v (v394181 {i | col i = t} ^ n))
    (hat : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t})
    (hadm : w668408 w.1 (a t) (a (t + 1)) h') (j₀ : Fin k) :
    ∃ e : ℂ × ℂ → ℂ, (∀ z ∈ w.1.w482450 {T | T.re ∈ Ioo (a t) (a (t + 1))},
        ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[w.1.w482450 univ] z, e z' = e z) ∧
      ∀ x ∈ Ioo (a t) (a (t + 1)), (∀ y, w799124 w.1 x y) → ∀ y j,
        e (⟨x, y⟩, Q.S.Y j (w.1, x, y)) = if (Q.S.M w.1 (a t) (a (t + 1)) h').SameCycle j₀ j then 1 else 0 := by
  classical
  set σ := Q.S.M w.1 (a t) (a (t + 1)) h' with hσ
  set c : Order.v895175 (d + 2) := v394181 {i | col i = t} with hc
  have hmul : ∀ v g g', v380217 (Q.ε w) v (g * g') = v380217 (Q.ε w) (v380217 (Q.ε w) v g) g' := fun v g g' =>
    (((w246779.w649264 d (Fin k) (Q.ε w) v).2.2.2.2 g).1 g').1
  have w313712 : ∀ v, v380217 (Q.ε w) v 1 = v := fun v => (w246779.w649264 d (Fin k) (Q.ε w) v).2.1
  have w740315 : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = ({i | col i = t} : Finset (Fin (d + 2))) := by
    ext i
    simpa using Set.ext_iff.1 hat i
  have w424931 : ∀ v, σ v = v380217 (Q.ε w) v c := fun v => by
    rw [hσ, (Q.edges w).2.2 _ _ _ v hadm, w740315]
  have w462571 : ∀ (n : ℕ) v, v380217 (Q.ε w) v (c ^ n) = (σ ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simp [w313712]
    | succ n ih => intro v; rw [pow_succ, hmul, ih, pow_succ', Perm.mul_apply, w424931]
  set l : Fin k → ℂ := fun j => if σ.SameCycle j₀ j then 1 else 0 with hl
  have hinv : ∀ a' b' h j, a t < a' → b' < a (t + 1) → w668408 w.1 a' b' h → l (Q.S.M w.1 a' b' h j) = l j := by
    intro a' b' h j ha' hb' w514966
    set P := Q.R.at w {T | T.re ∈ Ioo a' b' ∧ T.im < h} with hP
    have hsub : v394181 P ∈ v121055 {i | col i = t} := by
      unfold v394181 v333374
      apply Subgroup.list_prod_mem
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have w256073 : i ∈ P := by simpa using (List.mem_filter.1 hi).2
      have w795422 : (Q.R.y w.v717013 i).re ∈ Ioo a' b' := by
        simp only [hP, v352400.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at w256073
        exact w256073.1
      have w258533 : col i = t := w522109 Q w L a col t ha hcol i ⟨ha'.trans w795422.1, w795422.2.trans hb'⟩
      exact Subgroup.subset_closure ⟨i, by simpa using w258533, rfl⟩
    obtain ⟨n, hn⟩ := w168412 j _ hsub
    rw [(Q.edges w).2.2 _ _ _ j w514966, ← hP, hn, w462571]
    simp only [hl, Perm.sameCycle_pow_right]
  obtain ⟨e, he₁, he₂⟩ := w005401 k (d + 2) Q.S w.1 (a t) (a (t + 1)) l Q.pos hinv
  refine ⟨e, fun z hz => ⟨?_, (he₁ z hz).2⟩, fun x hx hreg y j => he₂ x hx hreg y j⟩
  obtain ⟨j, hj⟩ := (he₁ z hz).1
  rw [← hj, hl]
  dsimp only
  split_ifs <;> simp

end w439130.w705092.w823593.w648576
