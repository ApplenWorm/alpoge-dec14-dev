import P.M86133

namespace w439130.w893729.v234420.w309662

open w439130.w902588
open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem v432712 (L : w325526) {a : F} (ha : a ≠ 0) (R : w877358 k F) : v964276 k a R = R.v121985 a := by
  unfold v964276 v211053.v588356
  split_ifs with h
  · rfl
  · exact absurd (L.w907986 k F a ha) h

theorem w154420 (L : w325526) (R : w877358 k F) {a : F} (ha : a ≠ 0) :
    R.v121985 a < 0 ↔ a ∉ R.R := by
  rw [L.w130204 k F R a, w877358.v494659]
  constructor
  · rintro h (h' | h')
    · exact ha h'
    · omega
  · intro h
    by_contra h'
    exact h (Or.inr (by omega))

omit [w030724 k F] in
theorem w437564 (D : v211053 k F) {R R' : w877358 k F} (h : R ≠ R') :
    max 0 (-D R) + max 0 (-D R') ≤ D.w438562 := by
  unfold v211053.w438562
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R, R'}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_pair (f := fun x => max 0 (-D x)) h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

omit [w030724 k F] in
theorem w069280 (D : v211053 k F) (R : w877358 k F) : max 0 (-D R) ≤ D.w438562 := by
  unfold v211053.w438562
  rw [Finsupp.sum_of_support_subset D (Finset.subset_union_left (s₂ := {R}))
    (fun _ n => max 0 (-n)) (fun _ _ => by simp)]
  rw [← Finset.sum_singleton (fun x => max 0 (-D x)) R]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
    (fun _ _ _ => le_max_left _ _)

theorem w385877 (L : w325526) {a : F} (ha : a ≠ 0) (h : 0 < (v964276 k a).w438562) :
    ∃ R : w877358 k F, R.v121985 a < 0 := by
  by_contra w713276
  push Not at w713276
  apply h.ne'
  unfold v211053.w438562 Finsupp.sum
  refine Finset.sum_eq_zero fun R _ => ?_
  dsimp only
  rw [v432712 L ha]
  have := w713276 R
  omega

theorem w465556 (L : w325526) (P : w877358 k F) (N : ℕ) (hN : 2 * (w236986 k F : ℤ) ≤ N) :
    ∃ f : F, f ≠ 0 ∧ P.v121985 f = -N ∧ ∀ R, R ≠ P → R.v494659 0 f := by
  have w795580 : v211053.v957260 (Finsupp.single P (N : ℤ)) = N := by simp [v211053.v957260]
  have h1 := L.w905596 k F (Finsupp.single P (N : ℤ)) P (by rw [w795580]; exact hN)
  have hnle : ¬ w169090 k (Finsupp.single P (N : ℤ)) ≤
      w169090 k (Finsupp.single P (N : ℤ) - Finsupp.single P 1) := by
    intro hle
    have := L.w581873 k F (Finsupp.single P (N : ℤ) - Finsupp.single P 1)
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hfE, w825749⟩ := SetLike.not_le_iff_exists.mp hnle
  rw [L.w335429] at hfE w825749
  push Not at w825749
  obtain ⟨R, hR⟩ := w825749
  by_cases w586463 : R = P
  · subst w586463
    have h2 := hfE R
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at hR h2
    simp only [w877358.v494659, not_or] at hR h2
    have h4 := h2.resolve_left hR.1
    refine ⟨f, hR.1, by omega, fun R' hR' => ?_⟩
    have h3 := hfE R'
    simpa [Finsupp.single_apply, Ne.symm hR'] using h3
  · exfalso
    apply hR
    have h3 := hfE R
    simpa [Finsupp.single_apply, Ne.symm w586463] using h3

theorem w985197 (L : w325526) {f : F} (hf : f ≠ 0) (P : w877358 k F) (N : ℕ)
    (hP : P.v121985 f = -N) (hR : ∀ R, R ≠ P → R.v494659 0 f) : (v964276 k f).w438562 = N := by
  unfold v211053.w438562 Finsupp.sum
  rw [Finset.sum_eq_single P]
  · dsimp only
    rw [v432712 L hf, hP]
    omega
  · intro R _ w586463
    dsimp only
    rw [v432712 L hf]
    rcases hR R w586463 with h | h
    · exact absurd h hf
    · omega
  · intro hP'
    rw [Finsupp.notMem_support_iff.mp hP']
    simp

end w439130.w893729.v234420.w309662

namespace w439130.w893729.v234420

open w439130.w902588 w439130.w893729 Filter w309662

theorem w535428 : w005729 := by
  intro L hC hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hL P
  have : ∀ i, Nonempty (w877358 k (F i)) := fun i => by
    have := L.w807625 k (F i)
    infer_instance
  set N : ℕ := max 1 (2 * w236986 k₀ F₀)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN2 : 2 * w236986 k₀ F₀ ≤ N := le_max_right _ _
  obtain ⟨f, w029106, hfP, hfR⟩ := w465556 L P N (by exact_mod_cast hN2)
  have hnc : ∀ c, f ≠ algebraMap k₀ F₀ c := by
    intro c hc
    by_cases h0 : c = 0
    · exact w029106 (by rw [hc, h0, map_zero])
    · have := L.w041664 k₀ F₀ P c h0
      rw [← hc, hfP] at this
      omega
  have w998595 := (L.w438562 k₀ F₀ f hnc).2
  rw [w985197 L w029106 P N hfP hfR] at w998595
  have w635874 : ∀ᶠ i in U, Φ i f ≠ 0 ∧ (v964276 k (Φ i f)).w438562 = N := by
    filter_upwards [hD I U k₀ F₀ k F φ Φ hL f hnc] with i hi
    refine ⟨fun h => hi.1 0 (by rw [h, map_zero]), ?_⟩
    rw [(L.w438562 k (F i) (Φ i f) hi.1).2, hi.2, w998595]
  have w645174 : f ∉ P.R := (w154420 L P w029106).mp (by rw [hfP]; omega)
  have key : ∀ Q : ∀ i, w877358 k (F i), (∀ᶠ i in U, (Q i).v121985 (Φ i f) < 0) →
      w714145 U Φ Q P ∧ ∀ᶠ i in U, 0 < (Q i).v121985 (Φ i P.v901826) ∧
        (Q i).v121985 (Φ i f) = -(N : ℤ) * (Q i).v121985 (Φ i P.v901826) := by
    intro Q hQ
    have hnot : ∀ᶠ i in U, Φ i f ∉ (Q i).R := by
      filter_upwards [hQ, w635874] with i h1 h2
      exact (w154420 L (Q i) h2.1).mp h1
    have hT : w714145 U Φ Q P := by
      rcases (hC I U k₀ F₀ k F φ Φ hL Q).1 with w559697 | ⟨P', hP'⟩
      · obtain ⟨i, h1, h2⟩ := ((w559697 f).and hnot).exists
        exact absurd h1 h2
      · have w717890 : P' = P := by
          by_contra w713276
          have hm : f ∈ P'.R := (L.w130204 k₀ F₀ P' f).mpr (hfR P' w713276)
          obtain ⟨i, h1, h2⟩ := (((hP' f).mp hm).and hnot).exists
          exact absurd h1 h2
        exact w717890 ▸ hP'
    refine ⟨hT, ?_⟩
    filter_upwards [(hC I U k₀ F₀ k F φ Φ hL Q).2 P hT f] with i hi
    exact ⟨hi.1, by rw [hi.2.1, hfP]⟩
  have w264725 : ∀ᶠ i in U, ∀ R : w877358 k (F i), R.v121985 (Φ i f) < 0 →
      0 < R.v121985 (Φ i P.v901826) ∧ R.v121985 (Φ i f) = -(N : ℤ) * R.v121985 (Φ i P.v901826) := by
    refine w027198 U (fun i (R : w877358 k (F i)) => R.v121985 (Φ i f) < 0 →
      0 < R.v121985 (Φ i P.v901826) ∧ R.v121985 (Φ i f) = -(N : ℤ) * R.v121985 (Φ i P.v901826)) fun Q' => ?_
    by_cases h : ∀ᶠ i in U, (Q' i).v121985 (Φ i f) < 0
    · filter_upwards [(key Q' h).2] with i hi _
      exact hi
    · filter_upwards [Ultrafilter.eventually_not.mpr h] with i hi hneg
      exact absurd hneg hi
  let Q : ∀ i, w877358 k (F i) := fun i => Classical.epsilon fun R : w877358 k (F i) => R.v121985 (Φ i f) < 0
  have hQ : ∀ᶠ i in U, (Q i).v121985 (Φ i f) < 0 := by
    filter_upwards [w635874] with i hi
    exact Classical.epsilon_spec (w385877 L hi.1 (by rw [hi.2]; omega))
  have hfin : ∀ᶠ i in U, (Q i).v121985 (Φ i P.v901826) = 1 ∧
      ∀ R : w877358 k (F i), R.v121985 (Φ i f) < 0 → R = Q i := by
    filter_upwards [hQ, w264725, w635874] with i hq ha hp
    obtain ⟨e1, he1⟩ := ha (Q i) hq
    have hle := w069280 (v964276 k (Φ i f)) (Q i)
    rw [v432712 L hp.1, hp.2, he1] at hle
    have hle' := (le_max_right _ _).trans hle
    refine ⟨by nlinarith, fun R hR => ?_⟩
    by_contra w713276
    obtain ⟨e2, w441559⟩ := ha R hR
    have h2 := w437564 (v964276 k (Φ i f)) w713276
    rw [v432712 L hp.1, v432712 L hp.1, hp.2, he1, w441559] at h2
    have h3 := (add_le_add (le_max_right _ _) (le_max_right _ _)).trans h2
    nlinarith
  refine ⟨Q, (key Q hQ).1, hfin.mono fun i hi => hi.1, fun Q' hT' => ?_⟩
  have hnot : ∀ᶠ i in U, Φ i f ∉ (Q' i).R :=
    Ultrafilter.eventually_not.mpr fun h => w645174 ((hT' f).mpr h)
  filter_upwards [hnot, hfin, w635874] with i h1 h2 h3
  exact h2.2 _ ((w154420 L (Q' i) h3.1).mpr h1)

end w439130.w893729.v234420
