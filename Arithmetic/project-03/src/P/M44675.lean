import P.M16422

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w618086 {P P' : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop}
    (hPP' : ∀ s β Q, P' s β Q → P s β Q) (h : w081435 P) : w081435 P' := by
  obtain ⟨N, N', hN, hN', hD⟩ := h
  exact ⟨N, N', hN, hN', fun k H a u hu r hr s β Q hf hs hP =>
    hD k H a u hu r hr s β Q hf hs (hPP' s β Q hP)⟩

theorem w326491 {s : ℕ} {β : Fin s → ℂ}
    {Q : Fin s → ℂ[X]} (he : w146320 β Q = 0) : w389237 β Q ∨ w643925 β Q := by
  by_cases hL : ∃ m, w570454 β Q m < 0
  · exact Or.inr hL
  · left
    push_neg at hL
    have w795580 : ∀ i ∈ w141269 β, (Q i).natDegree = 0 := fun i hi => by
      have h1 : (Q i).natDegree ≤ w146320 β Q :=
        Finset.le_sup (f := fun i => (Q i).natDegree) hi
      omega
    refine ⟨0, fun x _ m => ?_⟩
    have w998640 : w035868 β Q x m = w570454 β Q m := by
      unfold w035868 w570454
      rw [he]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Polynomial.eval_eq_sum_range, w795580 i hi]
      simp
    rw [w998640]
    exact hL m

theorem w462769 (w418712 : w572932) (w259668 : w118750)
    (w938032 : w357448) (hRoot : w915389) (w254772 : w160861)
    (w285780 : w339079) (w962825 : w276568)
    (w838739 : w102962) (w450852 : w120272) (w218772 : w915430)
    (w577631 : w815232) (w635243 : w516875)
    (w224273 : w707474) :
    w609207 ∧ w354126 ∧ w276568 ∧ w572746 ∧
      w762158 ∧ w647727 ∧ w295832 := by
  have w546436 : w816185 := w938032 w418712 w259668
  have w395855 : w395588 := w285780 w546436 hRoot w254772
  have hT : w081435 fun _ β Q => w800532 β Q := w577631 w395855 w838739 w450852 w218772
  have w862524 : w081435 fun _ β Q => w389237 β Q ∨ w643925 β Q :=
    w618086 (fun _ _ _ h => h.elim Or.inl fun h => Or.inr (Or.inl h)) hT
  have w886503 : w081435 fun _ β Q => w146320 β Q = 0 :=
    w618086 (fun _ _ _ h => w326491 h) w862524
  refine ⟨?_, ?_, w962825, ⟨w862524, w635243 _ w862524⟩, w635243 _ w886503, ⟨hT, w635243 _ hT⟩, ?_⟩
  · intro k H a u hu r hr
    obtain ⟨s, β, Q, hf, -⟩ := w259668 k H a u hu r hr
    exact ⟨s, β, Q, hf⟩
  · intro k H a u hu r hr s β Q hf
    exact (w546436 k H a u hu r hr s β Q hf).1
  · obtain ⟨f, hf, hfc⟩ := (w635243 _ hT).1
    obtain ⟨g, hg, w783857⟩ := (w635243 _ hT).2
    refine ⟨f, g, hf, hg, fun a init hl h5 => ?_⟩
    have w005232 : w368302 (fun _ β Q => w800532 β Q) a.length (w875853 a init) := by
      intro r hr s β Q w365541 _
      right; right; left
      have hc := (w546436 _ _ _ _ (w224273 a init hl) r hr s β Q w365541).1
      have hsub : w612299 β Q ≤ ∑ i, ((Q i).natDegree + 1) := by
        unfold w612299 w141269
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      omega
    exact ⟨hfc a init hl w005232, w783857 a init hl w005232⟩

end w439130.v447140.v204334
