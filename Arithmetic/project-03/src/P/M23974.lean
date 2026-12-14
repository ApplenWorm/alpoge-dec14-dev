module
public import P.M82179

@[expose] public section

namespace w439130.v447140.v804606

private theorem w647512 {R ι : Type} [AddCommGroup R] [Fintype ι]
    [DecidableEq ι] (y : ι → R) (hsum : ∑ i, y i = 0) (w713276 : ∃ i, y i ≠ 0) :
    ∃ I : Finset ι, w057332 y I := by
  classical
  set S : Finset ι := Finset.univ.filter (fun i => y i ≠ 0) with hS
  have w956764 : ∑ i ∈ S, y i = 0 := by
    rw [hS, Finset.sum_filter_ne_zero]
    exact hsum
  have w901280 : S.Nonempty := by
    obtain ⟨i, hi⟩ := w713276
    exact ⟨i, by simp [hS, hi]⟩
  set C : Finset (Finset ι) :=
    S.powerset.filter (fun J => J.Nonempty ∧ ∑ i ∈ J, y i = 0) with hC
  have w166251 : C.Nonempty := ⟨S, by simp [hC, w901280, w956764]⟩
  obtain ⟨I, w140992, w347240⟩ := C.exists_min_image Finset.card w166251
  simp only [hC, Finset.mem_filter, Finset.mem_powerset] at w140992
  obtain ⟨hIS, w214098, w874610⟩ := w140992
  have hnz : ∀ i ∈ I, y i ≠ 0 := fun i hi => by
    have := hIS hi
    simpa [hS] using this
  refine ⟨I, ?_, hnz, w874610, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, rfl⟩ : ∃ i, I = {i} := Finset.card_eq_one.mp (by
      have := w214098.card_pos
      omega)
    exact hnz i (Finset.mem_singleton_self i) (by simpa using w874610)
  · intro J hJI w173942 w991220
    have hJC : J ∈ C := by
      simp only [hC, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hJI.subset.trans hIS, w173942, w991220⟩
    have h1 := w347240 J hJC
    have h2 := Finset.card_lt_card hJI
    omega

private theorem w641861 {R ι : Type} [AddCommGroup R] {y z : ι → R}
    {I : Finset ι} (h : ∀ i ∈ I, y i = z i) (hy : w057332 y I) :
    w057332 z I := by
  obtain ⟨hcard, hnz, hsum, w159613⟩ := hy
  refine ⟨hcard, fun i hi => ?_, ?_, fun J w513829 w173942 => ?_⟩
  · rw [← h i hi]
    exact hnz i hi
  · rw [← Finset.sum_congr rfl h]
    exact hsum
  · rw [← Finset.sum_congr rfl fun i hi => h i (w513829.subset hi)]
    exact w159613 J w513829 w173942

private theorem w000641 {R ι : Type} [AddCommGroup R] [DecidableEq R] [Fintype ι]
    [DecidableEq ι] (n : ℕ) :
    ∀ y : ι → R, (Finset.univ.filter (fun i => y i ≠ 0)).card = n → ∑ i, y i = 0 →
      ∃ P : Finset (Finset ι), (∀ I ∈ P, w057332 y I) ∧
        (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ i, y i ≠ 0 → ∃ I ∈ P, i ∈ I := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hcard hsum
  by_cases w713276 : ∃ i, y i ≠ 0
  swap
  · push Not at w713276
    exact ⟨∅, by simp, by simp, fun i hi => absurd (w713276 i) hi⟩
  obtain ⟨I, hI⟩ := w647512 y hsum w713276
  have w317442 := hI.1
  have w695231 := hI.2.1
  have w874610 := hI.2.2.1
  set y' : ι → R := fun i => if i ∈ I then 0 else y i with hy'
  have hsplit : ∀ i, y i = y' i + if i ∈ I then y i else 0 := by
    intro i
    by_cases hi : i ∈ I <;> simp [hy', hi]
  have hsum' : ∑ i, y' i = 0 := by
    have h1 : ∑ i, y i = ∑ i, y' i + ∑ i ∈ I, y i := by
      rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.univ_inter]
    rw [h1, w874610, add_zero] at hsum
    exact hsum
  have hlt : (Finset.univ.filter (fun i => y' i ≠ 0)).card < n := by
    rw [← hcard]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨j, hj⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨j, by simp [w695231 j hj], by simp [hy', hj]⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases h : i ∈ I
      · simp [hy', h] at hi
      · simpa [hy', h] using hi
  obtain ⟨P', w427049, w295149, w501463⟩ := ih _ hlt y' rfl hsum'
  have hout : ∀ J ∈ P', ∀ j ∈ J, j ∉ I := by
    intro J w513829 j hj w187398
    exact (w427049 J w513829).2.1 j hj (by simp [hy', w187398])
  have w763468 : ∀ J ∈ P', ∀ j ∈ J, y' j = y j := by
    intro J w513829 j hj
    simp [hy', hout J w513829 j hj]
  refine ⟨insert I P', ?_, ?_, ?_⟩
  · intro J w513829
    rcases Finset.mem_insert.mp w513829 with w513829 | w513829
    · rw [w513829]
      exact hI
    · exact w641861 (w763468 J w513829) (w427049 J w513829)
  · intro A hA B hB hAB
    rcases Finset.mem_insert.mp hA with hA | hA <;> rcases Finset.mem_insert.mp hB with hB | hB
    · exact absurd (hA.trans hB.symm) hAB
    · rw [hA]
      exact Finset.disjoint_left.mpr fun j w187398 w496850 => hout B hB j w496850 w187398
    · rw [hB]
      exact Finset.disjoint_left.mpr fun j w257781 w187398 => hout A hA j w257781 w187398
    · exact w295149 A hA B hB hAB
  · intro i hi
    by_cases w894497 : i ∈ I
    · exact ⟨I, Finset.mem_insert_self I P', w894497⟩
    · obtain ⟨J, w513829, w028466⟩ := w501463 i (by simp [hy', w894497, hi])
      exact ⟨J, Finset.mem_insert_of_mem w513829, w028466⟩

theorem w668079 : w534574 := by
  unfold w534574
  intro R _ ι _ _ y hsum
  classical
  exact w000641 _ y rfl hsum

end w439130.v447140.v804606
