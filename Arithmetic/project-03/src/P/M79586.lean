module
public import P.M82179

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606

variable {K : Type} [Field K] {r k : ℕ}

private def w359274 (a : Fin r → K) (P : Finset (Finset (Fin r))) : Prop :=
  (∀ I ∈ P, ∀ J ∈ P, I ≠ J → Disjoint I J) ∧ ∀ j, a j ≠ 0 → ∃ I ∈ P, j ∈ I

private def w595422 (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (I : Finset (Fin r)) : Set (Fin r → K) :=
  {ρ | ∃ n : Fin k → ℤ, w057332 (fun j => a j * (w759223 (β j) n : K)) I ∧
    ρ = w179551 β I (j₀ I) n}

private theorem w518528 (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    w759223 γ n / w759223 δ n = ∏ i, (γ i / δ i) ^ n i := by
  simp only [w759223, div_zpow, Finset.prod_div_distrib]

private theorem w608414 (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) :
    w179551 β I j₀ n = w179551 β I j₀ n' ↔ ∀ j ∈ I,
      w759223 (β j) n / w759223 (β j₀) n =
        w759223 (β j) n' / w759223 (β j₀) n' := by
  constructor
  · intro h j hj
    have hj' := congrFun h j
    simp only [w179551, hj, ↓reduceIte] at hj'
    exact Units.ext hj'
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simp only [w179551, hj, h j hj, ↓reduceIte]
    · simp only [w179551, hj, ↓reduceIte]

private theorem w022633 (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (I : Finset (Fin r))
    (j₀ : Fin r) (n n' : Fin k → ℤ) (h : w179551 β I j₀ n = w179551 β I j₀ n')
    (h0 : ∑ j ∈ I, a j * (w759223 (β j) n' : K) = 0) :
    ∑ j ∈ I, a j * (w759223 (β j) n : K) = 0 := by
  rw [w608414] at h
  have key : ∀ j ∈ I, w759223 (β j) n =
      w759223 (β j₀) n / w759223 (β j₀) n' * w759223 (β j) n' := by
    intro j hj
    have hq := h j hj
    calc w759223 (β j) n
        = w759223 (β j) n / w759223 (β j₀) n * w759223 (β j₀) n :=
          (div_mul_cancel _ _).symm
      _ = w759223 (β j) n' / w759223 (β j₀) n' * w759223 (β j₀) n := by rw [hq]
      _ = w759223 (β j₀) n / w759223 (β j₀) n' * w759223 (β j) n' := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  calc ∑ j ∈ I, a j * (w759223 (β j) n : K)
      = ∑ j ∈ I, ((w759223 (β j₀) n / w759223 (β j₀) n' : Kˣ) : K) *
          (a j * (w759223 (β j) n' : K)) :=
        Finset.sum_congr rfl fun j hj => by rw [key j hj, Units.val_mul]; ring
    _ = 0 := by rw [← Finset.mul_sum, h0, mul_zero]

private theorem w086440 (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (P : Finset (Finset (Fin r))) (n : Fin k → ℤ) (hP : w359274 a P)
    (hI : ∀ I ∈ P, ∑ j ∈ I, a j * (w759223 (β j) n : K) = 0) : w289890 a β n = 0 := by
  unfold w289890
  rw [← Finset.sum_subset (Finset.subset_univ (P.biUnion fun I => I)) ?_]
  · rw [Finset.sum_biUnion fun I hI J w513829 w713276 => hP.1 I hI J w513829 w713276]
    exact Finset.sum_eq_zero fun I hIP => hI I hIP
  · intro j _ hj
    by_contra w713276
    have ha : a j ≠ 0 := fun h => w713276 (by simp [h])
    obtain ⟨I, hIP, w187398⟩ := hP.2 j ha
    exact hj (Finset.mem_biUnion.2 ⟨I, hIP, w187398⟩)

private theorem w552702 [NumberField K] (w885552 : w467826)
    (a : Fin r → K) (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r)
    (w095346 : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) (I : Finset (Fin r)) :
    (w595422 a β j₀ I).Finite := by
  by_cases hI : I.Nonempty
  · exact w885552 K r k a β I (j₀ I) (w095346 I hI)
  · refine Set.finite_empty.subset ?_
    rintro ρ ⟨n, w495259, -⟩
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hcard := w495259.1
    simp [hI] at hcard

private theorem w873592 : w607184 (∅ : Set (Fin k → ℤ)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

private theorem w792175 (w768911 : w621736) (a : Fin r → K)
    (β : Fin r → Fin k → Kˣ) (j₀ : Finset (Fin r) → Fin r) (P : Finset (Finset (Fin r)))
    (ρ : ∀ I : P, w595422 a β j₀ I) :
    w607184 {n | w359274 a P ∧
      ∀ I : P, w179551 β I (j₀ I) n = (ρ I : Fin r → K)} := by
  by_cases hP : w359274 a P
  · have hmem : ∀ I : P, ∃ n : Fin k → ℤ,
        w057332 (fun j => a j * (w759223 (β j) n : K)) I ∧
          (ρ I : Fin r → K) = w179551 β I (j₀ I) n := fun I => (ρ I).2
    choose n' hn' using hmem
    have w181343 : {n | w359274 a P ∧
        ∀ I : P, w179551 β I (j₀ I) n = (ρ I : Fin r → K)} =
        ⋂ I : P, ⋂ j : (I : Finset (Fin r)), {n : Fin k → ℤ | ∀ _l : Fin 1,
          ∏ i, (β j i / β (j₀ I) i) ^ n i =
            w759223 (β j) (n' I) / w759223 (β (j₀ I)) (n' I)} := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, hP, true_and]
      refine forall_congr' fun I => ?_
      rw [(hn' I).2, w608414]
      constructor
      · intro h j _
        rw [← w518528]
        exact h j j.2
      · intro h j hj
        have hj' := h ⟨j, hj⟩ 0
        rwa [← w518528] at hj'
    rw [w181343]
    exact w768911.2.2 k _ _ fun I => w768911.2.2 k _ _ fun j =>
      w768911.1 Kˣ k 1 (fun _ i => β j i / β (j₀ I) i)
        (fun _ => w759223 (β j) (n' I) / w759223 (β (j₀ I)) (n' I))
  · convert (w873592 : w607184 (∅ : Set (Fin k → ℤ)))
    ext n
    simp [hP]

private theorem w079693 [NumberField K] (w685455 : w534574)
    (w885552 : w467826) (w768911 : w621736) (a : Fin r → K) (β : Fin r → Fin k → Kˣ)
    (j₀ : Finset (Fin r) → Fin r) (w095346 : ∀ I : Finset (Fin r), I.Nonempty → j₀ I ∈ I) :
    w607184 {n | w289890 a β n = 0} := by
  have : ∀ I, Finite (w595422 a β j₀ I) := fun I =>
    (w552702 w885552 a β j₀ w095346 I).to_subtype
  have w181343 : {n | w289890 a β n = 0} =
      ⋃ x : Σ P : Finset (Finset (Fin r)), ∀ I : P, w595422 a β j₀ I,
        {n | w359274 a x.1 ∧ ∀ I : x.1, w179551 β I (j₀ I) n = (x.2 I : Fin r → K)} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hn
      obtain ⟨P, w159613, hdisj, hcov⟩ :=
        w685455 K (Fin r) (fun j => a j * (w759223 (β j) n : K)) hn
      exact ⟨⟨P, fun I => ⟨w179551 β I (j₀ I) n, n, w159613 I I.2, rfl⟩⟩,
        ⟨hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _))⟩, fun I => rfl⟩
    · rintro ⟨⟨P, ρ⟩, hP, hρ⟩
      refine w086440 a β P n hP fun I hI => ?_
      obtain ⟨n', w495259, hn'⟩ := (ρ ⟨I, hI⟩).2
      exact w022633 a β I (j₀ I) n n' ((hρ ⟨I, hI⟩).trans hn') w495259.2.2.1
  rw [w181343]
  exact w768911.2.1 k _ _ fun x => w792175 w768911 a β j₀ x.1 x.2

theorem w931344 : w797410 := by
  intro w685455 w885552 w768911 K _ _ r k a β
  rcases isEmpty_or_nonempty (Fin r) with hr | hr
  · have w181343 : {n : Fin k → ℤ | w289890 a β n = 0} = Set.univ := by
      ext n
      simp [w289890]
    rw [w181343]
    exact ⟨1, fun _ => 0, fun _ => ⊤, by ext; simp⟩
  · classical
    exact w079693 w685455 w885552 w768911 a β
      (fun I => if h : I.Nonempty then I.min' h else Classical.arbitrary _)
      fun I hI => by simp only [hI, ↓reduceDIte]; exact Finset.min'_mem _ _

end w439130.v447140.v804606
