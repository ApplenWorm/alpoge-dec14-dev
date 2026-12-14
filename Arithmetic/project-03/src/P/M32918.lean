module
public import P.M43861
public import P.M08399
public import P.M98213
public import P.M75957

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w776066 (w : InfinitePlace K) : w (-1) = 1 := by
  rw [← w.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]

private theorem w993691 (v : FinitePlace K) : v (-1) = 1 := by
  rw [map_neg_eq_map, map_one]

private theorem w377276 {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1) :
    ∑ j, w650675 a x j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [w650675, h]

private theorem w289333 {n : ℕ} (a x : Fin n → K) (h : ∑ i, a i * x i = 1)
    (hI : ∀ I : Finset (Fin n), I.Nonempty → ∑ i ∈ I, a i * x i ≠ 0) :
    w820413 (w650675 a x) := by
  classical
  have tail : ∀ J : Finset (Fin (n + 1)), J.Nonempty → (0 : Fin (n + 1)) ∉ J →
      ∑ j ∈ J, w650675 a x j ≠ 0 := by
    intro J w513829 h0
    have hinj : Set.InjOn Fin.succ (Fin.succ ⁻¹' (J : Set (Fin (n + 1)))) :=
      (Fin.succ_injective n).injOn
    rw [← Finset.sum_preimage Fin.succ J hinj (w650675 a x)
      (fun j hj hr => absurd (Set.mem_range.2 (Fin.exists_succ_eq.2 fun h' => h0 (h' ▸ hj))) hr)]
    simp only [w650675, Fin.cons_succ]
    apply hI
    obtain ⟨j, hj⟩ := w513829
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h' : j = 0 => h0 (h' ▸ hj)
    exact ⟨i, Finset.mem_preimage.2 hj⟩
  intro I hI0 w593586
  by_cases h0 : (0 : Fin (n + 1)) ∈ I
  · have hc : (Iᶜ).Nonempty := Finset.nonempty_iff_ne_empty.2 fun he => w593586 ((Finset.compl_eq_empty_iff I).1 he)
    have hc0 : (0 : Fin (n + 1)) ∉ Iᶜ := by simpa [Finset.mem_compl] using h0
    have hs : ∑ j ∈ I, w650675 a x j + ∑ j ∈ Iᶜ, w650675 a x j = 0 := by
      rw [Finset.sum_add_sum_compl]
      exact w377276 a x h
    intro w579418
    rw [w579418, zero_add] at hs
    exact tail _ hc hc0 hs
  · exact tail I hI0 h0

private theorem w525189 {n : ℕ} (a : Fin n → K) :
    v818239 (Fin.cons (-1) a : Fin (n + 1) → K) = v818239 (Fin.cons 1 a : Fin (n + 1) → K) := by
  have hw : ∀ w : InfinitePlace K,
      w467041 w (Fin.cons (-1) a : Fin (n + 1) → K) = w467041 w (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro w
    unfold w467041
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [w776066]
    · simp
  have w573381 : ∀ v : FinitePlace K,
      w369295 v (Fin.cons (-1) a : Fin (n + 1) → K) = w369295 v (Fin.cons 1 a : Fin (n + 1) → K) := by
    intro v
    unfold w369295
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [w993691]
    · simp
  simp only [v818239, w126728, hw, w573381]

private theorem w730821 {n : ℕ} (a x : Fin n → K) (ha : ∀ i, a i ≠ 0) :
    w819823 x ≤ v818239 (w650675 a x) + n * w819823 a := by
  have ha' : ∀ i, (Fin.cons (-1) a : Fin (n + 1) → K) i ≠ 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simpa using ha j
  have h := (w241613 K n (Fin.cons (-1) a) (Fin.cons 1 x) ha').2
  have e : (fun i => (Fin.cons (-1) a : Fin (n + 1) → K) i * (Fin.cons 1 x : Fin (n + 1) → K) i) =
      w650675 a x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [w650675]
  rw [e, w525189] at h
  exact h

private theorem w533839 {P : Prop} [Decidable P] {N G : ℝ} (hG : P → N ≤ G) (w736210 : 0 ≤ G) :
    (if P then N else 0) ≤ G := by
  split_ifs with h
  exacts [hG h, w736210]

private theorem w256175 {n : ℕ} (T : Finset (FinitePlace K)) (a x : Fin n → K)
    (hx : ∀ i, w610528 T (x i)) (ha : ∀ i, a i ≠ 0) :
    w655385 (w650675 a x) ≤ Real.log (w285502 T) / (Module.finrank ℚ K : ℝ) + 2 * n * w819823 a := by
  classical
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  let N : FinitePlace K → ℝ := fun v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
  have w595136 : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  let w674759 : FinitePlace K → ℝ := fun v => if v ∈ T then N v else 0
  let g : Fin n → FinitePlace K → ℝ := fun i v => if v (a i) ≠ 1 then N v else 0
  have hg0 : ∀ i v, 0 ≤ g i v := fun i v => by
    dsimp only [g]
    split_ifs
    exacts [w595136 v, le_rfl]
  have w404670 : ∀ v, 0 ≤ w674759 v := fun v => by
    dsimp only [w674759]
    split_ifs
    exacts [w595136 v, le_rfl]
  have w736210 : ∀ v, 0 ≤ w674759 v + ∑ i, g i v := fun v =>
    add_nonneg (w404670 v) (Finset.sum_nonneg fun i _ => hg0 i v)
  have hgs : ∀ i, Function.HasFiniteSupport (g i) := by
    intro i
    have hS : (Function.mulSupport fun v : FinitePlace K => v (a i)).Finite :=
      FinitePlace.hasFiniteMulSupport (ha i)
    refine hS.subset fun v w573381 => ?_
    by_contra h
    simp only [Function.mem_mulSupport, ne_eq, not_not] at h
    exact w573381 (by simp [g, h])
  have hTs : Function.HasFiniteSupport w674759 := by
    refine T.finite_toSet.subset fun v w573381 => ?_
    by_contra h
    have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
    exact w573381 (by simp [w674759, h'])
  have w190943 : Function.HasFiniteSupport fun v => ∑ i, g i v :=
    Function.HasFiniteSupport.sum (fun i => hgs i) Finset.univ
  have w391614 : Function.HasFiniteSupport fun v => w674759 v + ∑ i, g i v := hTs.add w190943
  have key : ∀ v : FinitePlace K, (∃ i j, v (w650675 a x i) ≠ v (w650675 a x j)) →
      N v ≤ w674759 v + ∑ i, g i v := by
    intro v w713276
    by_cases hT : v ∈ T
    · have e : w674759 v = N v := if_pos hT
      have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hg0 i v
      linarith
    · have hex : ∃ i, v (a i) ≠ 1 := by
        by_contra w264725
        push_neg at w264725
        obtain ⟨i, j, hij⟩ := w713276
        have h1 : ∀ k, v (w650675 a x k) = 1 := by
          intro k
          refine Fin.cases ?_ (fun m => ?_) k
          · simp [w650675, w993691]
          · simp [w650675, w264725 m, (hx m).2 v hT]
        exact hij (by rw [h1, h1])
      obtain ⟨i, hi⟩ := hex
      have e : g i v = N v := if_pos hi
      have := Finset.single_le_sum (f := fun k => g k v) (fun k _ => hg0 k v) (Finset.mem_univ i)
      linarith [w404670 v]
  have w060250 : ∑ᶠ v, w674759 v = Real.log (w285502 T) := by
    rw [finsum_eq_sum_of_support_subset w674759 (s := T) fun v w573381 => ?_]
    · rw [w285502, Real.log_prod fun v _ => ?_]
      · exact Finset.sum_congr rfl fun v w573381 => if_pos w573381
      · have := HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
        exact Nat.cast_ne_zero.2 (by omega)
    · by_contra h
      have h' : v ∉ T := fun hm => h (Finset.mem_coe.2 hm)
      exact w573381 (by simp [w674759, h'])
  have hgi : ∀ i, ∑ᶠ v, g i v ≤ 2 * w819823 a * (Module.finrank ℚ K : ℝ) := by
    intro i
    have h5 := (w103222 K).2.2.2.2 (a i) (ha i)
    have hc := w450239 K n a i
    rw [div_le_iff₀ hd] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (by linarith) hd.le)
  unfold w655385
  rw [div_le_iff₀ hd]
  refine le_trans (finsum_le_finsum ?_ w391614 fun v => w533839 (key v) (w736210 v)) ?_
  · refine w391614.subset fun v w573381 => ?_
    by_contra h
    have h0 : w674759 v + ∑ i, g i v = 0 := by simpa using h
    apply w573381
    dsimp only
    split_ifs with hP
    · have := key v hP
      have w606045 : N v = Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := rfl
      linarith [w595136 v]
    · rfl
  rw [finsum_add_distrib hTs w190943, w060250,
    finsum_sum_comm Finset.univ (fun v i => g i v) fun i _ => hgs i]
  have hsum : ∑ i, ∑ᶠ v, g i v ≤ ∑ _i : Fin n, 2 * w819823 a * (Module.finrank ℚ K : ℝ) :=
    Finset.sum_le_sum fun i _ => hgi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ) + 2 * n * w819823 a) * (Module.finrank ℚ K : ℝ) =
      Real.log (w285502 T) + n * (2 * w819823 a * (Module.finrank ℚ K : ℝ)) := by
    field_simp
  rw [e]
  linarith

theorem w546568 : w122777 := by
  intro K _ _ n T a x hx hsum hI
  have ha : ∀ i, a i ≠ 0 := fun i h0 => hI {i} (Finset.singleton_nonempty i) (by simp [h0])
  exact ⟨w289333 a x hsum hI, w256175 T a x hx ha,
    w730821 a x ha⟩

end w439130.v447140.v804606
