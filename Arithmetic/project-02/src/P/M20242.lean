import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

section w580307

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w064364 {σ R S : Type} [Fintype σ] [CommRing R] [CommRing S]
    [Algebra R S]
    {φ : MvPolynomial σ R} {n : ℕ} (h : φ.IsHomogeneous n) (c : S) (v : σ → S) :
    aeval (fun i => c * v i) φ = c ^ n * aeval v φ := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : Finsupp.weight 1 d = n := h (mem_support_iff.1 hd)
  have hsum : ∑ i, d i = n := by
    rw [← hd', Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]
  ring

def w934335 {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L) :
    MvPolynomial (Fin (M + 1)) L :=
  ∑ k ∈ Finset.range (N + 1), X 0 ^ (N - k) * homogeneousComponent k P

theorem w271026 {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L) :
    (w934335 N P).IsHomogeneous N := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : N - k + k = N := Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have h := (isHomogeneous_X_pow (0 : Fin (M + 1)) (N - k) (R := L)).mul
    (homogeneousComponent_isHomogeneous k P)
  rwa [hk'] at h

theorem w899904 {M : ℕ} (N : ℕ) (P : MvPolynomial (Fin (M + 1)) L)
    (hN : P.totalDegree ≤ N) (v : Fin (M + 1) → K) (w573381 : v 0 = 1) :
    aeval v (w934335 N P) = aeval v P := by
  have hP : ∑ k ∈ Finset.range (N + 1), homogeneousComponent k P = P := by
    conv_rhs => rw [← sum_homogeneousComponent P]
    symm
    refine Finset.sum_subset (fun k hk => ?_) fun k _ hk => homogeneousComponent_eq_zero k P ?_
    · simp only [Finset.mem_range] at hk ⊢; omega
    · simp only [Finset.mem_range] at hk; omega
  conv_rhs => rw [← hP]
  simp only [w934335, map_sum, map_mul, map_pow, aeval_X, w573381, one_pow, one_mul]

theorem w597761 (X X' : v827334 L K) : ∃ (N : ℕ)
    (q : Fin (X'.M + 1) → MvPolynomial (Fin (X.M + 1)) L), (∀ i, (q i).IsHomogeneous N) ∧
      aeval X.x (q 0) ≠ 0 ∧ ∀ i, aeval X.x (q i) = aeval X.x (q 0) * X'.x i := by
  classical
  have hx : (fun j => X.x j / X.x 0) = X.x := funext fun j => by rw [X.x_zero, div_one]
  have w724196 : ∀ a ∈ X.w667821 0, ∃ P : MvPolynomial (Fin (X.M + 1)) L, aeval X.x P = a := by
    intro a ha
    rw [v827334.w667821, Algebra.adjoin_range_eq_range_aeval, hx] at ha
    obtain ⟨P, hP⟩ := ha
    exact ⟨P, hP⟩
  choose a s ha hs hs0 w157548 using fun i => w997823 X 0 (X'.x i)
  choose A hA using fun i => w724196 (a i) (ha i)
  choose S hS using fun i => w724196 (s i) (hs i)
  let P : Fin (X'.M + 1) → MvPolynomial (Fin (X.M + 1)) L :=
    fun i => A i * ∏ j ∈ Finset.univ.erase i, S j
  have hP : ∀ i, aeval X.x (P i) = X'.x i * ∏ j, s j := by
    intro i
    simp only [P, map_mul, map_prod, hA, hS]
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), w157548 i, ← mul_assoc,
      div_mul_cancel₀ _ (hs0 i)]
  let N := Finset.univ.sup fun i => (P i).totalDegree
  have hq : ∀ i, aeval X.x (w934335 N (P i)) = X'.x i * ∏ j, s j := fun i => by
    rw [w899904 N (P i) (Finset.le_sup (f := fun i => (P i).totalDegree)
      (Finset.mem_univ i)) X.x X.x_zero, hP i]
  refine ⟨N, fun i => w934335 N (P i),
    fun i => w271026 N (P i), ?_, fun i => ?_⟩
  · rw [hq 0, X'.x_zero, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hs0 j
  · rw [hq i, hq 0, X'.x_zero]
    ring

theorem w536735 [CharZero L] {σ : Type} (F' : IntermediateField ℚ L)
    (P : MvPolynomial σ L)
    (v : σ → L) (hc : ∀ d, P.coeff d ∈ F') (w573381 : ∀ i, v i ∈ F') : aeval v P ∈ F' := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (hc d) (prod_mem fun i _ => pow_mem (w573381 i) _)

end w580307

theorem w860034 : v518328 := by
  intro L K _ _ _ _ X X' F _ _ _ hF hd
  classical
  obtain ⟨N, q, hq, w190203, w255491⟩ := w597761 X X'
  obtain ⟨t, ht⟩ := hF
  let ι : F →ₐ[ℚ] L := (algebraMap F L).toRatAlgHom
  let C : Finset L := Finset.univ.biUnion fun i => (q i).support.image (q i).coeff
  let S : Finset L := t.image ι ∪ C
  let F' : IntermediateField ℚ L := IntermediateField.adjoin ℚ (S : Set L)
  have hF' : (⊤ : IntermediateField ℚ F').FG :=
    (IntermediateField.fg_top_iff (E := F')).2
      (IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_finset S))
  have hι : ∀ a : F, algebraMap F L a ∈ F' := by
    intro a
    have ha : a ∈ IntermediateField.adjoin ℚ (t : Set F) := ht ▸ IntermediateField.mem_top
    have h1 : ι a ∈ (IntermediateField.adjoin ℚ (t : Set F)).map ι :=
      (IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    refine IntermediateField.adjoin.mono _ _ _ ?_ h1
    rintro _ ⟨b, hb, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb))
  have hcoeff : ∀ i d, (q i).coeff d ∈ F' := by
    intro i d
    by_cases h : (q i).coeff d = 0
    · rw [h]; exact zero_mem _
    · refine IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _ ?_))
      exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.2 h)⟩
  refine ⟨F', hF', fun G e hG w736210 => ?_⟩
  have w365541 : ((MvPolynomial.bind₁ q G) * q 0).IsHomogeneous (N * e + N) :=
    (hG.aeval q hq).mul (hq 0)
  have key := hd _ _ w365541 fun y hy => by
    set z : Fin (X'.M + 1) → L := fun i => MvPolynomial.aeval (algebraMap F L ∘ y) (q i)
      with w080598
    rw [map_mul, MvPolynomial.aeval_bind₁]
    by_cases hz : z = 0
    · have h0 : MvPolynomial.aeval (algebraMap F L ∘ y) (q 0) = 0 := congrFun hz 0
      rw [h0, mul_zero]
    · have w191572 : ∀ i, z i ∈ F' := fun i =>
        w536735 F' (q i) _ (hcoeff i) fun j => hι (y j)
      let y' : Fin (X'.M + 1) → F' := fun i => ⟨z i, w191572 i⟩
      have hy' : (algebraMap F' L ∘ y') = z := funext fun i => rfl
      have w167635 : w405265 X' (algebraMap F' L ∘ y') := by
        rw [hy']
        refine ⟨hz, fun R r hR w221876 => ?_⟩
        have h1 := hy.2 (MvPolynomial.bind₁ q R) (N * r) (hR.aeval q hq) (by
          rw [MvPolynomial.aeval_bind₁, show (fun i => MvPolynomial.aeval X.x (q i)) =
            fun i => MvPolynomial.aeval X.x (q 0) * X'.x i
            from funext w255491, w064364 hR, w221876, mul_zero])
        rwa [MvPolynomial.aeval_bind₁] at h1
      have h2 := w736210 y' w167635
      rw [hy'] at h2
      rw [h2, zero_mul]
  rw [map_mul, MvPolynomial.aeval_bind₁, show (fun i => MvPolynomial.aeval X.x (q i)) =
            fun i => MvPolynomial.aeval X.x (q 0) * X'.x i
    from funext w255491, w064364 hG] at key
  simpa [w190203] using key

end w439130.w633140
