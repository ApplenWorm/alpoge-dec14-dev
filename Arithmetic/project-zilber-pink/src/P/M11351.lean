import P.M40370

set_option autoImplicit false
noncomputable section
namespace w581521.W.w438850
open MvPolynomial

theorem w611916 {S ι : Type} [CommRing S] (s : Finset ι) (f : ι → Polynomial S) (d : ι → ℕ) (h : ∀ i, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧ (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi, ← ih.2]
    exact ⟨Polynomial.natDegree_mul_le_of_le (h i) ih.1, Polynomial.coeff_mul_add_eq_of_natDegree_le (h i) ih.1⟩

theorem lead {S σ : Type} [CommRing S] [Algebra ℂ S] {F : MvPolynomial σ ℂ} {δ : ℕ} (hF : F.IsHomogeneous δ)
    (g : σ → Polynomial S) (hg : ∀ i, (g i).natDegree ≤ 1) :
    (aeval g F).natDegree ≤ δ ∧ (aeval g F).coeff δ = aeval (fun i => (g i).coeff 1) F := by
  have h : ∀ μ ∈ F.support, (∏ i ∈ μ.support, g i ^ μ i).natDegree ≤ δ ∧
      (∏ i ∈ μ.support, g i ^ μ i).coeff δ = ∏ i ∈ μ.support, (g i).coeff 1 ^ μ i := fun μ hμ => by
    have e : ∑ i ∈ μ.support, μ i * 1 = δ := hF (mem_support_iff.1 hμ)
    have := w611916 μ.support (fun i => g i ^ μ i) (fun i => μ i * 1) fun i => Polynomial.natDegree_pow_le_of_le _ (hg i)
    rw [e] at this
    exact ⟨this.1, this.2.trans (Finset.prod_congr rfl fun i _ => Polynomial.coeff_pow_of_natDegree_le (hg i))⟩
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Polynomial.finsetSum_coeff]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ hμ => ?_, Finset.sum_congr rfl fun μ hμ => ?_⟩
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (h μ hμ).1
  · rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul, (h μ hμ).2]

def w384715 {R τ κ : Type} [Fintype κ] [CommRing R] (A : τ → κ → ℤ) (β : κ → R) (j : τ) : R := ∑ i, (A j i : R) * β i
variable {𝔄 : Type} [CommRing 𝔄] [Algebra ℂ 𝔄]
def w056596 (T : Subalgebra ℂ 𝔄) : Prop := ∀ x : 𝔄, IsIntegral T x → x ∈ T

theorem w925471 (T : Subalgebra ℂ 𝔄) {c : ℂ} (hc : c ≠ 0) {x : 𝔄} (h : c • x ∈ T) : x ∈ T := by
  simpa [smul_smul, hc] using T.smul_mem h c⁻¹

theorem v122109 [Nontrivial 𝔄] {σ : Type} {F : MvPolynomial σ ℂ} {δ : ℕ} (hF : F.IsHomogeneous δ) (c : σ → ℂ) (hc : eval c F ≠ 0)
    (T : Subalgebra ℂ 𝔄) (hT : w056596 T) (u : σ → 𝔄) (hu : ∀ o, u o ∈ T) (x : 𝔄) (h : aeval (fun o => c o • x + u o) F = 0) :
    x ∈ T := by
  let g : σ → Polynomial T := fun o => Polynomial.C (algebraMap ℂ T (c o)) * Polynomial.X + Polynomial.C ⟨u o, hu o⟩
  obtain ⟨h1, h2⟩ := lead hF g fun o => Polynomial.natDegree_linear_le
  have h3 : (aeval g F).coeff δ = algebraMap ℂ T (eval c F) := by
    rw [h2, show (fun o => (g o).coeff 1) = fun o => Algebra.ofId ℂ T (c o) from funext fun o => by
      simp [g, Polynomial.coeff_C, Algebra.ofId_apply], ← comp_aeval_apply]
    rfl
  have h4 := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h1 (by rw [h3]; exact (map_ne_zero _).2 hc)
  have h5 : Polynomial.aeval x (aeval g F) = 0 := by
    refine (comp_aeval_apply g ((Polynomial.aeval x).restrictScalars ℂ) F).trans (Eq.trans ?_ h)
    congr 2
    funext o
    simp [g, Algebra.smul_def]
  have w911673 := isIntegral_leadingCoeff_smul _ _ h5
  rw [Polynomial.leadingCoeff, h4, h3, algebraMap_smul] at w911673
  exact w925471 T hc (hT _ w911673)

theorem proj [Nontrivial 𝔄] {τ κ : Type} [Fintype τ] [Fintype κ] (β : κ → 𝔄) (δ : ℕ)
    (hrel : ∀ (A : τ → κ → ℤ) i, ∃ F : MvPolynomial (Option τ) ℂ, F ≠ 0 ∧ F.IsHomogeneous δ ∧
      aeval (fun o : Option τ => o.elim (β i) (w384715 A β)) F = 0) (U : Finset κ) :
    ∃ A : τ → κ → ℤ, (∀ j, ∑ i, |A j i| ≤ (2 * (δ + 1)) ^ U.card) ∧
      ∀ T : Subalgebra ℂ 𝔄, w056596 T → (∀ j, w384715 A β j ∈ T) → ∀ i ∈ U, β i ∈ T := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert i U hi ih =>
    obtain ⟨A, a1, a2⟩ := ih
    obtain ⟨F, w085608, f1, f2⟩ := hrel A i
    obtain ⟨c, c1, c2⟩ : ∃ c : Option τ → ℂ, (∀ o, c o ∈ (Finset.range (δ + 1)).image fun n : ℕ => ((n + 1 : ℕ) : ℂ)) ∧
        eval c F ≠ 0 := by
      by_contra hn
      push Not at hn
      refine w085608 (eq_zero_of_eval_zero_at_prod_finset F _ (fun o => ?_) hn)
      rw [Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans f1.totalDegree_le)
    choose n n1 w570428 using fun o => Finset.mem_image.1 (c1 o)
    have w074350 : ∀ o, |((n o + 1 : ℕ) : ℤ)| ≤ δ + 1 := fun o => by
      have := Finset.mem_range.1 (n1 o)
      rw [Nat.abs_cast]; omega
    let A' : τ → κ → ℤ := fun j i' => (n none + 1 : ℕ) * A j i' - if i' = i then ((n (some j) + 1 : ℕ) : ℤ) else 0
    have e : ∀ j, w384715 A' β j = c none • w384715 A β j - c (some j) • β i := fun j => by
      simp only [w384715, A', ← w570428, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ite,
        Int.cast_zero, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        Finset.mul_sum, mul_assoc]
    refine ⟨A', fun j => ?_, fun T hT hs => ?_⟩
    · have p1 : (1 : ℤ) ≤ (2 * (δ + 1)) ^ U.card := one_le_pow₀ (by omega)
      calc _ ≤ ∑ i', ((δ + 1 : ℤ) * |A j i'| + if i' = i then (δ + 1 : ℤ) else 0) := Finset.sum_le_sum fun i' _ => by
            refine (abs_sub _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (w074350 _) (abs_nonneg _)
            · split_ifs
              exacts [w074350 _, by simp]
        _ = (δ + 1) * ∑ i', |A j i'| + (δ + 1) * 1 := by simp [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ (δ + 1) * (2 * (δ + 1)) ^ U.card + (δ + 1) * (2 * (δ + 1)) ^ U.card := by gcongr; exact a1 j
        _ = _ := by rw [Finset.card_insert_of_notMem hi]; ring
    · have c0 : c none ≠ 0 := by rw [← w570428]; exact Nat.cast_ne_zero.2 (by omega)
      have b : β i ∈ T := by
        refine v122109 f1 c c2 T hT (fun o => o.elim 0 (w384715 A' β)) (fun o => by cases o; exacts [T.zero_mem, hs _]) _ ?_
        have := w941637.w915046 (algebraMap ℂ 𝔄) f1 (algebraMap ℂ 𝔄 (c none)) fun o : Option τ => o.elim (β i) (w384715 A β)
        rw [← aeval_def, ← aeval_def, f2, mul_zero] at this
        refine Eq.trans ?_ this
        congr 2
        funext o
        cases o <;> simp [e, Algebra.smul_def]
      intro i' hi'
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      · exact b
      · refine a2 T hT (fun j => w925471 T c0 ?_) i' hi'
        rw [← sub_add_cancel (c none • _) (c (some j) • β i), ← e]
        exact T.add_mem (hs j) (T.smul_mem b _)

theorem w240441 {τ : Type} (s : τ → 𝔄) (h : ∀ T : Subalgebra ℂ 𝔄, w056596 T → (∀ j, s j ∈ T) → ∀ x, x ∈ T) (P : Type) [CommRing P]
    [Algebra ℂ P] [Algebra P 𝔄] [IsScalarTower ℂ P 𝔄] (hs : ∀ j, ∃ p, algebraMap P 𝔄 p = s j) (x : 𝔄) : IsIntegral P x := by
  refine h ((integralClosure P 𝔄).restrictScalars ℂ) (fun y hy => ?_) (fun j => ?_) x
  · exact isIntegral_trans (R := P) (A := integralClosure P 𝔄) y hy
  · obtain ⟨p, hp⟩ := hs j
    exact hp ▸ isIntegral_algebraMap

theorem opt {τ : Type} (s : τ → 𝔄) (α : 𝔄) (F : MvPolynomial (Option τ) ℂ) :
    (optionEquivLeft ℂ τ F).eval₂ (aeval s : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom α =
      aeval (fun o : Option τ => o.elim α s) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp => rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]; cases o <;> simp

theorem w650654 [IsDomain 𝔄] {τ : Type} [Fintype τ] (s γ : τ → 𝔄) (hγ : AlgebraicIndependent ℂ γ)
    (h : ∀ T : Subalgebra ℂ 𝔄, w056596 T → (∀ j, s j ∈ T) → ∀ x, x ∈ T) (α : 𝔄) (F : MvPolynomial (Option τ) ℂ) (w042989 : F ≠ 0)
    (hF : aeval (fun o : Option τ => o.elim α s) F = 0) : ∃ n ≤ F.degreeOf none, 0 < n ∧ ∃ H : MvPolynomial (Option τ) ℂ,
      H.degreeOf none = n ∧ H.coeff (Finsupp.single none n) = 1 ∧ aeval (fun o : Option τ => o.elim α s) H = 0 := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range s)) 𝔄 :=
    ⟨fun x => (w240441 s h _ (fun j => ⟨⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, rfl⟩) x).isAlgebraic⟩
  have hs := (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ s hγ.cardinalMk_le_trdeg).1
  let _ := (aeval s : MvPolynomial τ ℂ →ₐ[ℂ] 𝔄).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) 𝔄 := IsScalarTower.of_algebraMap_eq fun r => ((aeval s).commutes r).symm
  have : FaithfulSMul (MvPolynomial τ ℂ) 𝔄 := (faithfulSMul_iff_algebraMap_injective _ _).2 hs
  have hα := w240441 s h (MvPolynomial τ ℂ) (fun j => ⟨X j, aeval_X s j⟩) α
  have hd := minpoly.isIntegrallyClosed_dvd hα (p := optionEquivLeft ℂ τ F) ((opt s α F).trans hF)
  obtain ⟨H, hH⟩ := (optionEquivLeft ℂ τ).surjective (minpoly (MvPolynomial τ ℂ) α)
  refine ⟨(minpoly (MvPolynomial τ ℂ) α).natDegree, ?_, minpoly.natDegree_pos hα, H, ?_, ?_, ?_⟩
  · rw [← natDegree_optionEquivLeft]
    exact Polynomial.natDegree_le_of_dvd hd ((map_ne_zero_iff _ (optionEquivLeft ℂ τ).injective).2 w042989)
  · rw [← natDegree_optionEquivLeft, hH]
  · rw [← optionEquivLeft_coeff_some_coeff_none, hH, Finsupp.single_eq_same, (minpoly.monic hα).coeff_natDegree]
    simp
  · rw [← opt, hH]
    exact minpoly.aeval _ α

end w581521.W.w438850
