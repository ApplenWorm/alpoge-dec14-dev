module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial Module IntermediateField

private theorem w184356 {σ R : Type} [CommRing R] (f : σ → Polynomial R)
    (hf : ∀ i, (f i).natDegree ≤ 1) (P : MvPolynomial σ ℤ) : (aeval f P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h0 : (algebraMap ℤ (Polynomial R) (P.coeff d)).natDegree = 0 := by
    rw [eq_intCast]; exact Polynomial.natDegree_intCast _
  rw [h0, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hd)
  refine Finset.sum_le_sum fun i _ => ?_
  exact (Polynomial.natDegree_pow_le).trans ((Nat.mul_le_mul_left _ (hf i)).trans (by simp))

private theorem w143332 {F K ι : Type} [Field F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) (B : ℕ) (hint : ∀ l, IsIntegral F (w l)) (w795580 : ∀ l, (minpoly F (w l)).natDegree ≤ B) :
    finrank F (adjoin F (Set.range w)) ≤ B ^ Fintype.card ι := by
  classical
  have key : ∀ s : Finset ι, finrank F (adjoin F (w '' s)) ≤ B ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.coe_empty, Set.image_empty, adjoin_empty, IntermediateField.finrank_bot]; simp
    | insert a s ha ih =>
      rw [Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, adjoin_union,
        Finset.card_insert_of_notMem ha, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
      rw [adjoin.finrank (hint a)]
      exact w795580 a
  have := key Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, Finset.card_univ] at this

private theorem w161535 {F K ι : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [Fintype ι]
    (w : ι → K) [FiniteDimensional F (adjoin F (Set.range w))] :
    ∃ n : ι → ℕ, (∀ l, n l ≤ finrank F (adjoin F (Set.range w)) ^ 2) ∧
      adjoin F (Set.range w) = F⟮∑ l, (n l : K) * w l⟯ := by
  classical
  set L := adjoin F (Set.range w) with hL
  set D := finrank F L with w134855
  let Ω := AlgebraicClosure F
  have : Algebra.IsSeparable F L := Algebra.IsSeparable.of_integral F L
  have hA : Fintype.card (L →ₐ[F] Ω) = D := AlgHom.card F L Ω
  let v : ι → L := fun l => ⟨w l, subset_adjoin F _ (Set.mem_range_self l)⟩
  let w140197 := (Finset.univ : Finset ((L →ₐ[F] Ω) × (L →ₐ[F] Ω))).filter fun p => p.1 ≠ p.2
  let lin : (L →ₐ[F] Ω) × (L →ₐ[F] Ω) → MvPolynomial ι Ω := fun p => ∑ l, C (p.1 (v l) - p.2 (v l)) * X l
  have w451081 : ∀ p ∈ w140197, lin p ≠ 0 := by
    intro p hp w579418
    apply (Finset.mem_filter.1 hp).2
    apply adjoin_algHom_ext
    rintro _ ⟨l, rfl⟩
    have h := congrArg (fun q : MvPolynomial ι Ω => q.coeff (Finsupp.single l 1)) w579418
    simp only [lin, coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero] at h
    exact sub_eq_zero.1 h
  let S : ι → Finset Ω := fun _ => (Finset.range (D ^ 2 + 1)).image (Nat.cast : ℕ → Ω)
  have w795580 : ∀ l, (∏ p ∈ w140197, lin p).degreeOf l < (S l).card := by
    intro l
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have h1 : (∏ p ∈ w140197, lin p).totalDegree ≤ w140197.card := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun p _ => ?_).trans (by simp)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X]
    have h2 : w140197.card ≤ D ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp [Finset.card_univ, Fintype.card_prod, hA, sq]
    have := degreeOf_le_totalDegree (∏ p ∈ w140197, lin p) l
    omega
  obtain ⟨x, hxS, hxQ⟩ : ∃ x : ι → Ω, (∀ l, x l ∈ S l) ∧ eval x (∏ p ∈ w140197, lin p) ≠ 0 := by
    by_contra! h
    exact (Finset.prod_ne_zero_iff.2 w451081) (eq_zero_of_eval_zero_at_prod_finset _ S w795580 h)
  have hx : ∀ l, ∃ k, k ≤ D ^ 2 ∧ (k : Ω) = x l := by
    intro l
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.1 (hxS l)
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), hkx⟩
  choose n hn hnx using hx
  refine ⟨n, hn, ?_⟩
  let ϑ : L := ∑ l, (n l : L) * v l
  have w370961 : (ϑ : K) = ∑ l, (n l : K) * w l := by simp [ϑ, v]
  have hdist : ∀ σ τ : L →ₐ[F] Ω, σ ≠ τ → σ ϑ ≠ τ ϑ := by
    intro σ τ w713276 heq
    have hmem : (σ, τ) ∈ w140197 := Finset.mem_filter.2 ⟨Finset.mem_univ _, w713276⟩
    have h := Finset.prod_ne_zero_iff.1 (by simpa [map_prod] using hxQ) (σ, τ) hmem
    apply h
    simp only [lin, map_sum, map_mul, eval_C, eval_X, ← hnx]
    rw [← sub_eq_zero] at heq
    rw [← heq]
    simp only [ϑ, map_sum, map_mul, map_natCast]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hint : IsIntegral F ϑ := IsIntegral.of_finite F ϑ
  have w639494 : (minpoly F ϑ).map (algebraMap F Ω) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hinj : Function.Injective fun σ : L →ₐ[F] Ω => σ ϑ := fun σ τ h => by
    by_contra w713276
    exact hdist σ τ w713276 h
  have hD : D ≤ (minpoly F ϑ).natDegree := by
    rw [← hA]
    calc Fintype.card (L →ₐ[F] Ω)
        = (Finset.univ.image fun σ : L →ₐ[F] Ω => σ ϑ).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ ((minpoly F ϑ).map (algebraMap F Ω)).roots.toFinset.card := by
          refine Finset.card_le_card fun z hz => ?_
          obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots w639494, Polynomial.IsRoot,
            Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
      _ ≤ _ := (Multiset.toFinset_card_le _).trans
          ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)
  have w427263 : IsIntegral F (ϑ : K) := IntermediateField.isIntegral_iff.1 hint
  have hle : F⟮(ϑ : K)⟯ ≤ L := adjoin_simple_le_iff.2 ϑ.2
  rw [← w370961]
  refine (eq_of_le_of_finrank_le hle ?_).symm
  rw [adjoin.finrank w427263, ← IntermediateField.minpoly_eq]
  exact hD

private theorem w372673 {G : ℕ → ℕ} (hD : w016549 G) (E : w198150) (g : ℕ) {γ ι : Type}
    [Fintype γ] [Fintype ι] (c : γ → E.K) (w : ι → E.K) (hc : E.w889322 g c) (hw : E.w889322 g w)
    (halg : ∀ l, IsAlgebraic (gen c) (w l)) (l : ι) : (minpoly (gen c) (w l)).natDegree ≤ G g := by
  have hcard : Fintype.card Unit ≤ g := by
    have := Fintype.card_pos_iff.2 ⟨l⟩
    have := hw.2.1
    rw [Fintype.card_unit]
    omega
  have hz : E.w889322 g (fun _ : Unit => w l) := ⟨hw.1, hcard, fun _ => hw.2.2 l⟩
  have hnot : ¬ AlgebraicIndependent (gen c) (fun _ : Unit => w l) := by
    rw [algebraicIndependent_unique_type_iff]
    exact fun h => h (halg l)
  obtain ⟨P, hPb, hP0, i, w513159⟩ := hD E g γ Unit c (fun _ => w l) hc hz hnot
  let f : γ ⊕ Unit → Polynomial (gen c) :=
    Sum.elim (fun j => Polynomial.C ⟨c j, subset_adjoin _ _ ⟨j, rfl⟩⟩) fun _ => Polynomial.X
  have heval : ∀ R : MvPolynomial (γ ⊕ Unit) ℤ,
      Polynomial.aeval (w l) (aeval f R) = aeval (Sum.elim c fun _ => w l) R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => cases j <;> simp [hp, f]
  have hderiv : ∀ R : MvPolynomial (γ ⊕ Unit) ℤ,
      Polynomial.derivative (aeval f R) = aeval f (pderiv (Sum.inr ()) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => cases j <;> simp [hp, f, Derivation.leibniz] <;> ring
  have w713276 : aeval f P ≠ 0 := by
    intro h0
    apply w513159
    rw [← heval, ← hderiv, h0]
    simp
  have w432456 : Polynomial.aeval (w l) (aeval f P) = 0 := by rw [heval]; exact hP0
  refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ w713276 w432456)).trans ?_
  refine (w184356 f (fun j => ?_) P).trans hPb.1
  cases j <;> simp [f]

private theorem w586498 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : v992012 e H) :
    v992012 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : w854558 e y x) : w854558 e' y x :=
  let ⟨H, h0, hb, hz⟩ := hx
  ⟨H, h0, w586498 h hb, hz⟩

private theorem w085218 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem w324033 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (w085218 hG) hij b

private theorem w407962 {ι : Type} [Fintype ι] (n : ι → ℕ) (e : ℕ) (he : 1 ≤ e) (hs : ∑ l, n l ≤ 2 ^ e) :
    v992012 e (∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ) := by
  classical
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
    omega
  · refine le_trans ?_ hs
    have hsub : (∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ).support ⊆
        Finset.univ.image fun l => Finsupp.single l 1 := by
      intro d hd
      rw [MvPolynomial.mem_support_iff, coeff_sum] at hd
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [coeff_C_mul, coeff_X] at hk
      split_ifs at hk with h
      · exact Finset.mem_image.2 ⟨k, Finset.mem_univ _, h⟩
      · simp at hk
    have hcoeff : ∀ l, (∑ k, C (n k : ℤ) * X k : MvPolynomial ι ℤ).coeff (Finsupp.single l 1) = n l := by
      intro l
      simp only [coeff_sum, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    calc _ ≤ ∑ d ∈ Finset.univ.image (fun l => Finsupp.single l 1),
          ((∑ l, C (n l : ℤ) * X l : MvPolynomial ι ℤ).coeff d).natAbs := Finset.sum_le_sum_of_subset hsub
      _ = ∑ l, n l := by
          rw [Finset.sum_image fun a _ b _ h => (Finsupp.single_left_inj one_ne_zero).1 h]
          simp only [hcoeff, Int.natAbs_natCast]

theorem w985522 : w723332 := by
  intro G G' hGG' hR w886360 E g γ ι _ _ c w hc hw halg
  classical
  have hG := hGG'.1
  have w795580 := w372673 w886360 E g c w hc hw halg
  have hint : ∀ l, IsIntegral (gen c) (w l) := fun l => (halg l).isIntegral
  have : FiniteDimensional (gen c) (adjoin (gen c) (Set.range w)) :=
    finiteDimensional_adjoin (by rintro _ ⟨l, rfl⟩; exact hint l)
  have w348618 := w143332 w (G g) hint w795580
  obtain ⟨n, hn, w102878⟩ := w161535 (F := gen c) w
  have hgB : g + 2 ≤ G g := by
    have h1 : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (hG.2 g)
  have h2g : 2 * g + 1 ≤ G g + 2 := by
    have h1 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 g
    nlinarith
  have hcard : Fintype.card ι ≤ g := hw.2.1
  have w634891 : finrank (gen c) (adjoin (gen c) (Set.range w)) ≤ G g ^ g :=
    w348618.trans (Nat.pow_le_pow_right (by omega) hcard)
  have w619423 : G g ^ (2 * g + 1) ≤ G (G g) :=
    calc G g ^ (2 * g + 1) ≤ (G g + 2) ^ (2 * g + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) h2g
      _ ≤ G (G g) := hG.2 _
  have hsum : ∑ l, n l ≤ 2 ^ G (G g) :=
    calc ∑ l, n l ≤ ∑ _l : ι, G g ^ g * G g ^ g :=
          Finset.sum_le_sum fun l _ => (hn l).trans (by rw [sq]; exact Nat.mul_le_mul w634891 w634891)
      _ = Fintype.card ι * (G g ^ g * G g ^ g) := by simp
      _ ≤ G g * (G g ^ g * G g ^ g) := Nat.mul_le_mul_right _ (by omega)
      _ = G g ^ (2 * g + 1) := by ring
      _ ≤ G (G g) := w619423
      _ ≤ 2 ^ G (G g) := Nat.lt_two_pow_self.le
  have h3 : G (G (G g)) ≤ G' g := by
    have := w324033 hG (show 3 ≤ 99 by norm_num) g
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply] at this
    exact this.trans (hGG'.2 g)
  have h2 : G (G g) ≤ G' g := (w085218 hG _).trans h3
  have w633919 : G g ≤ G (G g) := w085218 hG _
  have hmem : ∀ l, w l ∈ adjoin (gen c) (Set.range w) := fun l => subset_adjoin _ _ ⟨l, rfl⟩
  have w577423 : ∑ l, (n l : E.K) * w l ∈ adjoin (gen c) (Set.range w) :=
    sum_mem fun l _ => mul_mem (IntermediateField.natCast_mem _ _) (hmem l)
  have w596670 : IsIntegral (gen c) (∑ l, (n l : E.K) * w l) :=
    IntermediateField.isIntegral_iff.1 (IsIntegral.of_finite (gen c)
      (⟨_, w577423⟩ : adjoin (gen c) (Set.range w)))
  refine ⟨∑ l, (n l : E.K) * w l, ?_, ?_, w596670.isAlgebraic, ?_, fun l => w102878 ▸ hmem l⟩
  · exact sum_mem fun l _ => mul_mem (IntermediateField.natCast_mem _ _) (subset_adjoin _ _ ⟨l, rfl⟩)
  · have hq : w913216 (G (G g)) w (∑ l, (n l : E.K) * w l) :=
      ⟨∑ l, C (n l : ℤ) * X l, 1, w407962 n _ (by omega) hsum,
        ⟨by simp, by rw [support_one]; simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    exact w968506 h3
      ((hR E (G (G g)) ι).1 w _ (fun l => w968506 (by omega) (hw.2.2 l)) hq)
  · rw [← adjoin.finrank w596670, ← w102878]
    exact w634891.trans ((Nat.pow_le_pow_right (by omega) (by omega : g ≤ 2 * g + 1)).trans (w619423.trans h2))

end w439130.V.w618655.v074912
