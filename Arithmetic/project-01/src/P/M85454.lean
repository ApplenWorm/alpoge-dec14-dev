import P.M56032

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194

namespace w112967

theorem w290024 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    {p : MvPolynomial σ k} {m : ℕ} (hp : p.IsHomogeneous m) (r : R) (x : σ → R) :
    aeval (fun i => r * x i) p = r ^ m * aeval x p := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ hp hq => simp [hp, hq, mul_add]
  | monomial d c hd =>
    have hm : ∑ i ∈ d.support, d i = m := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hd
    rw [aeval_monomial, aeval_monomial]
    simp_rw [mul_pow]
    rw [Finsupp.prod_mul]
    simp only [Finsupp.prod, Finset.prod_pow_eq_pow_sum, hm]
    ring

theorem v713420 {k R σ τ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : τ → R) (A : σ → MvPolynomial τ k) (p : MvPolynomial σ k) :
    aeval y (aeval A p) = aeval (fun i => aeval y (A i)) p :=
  aeval_bind₁ y A p

theorem w194452 {k R σ : Type} [CommSemiring k] [CommSemiring R] [Algebra k R]
    (y : σ → R) (p : MvPolynomial σ k) (h : ∀ m, aeval y (homogeneousComponent m p) = 0) :
    aeval y p = 0 := by
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun m _ => h m

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def w710858 {N : ℕ} (x : Fin N → L) (z : L) : Prop :=
  ∃ (d : ℕ) (P Q : MvPolynomial (Fin N) k), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
    aeval x P = z * aeval x Q

theorem w104823 {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {z : L}
    (hz : z ∈ IntermediateField.adjoin k (Set.range x)) : w710858 (k := k) x z := by
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact ⟨1, X i, X j, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [hx], by simp [hx]⟩
  | algebraMap c =>
    exact ⟨0, C c, 1, isHomogeneous_C _ _, isHomogeneous_one _ _, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, w307765, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', w085620, hPQ'⟩ := hw
    refine ⟨d + d', P * Q' + Q * P', Q * Q', (hP.mul hQ').add (hQ.mul hP'), hQ.mul hQ', ?_, ?_⟩
    · simp [w307765, w085620]
    · simp only [map_add, map_mul, hPQ, hPQ']
      ring
  | inv z _ hz =>
    obtain ⟨d, P, Q, hP, hQ, w307765, hPQ⟩ := hz
    by_cases h : z = 0
    · exact ⟨0, 0, 1, isHomogeneous_zero _ _ _, isHomogeneous_one _ _, by simp, by simp [h]⟩
    · refine ⟨d, Q, P, hQ, hP, ?_, ?_⟩
      · rw [hPQ]
        exact mul_ne_zero h w307765
      · rw [hPQ]
        field_simp
  | mul z w _ _ hz hw =>
    obtain ⟨d, P, Q, hP, hQ, w307765, hPQ⟩ := hz
    obtain ⟨d', P', Q', hP', hQ', w085620, hPQ'⟩ := hw
    refine ⟨d + d', P * P', Q * Q', hP.mul hP', hQ.mul hQ', ?_, ?_⟩
    · simp [w307765, w085620]
    · simp only [map_mul, hPQ, hPQ']
      ring

theorem w387302 {N : ℕ} (x : Fin N → L) (j : Fin N) (hx : x j = 1) {ι : Type}
    [Finite ι] (z : ι → L) (hz : ∀ i, z i ∈ IntermediateField.adjoin k (Set.range x)) :
    ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i, aeval x (P i) = z i * aeval x Q := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι,
      ∃ (d : ℕ) (P : ι → MvPolynomial (Fin N) k) (Q : MvPolynomial (Fin N) k),
      (∀ i ∈ s, (P i).IsHomogeneous d) ∧ Q.IsHomogeneous d ∧ aeval x Q ≠ 0 ∧
        ∀ i ∈ s, aeval x (P i) = z i * aeval x Q by
    obtain ⟨d, P, Q, hP, hQ, w307765, hPQ⟩ := h Finset.univ
    exact ⟨d, P, Q, fun i => hP i (Finset.mem_univ i), hQ, w307765, fun i => hPQ i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ => 0, 1, by simp, isHomogeneous_one _ _, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨d, P, Q, hP, hQ, w307765, hPQ⟩ := ih
    obtain ⟨d', P', Q', hP', hQ', w085620, hPQ'⟩ := w104823 (k := k) x j hx (hz a)
    refine ⟨d + d', fun i => if i = a then Q * P' else P i * Q', Q * Q', ?_, hQ.mul hQ', ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hQ.mul hP'
      · simpa [h] using (hP i ((Finset.mem_insert.1 hi).resolve_left h)).mul hQ'
    · simp [w307765, w085620]
    · intro i hi
      by_cases h : i = a
      · subst h
        simp only [↓reduceIte, map_mul, hPQ']
        ring
      · simp only [h, ↓reduceIte, map_mul, hPQ i ((Finset.mem_insert.1 hi).resolve_left h)]
        ring


section w667230

variable {k : Type} [Field k] (V : w475708 k)

theorem w240595 (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.v724479 p = algebraMap _ V.w045115 (Ideal.Quotient.mk V.ideal p) := by
  let f : MvPolynomial (Fin (V.M + 1)) k →ₐ[k] V.w045115 :=
    (IsScalarTower.toAlgHom k (MvPolynomial (Fin (V.M + 1)) k ⧸ V.ideal) V.w045115).comp
      (Ideal.Quotient.mkₐ k V.ideal)
  have hf : aeval V.v724479 = f := MvPolynomial.algHom_ext fun i => by
    simp [f, w475708.v724479]
  rw [hf]
  rfl

theorem w355376 (p : MvPolynomial (Fin (V.M + 1)) k) :
    aeval V.v724479 p = 0 ↔ p ∈ V.ideal := by
  rw [w240595, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem w831110 {p : MvPolynomial (Fin (V.M + 1)) k} (hp : p ∈ V.ideal) :
    constantCoeff p = 0 := by
  by_contra h
  have h0 := V.homogeneous p hp 0
  rw [homogeneousComponent_zero] at h0
  have : IsUnit (C (p.coeff 0) : MvPolynomial (Fin (V.M + 1)) k) :=
    (isUnit_iff_ne_zero.2 h).map C
  exact (Ideal.IsPrime.ne_top inferInstance) (V.ideal.eq_top_of_isUnit_mem h0 this)

theorem w433603 [Algebra k ℂ] :
    insert 0 {y : v506607 (V.M + 1) | V.w884527 y} = ⋂ p ∈ V.ideal, {y | aeval y p = 0} := by
  ext y
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq, Set.mem_iInter, w475708.w884527]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · intro p hp
      rw [aeval_zero, w831110 V hp, map_zero]
    · exact h
  · intro h
    by_cases hy : y = 0
    · exact Or.inl hy
    · exact Or.inr ⟨hy, h⟩

theorem w236819 [Algebra k ℂ] : w161815 {y : v506607 (V.M + 1) | V.w884527 y} := by
  refine ⟨fun h => h.1 rfl, ?_, ?_⟩
  · rw [w433603]
    refine isClosed_biInter fun p _ => isClosed_eq ?_ continuous_const
    have : (fun y : v506607 (V.M + 1) => aeval y p) = fun y => eval y (map (algebraMap k ℂ) p) :=
      funext fun y => by rw [eval_map, aeval_def]
    rw [this]
    exact MvPolynomial.continuous_eval _
  · intro y hy c hc
    refine ⟨smul_ne_zero hc hy.1, fun p hp => w194452 _ _ fun m => ?_⟩
    have w924030 : c • y = fun i => c * y i := rfl
    rw [w924030, w290024 (homogeneousComponent_isHomogeneous m p),
      hy.2 _ (V.homogeneous p hp m), mul_zero]

end w667230


theorem w242378 {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]
    (V : w475708 k) {N : ℕ} (x : Fin (N + 1) → K) (hx0 : x 0 = 1) (S : Set (v506607 (N + 1)))
    (hS : w911593 (k := k) x S) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hG : G.IsHomogeneous g)
    (t : Fin (V.M + 1) → K) (dA w187344 : ℕ) (A : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
    (w413276 : MvPolynomial (Fin (N + 1)) k) (hA : ∀ i, (A i).IsHomogeneous dA) (w586426 : aeval x w413276 ≠ 0)
    (w769255 : ∀ i, aeval x (A i) = t i * aeval x w413276) (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k)
    (w514821 : ∀ l, (b l).IsHomogeneous (1 + w187344)) (hbt : ∀ l, aeval t (b l) = x l * aeval t (b 0))
    (w055743 : aeval t (b 0) ≠ 0) (w547959 : ∀ p ∈ V.ideal, ∀ m, p.IsHomogeneous m → aeval t p = 0)
    (w112793 : aeval t G ≠ 0) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k)
      (b : Fin (N + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (N + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : v506607 (V.M + 1) | V.w884527 y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨a, ha⟩ : ∃ a : Fin (V.M + 1) → MvPolynomial (Fin (N + 1)) k, ∀ i, a i = X 0 * A i :=
    ⟨_, fun _ => rfl⟩
  have w659569 : ∀ i, (a i).IsHomogeneous (1 + dA) := fun i => by
    rw [ha]
    exact (isHomogeneous_X _ _).mul (hA i)
  have w435220 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval A p) = aeval x w413276 ^ m * aeval t p := fun p m hp => by
    rw [v713420]
    have : (fun i => aeval x (A i)) = fun i => aeval x w413276 * t i :=
      funext fun i => by rw [w769255]; exact mul_comm _ _
    rw [this, w290024 hp]
  have w427613 : ∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
      aeval x (aeval a p) = aeval x w413276 ^ m * aeval t p := fun p m hp => by
    rw [v713420]
    have : (fun i => aeval x (a i)) = fun i => aeval x w413276 * t i := funext fun i => by
      rw [ha, map_mul, aeval_X, hx0, one_mul, w769255]
      exact mul_comm _ _
    rw [this, w290024 hp]
  have w307406 : ∀ y ∈ S, ∀ (H : MvPolynomial (Fin (N + 1)) k) (m : ℕ), H.IsHomogeneous m →
      aeval x H = 0 → aeval y H = 0 := fun y hy H m hH h0 => ((hS y).1 hy).2 H m hH h0
  refine ⟨1 + w187344, 1 + dA, a, b, X 0 ^ w187344 * aeval A (b 0), by omega, w514821, w659569, ?_, ?_⟩
  · rw [map_mul, map_mul, map_pow, aeval_X, hx0, one_pow, one_mul, w435220 _ _ (w514821 0),
      w427613 G g hG]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ w586426) w055743) (mul_ne_zero (pow_ne_zero _ w586426) w112793)
  · intro y hy
    have w573381 : (fun i => aeval y (a i)) = fun i => y 0 * aeval y (A i) := funext fun i => by
      rw [ha, map_mul, aeval_X]
    refine ⟨?_, fun l => ?_⟩
    · by_cases w961853 : (fun i => aeval y (a i)) = 0
      · exact Or.inl w961853
      · refine Or.inr ⟨w961853, fun p hp => w194452 _ _ fun m => ?_⟩
        have hq := homogeneousComponent_isHomogeneous m p
        rw [← v713420 y a]
        refine w307406 y hy _ _ (hq.aeval a w659569) ?_
        rw [w427613 _ _ hq, w547959 _ (V.homogeneous p hp m) m hq, mul_zero]
    · have hH : (X 0 * aeval A (b l) - X l * aeval A (b 0) :
          MvPolynomial (Fin (N + 1)) k).IsHomogeneous (1 + dA * (1 + w187344)) :=
        ((isHomogeneous_X _ _).mul ((w514821 l).aeval A hA)).sub
          ((isHomogeneous_X _ _).mul ((w514821 0).aeval A hA))
      have h0 := w307406 y hy _ _ hH (by
        rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, w435220 _ _ (w514821 l), w435220 _ _ (w514821 0),
          hbt l, hx0]
        ring)
      rw [map_sub, map_mul, map_mul, aeval_X, aeval_X, sub_eq_zero] at h0
      rw [w573381, w290024 (w514821 l), ← v713420 y A, map_mul, map_pow, aeval_X]
      linear_combination y 0 ^ w187344 * h0

theorem w306074 {k : Type} [Field k] (V : w475708 k) :
    ∃ (i0 : Fin (V.M + 1)) (t : Fin (V.M + 1) → V.v777681), t i0 = 1 ∧
      (∀ (p : MvPolynomial (Fin (V.M + 1)) k) (m : ℕ), p.IsHomogeneous m →
        (aeval t p = 0 ↔ p ∈ V.ideal)) ∧
      ∀ z : V.v777681, (z : V.w045115) ∈
        IntermediateField.adjoin k (Set.range fun i => (t i : V.w045115)) := by
  obtain ⟨i0, w802658⟩ := V.relevant
  have w076920 : ∀ j, X j ∉ V.ideal → V.v724479 j ≠ 0 := fun j hj h0 =>
    hj ((w355376 V (X j)).1 (by rw [aeval_X]; exact h0))
  have hc0 := w076920 i0 w802658
  have w382521 : ∀ i, V.v724479 i / V.v724479 i0 ∈ V.v777681 := fun i =>
    IntermediateField.subset_adjoin _ _ ⟨i, i0, w802658, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (V.M + 1) → V.v777681,
      ∀ i, (t i : V.w045115) = V.v724479 i / V.v724479 i0 :=
    ⟨fun i => ⟨_, w382521 i⟩, fun _ => rfl⟩
  have htc : (fun i => (t i : V.w045115)) = fun i => (V.v724479 i0)⁻¹ * V.v724479 i :=
    funext fun i => by rw [ht, div_eq_inv_mul]
  refine ⟨i0, t, Subtype.ext (by rw [ht, div_self hc0]; rfl), fun p m hp => ?_, fun z => ?_⟩
  · have hcoe : ((aeval t p : V.v777681) : V.w045115) =
        (V.v724479 i0)⁻¹ ^ m * aeval V.v724479 p := by
      exact (comp_aeval_apply t V.v777681.val p).trans
        ((congrArg (aeval · p) htc).trans (w290024 hp _ _))
    rw [← w355376, ← ZeroMemClass.coe_eq_zero, hcoe, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (inv_ne_zero hc0))]
  · refine (IntermediateField.adjoin_le_iff.2 ?_ : V.v777681 ≤ _) z.2
    rintro _ ⟨i, j, hj, rfl⟩
    have hcj := w076920 j hj
    have : V.v724479 i / V.v724479 j = (t i : V.w045115) / t j := by
      rw [ht, ht]
      field_simp
    rw [this]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

theorem w621603 {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K]
    [Algebra k F]
    (φ : K →ₐ[k] F) {M N : ℕ} (t : Fin (M + 1) → K) (i0 : Fin (M + 1)) (w038255 : t i0 = 1)
    (x : Fin (N + 1) → K) (hx0 : x 0 = 1)
    (hx : ∀ l, φ (x l) ∈ IntermediateField.adjoin k (Set.range fun i => φ (t i))) :
    ∃ (w187344 : ℕ) (b : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k),
      (∀ l, (b l).IsHomogeneous (1 + w187344)) ∧ (∀ l, aeval t (b l) = x l * aeval t (b 0)) ∧
        aeval t (b 0) ≠ 0 := by
  obtain ⟨w187344, B, w565278, hB, _, w815241, w898619⟩ := w387302 (k := k)
    (fun i => φ (t i)) i0 (by rw [w038255, map_one]) (fun l => φ (x l)) hx
  have hφ : ∀ p : MvPolynomial (Fin (M + 1)) k, aeval (fun i => φ (t i)) p = φ (aeval t p) :=
    fun p => (comp_aeval_apply t φ p).symm
  have hinj : Function.Injective φ := φ.toRingHom.injective
  have hBt : ∀ l, aeval t (B l) = x l * aeval t w565278 := fun l => hinj (by
    rw [map_mul, ← hφ, ← hφ]
    exact w898619 l)
  have w279635 : aeval t w565278 ≠ 0 := fun h0 => w815241 (by rw [hφ, h0, map_zero])
  refine ⟨w187344, fun l => X i0 * B l, fun l => (isHomogeneous_X _ _).mul (hB l), fun l => ?_, ?_⟩
  · simp only [map_mul, aeval_X, w038255, one_mul, hBt, hx0]
  · simpa [w038255, hBt, hx0] using w279635

theorem w340495 {k : Type} [Field k] [Algebra k ℂ] (V : w475708 k)
    (Y : v827334 k V.v777681)
    (S : Set (v506607 (Y.M + 1))) (G : MvPolynomial (Fin (V.M + 1)) k) (g : ℕ)
    (hS : w911593 (k := k) Y.x S) (hG : G.IsHomogeneous g) (w148780 : G ∉ V.ideal) :
    ∃ (e e' : ℕ) (a : Fin (V.M + 1) → MvPolynomial (Fin (Y.M + 1)) k)
      (b : Fin (Y.M + 1) → MvPolynomial (Fin (V.M + 1)) k) (h : MvPolynomial (Fin (Y.M + 1)) k),
      0 < e ∧ (∀ i, (b i).IsHomogeneous e) ∧ (∀ i, (a i).IsHomogeneous e') ∧
        aeval Y.x (h * aeval a G) ≠ 0 ∧ ∀ y ∈ S,
          (fun i => aeval y (a i)) ∈ insert 0 {y : v506607 (V.M + 1) | V.w884527 y} ∧
            ∀ l, aeval (fun i => aeval y (a i)) (b l) = aeval y h * y l := by
  obtain ⟨i0, t, w038255, w846707, hgen⟩ := w306074 V
  obtain ⟨dA, A, w413276, hA, _, w586426, w769255⟩ := w387302 (k := k) Y.x 0 Y.x_zero t
    (fun i => by rw [Y.w501751]; exact IntermediateField.mem_top)
  obtain ⟨w187344, b, w514821, hbt, w055743⟩ := w621603 V.v777681.val t i0 w038255 Y.x Y.x_zero
    (fun l => hgen (Y.x l))
  exact w242378 V Y.x Y.x_zero S hS G g hG t dA w187344 A w413276 hA w586426 w769255 b w514821 hbt w055743
    (fun p hp m hm => (w846707 p m hm).2 hp) (fun h0 => w148780 ((w846707 G g hG).1 h0))

end w112967

theorem w807282 : v405209 := by
  intro k _ _ V Y S G g hS hG w148780
  exact ⟨w112967.w236819 V, w112967.w340495 V Y S G g hS hG w148780⟩

end w439130.w772194

