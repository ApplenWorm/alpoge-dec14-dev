module
public import P.M15303

@[expose] public section

noncomputable section
namespace w387988.w530595
open NumberField Height Real Module MvPolynomial IsDedekindDomain w439130.w642147 w439130.w203918 w439130.V.w618655
  w387988.w233111 w387988.w054764

namespace w013893

abbrev w727059 (k n : ℕ) : Type := (Fin (k + 2) × Fin (k + 2)) ⊕ Fin (k + 2) ⊕ Fin n

def v094498 (k n : ℕ) (a : Fin (k + 2)) : MvPolynomial (w727059 k n ⊕ Unit ⊕ Fin (k + 2)) ℤ :=
  X (.inr (.inr a)) - X (.inr (.inl ())) - X (.inl (.inr (.inl a)))

variable {L : Type} [Field L] {k n : ℕ}

def v010477 (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ : L) : w727059 k n → L :=
  Sum.elim (fun p => v852754 ρ p.1 - v852754 ρ p.2) (Sum.elim (fun a => x₀ - v852754 ρ a) z)

def v779970 (ρ : Fin (k + 1) → L) (x₀ x : L) : Unit ⊕ Fin (k + 2) → L :=
  Sum.elim (fun _ => x - x₀) (fun a => x - v852754 ρ a)

def v466447 (L : Type) [Field L] (k : ℕ) : Unit → Unit ⊕ Fin (k + 2) → L := fun _ _ => 1

theorem w353196 (y : Unit ⊕ Fin (k + 2) → L) (I : Unit → Unit ⊕ Fin (k + 2)) :
    w015344 y (v466447 L k) I = (y (I ()))⁻¹ := by
  rw [w015344, Matrix.det_unique]
  simp [v466447]

theorem w201229 {g : ℕ} (hg : 4 ≤ g) (a : Fin (k + 2)) : v992012 g (v094498 k n a) := by
  constructor
  · have h1 := totalDegree_sub (X (.inr (.inr a)) - X (.inr (.inl ())) : MvPolynomial (w727059 k n ⊕ Unit ⊕ Fin (k + 2)) ℤ)
      (X (.inl (.inr (.inl a))))
    have h2 := totalDegree_sub (X (.inr (.inr a)) : MvPolynomial (w727059 k n ⊕ Unit ⊕ Fin (k + 2)) ℤ) (X (.inr (.inl ())))
    simp only [totalDegree_X] at h1 h2
    unfold v094498
    omega
  · have hs : (v094498 k n a).support ⊆ {Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
        Finsupp.single (.inl (.inr (.inl a))) 1} := by
      intro m hm
      have h := support_sub _ _ _ hm
      rcases Finset.mem_union.mp h with h | h
      · rcases Finset.mem_union.mp (support_sub _ _ _ h) with h | h <;> simp_all [support_X]
      · simp_all [support_X]
    have hc : ∀ m, ((v094498 k n a).coeff m).natAbs ≤ 3 := by
      intro m
      simp only [v094498, coeff_sub, coeff_X]
      split_ifs <;> simp
    calc ∑ m ∈ (v094498 k n a).support, ((v094498 k n a).coeff m).natAbs
        ≤ ∑ m ∈ ({Finsupp.single (.inr (.inr a)) 1, Finsupp.single (.inr (.inl ())) 1,
          Finsupp.single (.inl (.inr (.inl a))) 1} : Finset _), ((v094498 k n a).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ ≤ 3 * 3 := by
          refine (Finset.sum_le_card_nsmul _ _ 3 fun m _ => hc m).trans ?_
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right 3 Finset.card_le_three
      _ ≤ 2 ^ g := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hg)

theorem v930985 (ρ : Fin (k + 1) → L) (z : Fin n → L) (x₀ x : L) :
    w768047 (v094498 k n) (v010477 ρ z x₀) (v779970 ρ x₀ x) (v466447 L k) := by
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · simp [v094498, v010477, v779970]
  · have : (Matrix.of fun i j => aeval (Sum.elim (v010477 ρ z x₀) (v779970 ρ x₀ x))
        (pderiv (.inr (.inr j)) (v094498 k n i))) = 1 := by
      ext i j
      simp [v094498, pderiv_X, Pi.single_apply, Matrix.one_apply]
    rw [this, Matrix.det_one]
    exact one_ne_zero
  · simp [v466447]
  · simp [v466447, v094498, pderiv_X, Pi.single_apply]


theorem w203928 (H : MvPolynomial Unit L) : (uniqueAlgEquiv L Unit H).natDegree ≤ H.totalDegree := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [uniqueAlgEquiv_monomial]
  exact (Polynomial.natDegree_monomial_le _).trans
    ((monomial_le_degreeOf () hd).trans (degreeOf_le_totalDegree H ()))

theorem v801495 (ρ : Fin (k + 1) → L) (x₀ : L) (X : Finset L) (N : ℕ) (hN : N < X.card) :
    v527894 N ((fun x => (v779970 ρ x₀ x, v466447 L k)) '' (X : Set L)) := by
  classical
  intro H hH w795580
  by_contra w264725
  push Not at w264725
  set P := uniqueAlgEquiv L Unit H with w799076
  have hP : P ≠ 0 := (map_ne_zero_iff _ (uniqueAlgEquiv L Unit).injective).mpr hH
  have w432456 : ∀ x ∈ X, P.IsRoot (x - x₀) := by
    intro x hx
    have h0 := w264725 _ ⟨x, hx, rfl⟩
    have e := eval₂_const_uniqueAlgEquiv (f := H) (φ := RingHom.id L) (a := x - x₀)
    simp only [Polynomial.IsRoot, Polynomial.eval]
    rw [e]
    simpa [v779970] using h0
  have hsub : X.image (· - x₀) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (w432456 x hx))
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (sub_left_injective)] at h1
  have h2 := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
  have h3 : P.natDegree ≤ H.totalDegree := w203928 H
  omega

theorem w446252 {ρ : Fin (k + 1) → L} {J : ℝ} [NumberField L] (w513829 : 0 ≤ J)
    (hρ : ∀ j, logHeight₁ (ρ j) ≤ J) (a : Fin (k + 2)) : logHeight₁ (v852754 ρ a) ≤ J := by
  refine Fin.cases ?_ (fun j => ?_) a
  · simpa [v852754] using w513829
  · simpa [v852754] using hρ j

theorem w568108 [NumberField L] {J : ℝ} (w795580 : finrank ℚ L ≤ n) (w513829 : 1 ≤ J) {u v : L}
    (hu : logHeight₁ u ≤ J) (w573381 : logHeight₁ v ≤ J) : logHeight₁ (u - v) ≤ (n + 2) * J := by
  have h := logHeight₁_sub_le u v
  rw [totalWeight_eq_finrank] at h
  have w463900 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2 : (finrank ℚ L : ℝ) * Real.log 2 ≤ n * J :=
    mul_le_mul (by exact_mod_cast w795580) (w463900.trans w513829) (Real.log_nonneg (by norm_num)) (by positivity)
  nlinarith

theorem w450224 [NumberField L] (w : FinitePlace L) {y : L} (hy : y ≠ 0) :
    w y = 1 ↔ w698702 (FinitePlace.maximalIdeal w) y = 0 := by
  have w107972 : (FinitePlace.maximalIdeal w).valuation L y ≠ 0 := by simpa using hy
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ _ (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _))]
  constructor
  · intro h
    simp only [w698702, h, WithZero.log_one, neg_zero]
  · intro h
    have h' : WithZero.log ((FinitePlace.maximalIdeal w).valuation L y) = 0 := by simpa [w698702] using h
    rw [← WithZero.exp_log w107972, h', WithZero.exp_zero]

theorem w993419 [NumberField L] {A E : ℝ} {F : FinitePlace L → ℝ} {c : FinitePlace L → Prop}
    {dec : DecidablePred c} (h : A + ∑ᶠ w, (F w - if c w then w439130.V.w874488.w370835 w else 0) ≤ E)
    (S : Set (HeightOneSpectrum (𝓞 L))) {U : Set (FinitePlace L)} (hU : U.Finite) (hF : ∀ w, F w ≠ 0 → w ∈ U)
    (hc : ∀ w, c w → w ∈ U ∧ FinitePlace.maximalIdeal w ∈ S)
    (hS : ∀ w, FinitePlace.maximalIdeal w ∈ S → w ∈ U) : A + ∑ᶠ w, F w ≤ w341241 S + E := by
  have hG : ∀ w, (if c w then w439130.V.w874488.w370835 w else 0) ≠ 0 → w ∈ U := by
    intro w hw
    by_cases w351557 : c w
    · exact (hc w w351557).1
    · simp [w351557] at hw
  rw [finsum_sub_distrib (hU.subset hF) (hU.subset hG)] at h
  have hI : ∀ w : FinitePlace L, (if c w then w439130.V.w874488.w370835 w else 0) ≤
      S.indicator w370835 (FinitePlace.equivHeightOneSpectrum w) := by
    intro w
    by_cases w351557 : c w
    · simp only [w351557, ↓reduceIte, FinitePlace.equivHeightOneSpectrum_apply, Set.indicator_of_mem (hc w w351557).2]
      rfl
    · simp only [w351557, ↓reduceIte]
      exact Set.indicator_nonneg (fun v _ => Real.log_natCast_nonneg _) _
  have hle : ∑ᶠ w, (if c w then w439130.V.w874488.w370835 w else 0) ≤ w341241 S := by
    calc _ ≤ ∑ᶠ w, S.indicator w370835 (FinitePlace.equivHeightOneSpectrum w) :=
          finsum_le_finsum (hU.subset hG) (hU.subset fun w hw => hS w (Set.mem_of_indicator_ne_zero hw)) hI
      _ = ∑ᶠ v, S.indicator w370835 v := finsum_comp_equiv _
      _ = w341241 S := (finsum_mem_def _ _).symm
  linarith

end w013893

open w013893 in
theorem w436975 (w599872 : w268108) (G : ℕ → ℕ) (fibre : w607234 G) : w013893 G := by
  intro k n g J θ L _ _ ρ z w₀ x₀ X w999132 hL hg w513829 hθ w663229 hρ w178376 w355847 w761201 hx₀ hX hcard
  classical
  have w753256 : Fintype.card (w727059 k n ⊕ Unit ⊕ Fin (k + 2)) ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith
  obtain ⟨p, hpT, hp⟩ := fibre g (w727059 k n) Unit (Fin (k + 2)) (v094498 k n) w753256
    (fun a => w201229 (by nlinarith) a) L (hL.1.trans (by nlinarith)) (v010477 ρ z x₀)
    ((fun x => (v779970 ρ x₀ x, v466447 L k)) '' (X : Set L)) (by rintro _ ⟨x, -, rfl⟩; exact v930985 ρ z x₀ x)
    (v801495 ρ x₀ X _ hcard)
  obtain ⟨x, w912682, rfl⟩ := hpT
  refine ⟨x, w912682, ?_⟩
  obtain ⟨hxr, hxx₀, hxh, hcell⟩ := hX x w912682
  have w713276 : ∀ a, x - v852754 ρ a ≠ 0 := fun a => Finset.prod_ne_zero_iff.mp hxr a (Finset.mem_univ a)
  have w776291 : x - x₀ ≠ 0 := sub_ne_zero.mpr hxx₀
  obtain ⟨w967804, bL, hH⟩ := w599872 L (k + 1) (fun a => (x - v852754 ρ a)⁻¹) (fun a => inv_ne_zero (w713276 a))
  let a' : InfinitePlace L → Unit → Unit ⊕ Fin (k + 2) :=
    fun w => if w = w₀ then fun _ => .inl () else fun _ => .inr (w967804 w)
  let b' : FinitePlace L → Unit → Unit ⊕ Fin (k + 2) := fun w _ => .inr (bL w)
  have ha' : ∀ w, w015344 (v779970 ρ x₀ x) (v466447 L k) (a' w) ≠ 0 := by
    intro w
    rw [w353196]
    simp only [a']
    split_ifs <;> simp [v779970, w776291, w713276]
  have hb' : ∀ w, w015344 (v779970 ρ x₀ x) (v466447 L k) (b' w) ≠ 0 := by
    intro w
    rw [w353196]
    simp [b', v779970, w713276]
  have key := hp a' b' ha' hb'
  simp only [w353196, b', v779970, Sum.elim_inr] at key
  have hinf : ∑ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - v852754 ρ (w967804 w))⁻¹) - log θ ≤
      ∑ w : InfinitePlace L, (w.mult : ℝ) *
        log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - v852754 ρ a) (a' w ()))⁻¹) := by
    have w220495 : ∀ w : InfinitePlace L, (w.mult : ℝ) * log (w (x - v852754 ρ (w967804 w))⁻¹) +
        (if w = w₀ then -log θ else 0) ≤
        (w.mult : ℝ) * log (w (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - v852754 ρ a) (a' w ()))⁻¹) := by
      intro w
      by_cases hw : w = w₀
      · have hA : 0 < w (x - x₀) := w.pos_iff.mpr w776291
        have hB : 0 < w (x - v852754 ρ (w967804 w)) := w.pos_iff.mpr (w713276 _)
        have hl : log (w (x - x₀)) ≤ log θ + log (w (x - v852754 ρ (w967804 w))) := by
          rw [← Real.log_mul hθ.ne' hB.ne']
          exact Real.log_le_log hA (hw ▸ hcell _)
        have hm : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
        have hlt : log θ ≤ 0 := Real.log_nonpos hθ.le w663229
        simp only [a', hw, ite_true, Sum.elim_inl, map_inv₀, Real.log_inv]
        rw [← hw]
        nlinarith
      · simp [a', hw]
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => w220495 w
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ w₀] at hsum
    simpa [sub_eq_add_neg] using hsum
  set U : Set (FinitePlace L) := ⋃ a, Function.mulSupport fun w : FinitePlace L => w (x - v852754 ρ a) with w119769
  have hU : U.Finite := Set.finite_iUnion fun a => FinitePlace.hasFiniteMulSupport (w713276 a)
  have w775804 : ∀ w (a : Fin (k + 2)), w (x - v852754 ρ a) ≠ 1 → w ∈ U := fun w a h =>
    Set.mem_iUnion.mpr ⟨a, Function.mem_mulSupport.mpr h⟩
  have hfin := w993419 key (w600003 ρ x \ (w544684 ρ ∪ w600003 ρ x₀ ∪ w360184 z)) hU ?_ ?_ ?_
  rotate_left
  · intro w hw
    refine w775804 w (bL w) fun h1 => hw ?_
    rw [map_inv₀, h1, inv_one, Real.log_one]
  · rintro w ⟨w639332, -, hs⟩
    refine ⟨w775804 w _ hs, ⟨bL w, fun h0 => hs ((w450224 w (w713276 _)).mpr h0)⟩, ?_⟩
    simp only [Set.mem_union, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨a, b, hab, w472461⟩
      have hnz : v852754 ρ a - v852754 ρ b ≠ 0 := sub_ne_zero.mpr (hρ.2.ne hab)
      exact w472461 ((w450224 w hnz).mp (w639332 (.inl (a, b)) hnz))
    · rintro ⟨a, w472461⟩
      have hnz : x₀ - v852754 ρ a ≠ 0 := Finset.prod_ne_zero_iff.mp hx₀ a (Finset.mem_univ a)
      exact w472461 ((w450224 w hnz).mp (w639332 (.inr (.inl a)) hnz))
    · rintro ⟨j, w472461⟩
      by_cases hz : z j = 0
      · exact w472461 (by simp [hz, w698702])
      · exact w472461 ((w450224 w hz).mp (w639332 (.inr (.inr j)) hz))
  · rintro w ⟨⟨a, w472461⟩, -⟩
    exact w775804 w a fun h1 => w472461 ((w450224 w (w713276 a)).mp h1)
  have hr := w446252 (by linarith) w178376
  have hcf : ∀ j, logHeight₁ (v010477 ρ z x₀ j) ≤ (n + 2) * J := by
    rintro (⟨a, b⟩ | a | j)
    · exact w568108 hL.1 w513829 (hr a) (hr b)
    · exact w568108 hL.1 w513829 w761201 (hr a)
    · have := w355847 j
      simp only [v010477, Sum.elim_inr]
      nlinarith
  have hq : ∀ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - v852754 ρ a) l) ≤ (n + 2) * J := by
    rintro (_ | a)
    · exact w568108 hL.1 w513829 hxh w761201
    · exact w568108 hL.1 w513829 hxh (hr a)
  have hs1 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j (_ : j ∈ Finset.univ) => hcf j
  have w344415 := Finset.sum_le_card_nsmul Finset.univ _ _ fun l (_ : l ∈ Finset.univ) => hq l
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    nsmul_eq_mul] at hs1 w344415
  push_cast at hs1 w344415
  have w629548 : (k : ℝ) ≤ n := by exact_mod_cast w999132
  have w810971 : ((k + 2) * (k + 2) + (k + 2 + n) + (1 + (k + 2)) : ℝ) ≤ (n + 4) ^ 2 := by nlinarith
  have w273250 : (0 : ℝ) ≤ (n + 2) * J := by positivity
  set S1 := ∑ j, logHeight₁ (v010477 ρ z x₀ j) with hS1
  set w649985 := ∑ l, logHeight₁ (Sum.elim (fun _ : Unit => x - x₀) (fun a => x - v852754 ρ a) l) with hS2
  have hsum : S1 + w649985 ≤ (n + 4) ^ 2 * ((n + 2) * J) := by
    have := mul_le_mul_of_nonneg_right w810971 w273250
    nlinarith
  have hA : S1 + w649985 + log |(discr L : ℝ)| ≤ (n + 4) ^ 3 * J := by
    have h2 : (1 : ℝ) ≤ 2 * (n + 4) ^ 2 := by nlinarith
    nlinarith [hL.2]
  have hg0 : (0 : ℝ) < g := by
    have : 0 < g := lt_of_lt_of_le (by positivity) hg
    exact_mod_cast this
  have hE : 1 / ((g : ℝ) + 1) * (S1 + w649985) + log |(discr L : ℝ)| / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / g := by
    have e1 : 1 / ((g : ℝ) + 1) * (S1 + w649985) + log |(discr L : ℝ)| / ((g : ℝ) + 1) =
        (S1 + w649985 + log |(discr L : ℝ)|) / ((g : ℝ) + 1) := by ring
    have hN : (0 : ℝ) ≤ (n + 4) ^ 3 * J := mul_nonneg (by positivity) (by linarith)
    rw [e1]
    calc (S1 + w649985 + log |(discr L : ℝ)|) / ((g : ℝ) + 1) ≤ (n + 4) ^ 3 * J / ((g : ℝ) + 1) := by gcongr
      _ ≤ (n + 4) ^ 3 * J / g := div_le_div_of_nonneg_left hN hg0 (by linarith)
  have hc : w937487 ρ x = logHeight fun a => (x - v852754 ρ a)⁻¹ := rfl
  rw [hc, hH]
  linarith
end w387988.w530595
