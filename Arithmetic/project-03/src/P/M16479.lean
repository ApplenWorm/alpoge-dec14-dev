module
public import P.M91100
public import P.M55940
public import P.M99598
public import P.M61779
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w544918 (g M : ℕ) : Subalgebra ℂ (w034115 g) := Algebra.adjoin ℂ (w666587 g M : Set (w034115 g))

structure w841679 (g M : ℕ) where
  coeff : w594081 g → w935068 g M → ℚ
  w188392 : AlgebraicIndependent ℂ fun i => ∑ a, (coeff i a : ℂ) • w252331 (g := g) M a
  integral : ∀ a, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (w594081 g) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
    w252331 M a ^ m + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun i => ∑ b, (coeff i b : ℂ) • w252331 (g := g) M b) (Q (m - i)) * w252331 M a ^ i = 0

def w841679.v489398 {M : ℕ} (N : w841679 g M) (i : w594081 g) : w034115 g :=
  ∑ a, (N.coeff i a : ℂ) • w252331 M a

private theorem w007899 {σ : Type*} (y : σ → w034115 g) (hy : ∀ i, w912376 1 (y i))
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) : w912376 k (MvPolynomial.aeval y P) := by
  classical
  have w462571 : ∀ i (e : ℕ), w912376 e (y i ^ e) := by
    intro i e
    induction e with
    | zero => simpa using w817499 (g := g) 1
    | succ e ih => rw [pow_succ]; exact ih.mul (hy i)
  have w728137 : ∀ (m : σ →₀ ℕ) (s : Finset σ), w912376 (∑ i ∈ s, m i) (∏ i ∈ s, y i ^ m i) := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simpa using w817499 (g := g) 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (w462571 a (m a)).mul ih
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (w912376 k) (fun _ _ ha hb => ha.add hb) (w583883 k) ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h := (w817499 (g := g) (P.coeff m)).mul (w728137 m m.support)
  rwa [zero_add, ← hP.degree_eq_sum_deg_support hm] at h

private theorem w285972 (M : ℕ) (P : MvPolynomial (w935068 g M) ℂ)
    (hP : MvPolynomial.aeval (w252331 (g := g) M) P = 0) (k : ℕ) :
    MvPolynomial.aeval (w252331 (g := g) M) (MvPolynomial.homogeneousComponent k P) = 0 := by
  have hG : ∀ d, w912376 d (MvPolynomial.aeval (w252331 (g := g) M)
      (MvPolynomial.homogeneousComponent d P)) := fun d =>
    w007899 _ (w246717 M) (MvPolynomial.homogeneousComponent_isHomogeneous d P)
  have hs : ∑ d ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval (w252331 (g := g) M) (MvPolynomial.homogeneousComponent d P) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  rcases lt_or_ge k (P.totalDegree + 1) with hk | hk
  · exact w521681 hG hs k hk
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero]

private theorem w152763 {A J ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Fintype ι]
    (y : J → A) {r : ℕ} (w : Fin r → A) (hw : ∀ i, w i ∈ Algebra.adjoin ℂ (Set.range y))
    (hint : ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ),
      y j ^ m + ∑ i ∈ Finset.range m, MvPolynomial.aeval w (Q (m - i)) * y j ^ i = 0)
    (f : ι → J) (hf : AlgebraicIndependent ℂ fun s => y (f s)) : Fintype.card ι ≤ r := by
  classical
  set T := Algebra.adjoin ℂ (Set.range y)
  let y' : J → T := fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin r → T := fun i => ⟨w i, hw i⟩
  let R := Algebra.adjoin ℂ (Set.range w')
  have w107972 : ∀ P, ((MvPolynomial.aeval w' P : T) : A) = MvPolynomial.aeval w P := fun P =>
    MvPolynomial.comp_aeval_apply (f := w') T.val P
  have hmem : ∀ P : MvPolynomial (Fin r) ℂ, MvPolynomial.aeval w' P ∈ R := fun P => by
    show _ ∈ Algebra.adjoin ℂ (Set.range w')
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have w110784 : ∀ j, IsIntegral R (y' j) := by
    intro j
    obtain ⟨m, Q, hQ⟩ := hint j
    refine ⟨Polynomial.X ^ m + ∑ i : Fin m,
      Polynomial.C (⟨MvPolynomial.aeval w' (Q (m - i)), hmem _⟩ : R) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply Subtype.val_injective
    rw [show ((0 : T) : A) = 0 from rfl, ← hQ, ← Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.aeval w (Q (m - i)) * y j ^ i)]
    simp [Polynomial.eval₂_finsetSum, y', w107972]
  have w264725 : Algebra.IsIntegral R T := by
    constructor
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact w110784 j
    | algebraMap c =>
      show IsIntegral R (algebraMap ℂ T c)
      rw [IsScalarTower.algebraMap_apply ℂ R T]
      exact isIntegral_algebraMap
    | add x z hx hz ihx ihz => exact ihx.add ihz
    | mul x z hx hz ihx ihz => exact ihx.mul ihz
  have : Algebra.IsAlgebraic R T := Algebra.IsIntegral.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w')
  have h2 : Cardinal.mk (Set.range w') ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
  have h3 := (AlgebraicIndependent.of_comp T.val (x := fun s => y' (f s)) hf).cardinalMk_le_trdeg
  have h4 := h3.trans (h1.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h4
  exact_mod_cast h4

private theorem w686284 {M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∃ f : Frame g M, AlgebraicIndependent ℂ fun s => w252331 (g := g) M (f s) := by
  obtain ⟨K, -, w800715⟩ := w682951 g hL.w219980
  obtain ⟨C, hC, w863140⟩ := w800715 M hL.v585129 hL.w054646
  obtain ⟨t, ht⟩ := w208607 (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.w592122 le_rfl _ ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (w863140 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, w593078 M (Γ.act (w708874 t)) f ≠ 0 := by
    by_contra! H
    have h0 : w593078 M (Γ.act (w708874 t)) = 0 := funext H
    rw [h0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := w959643 hΓ.1 1
  have w365541 : w725268 M f ≠ 0 := by
    intro h0
    have h := w629404 M f x
    rw [h0, hx, hx1, one_pow, one_mul] at h
    exact hf (h.symm.trans rfl)
  have w083319 : w999892.v882934 (fun s => w252331 (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply w365541
    rw [w725268, w637918, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (w144373 g : Set (w594081 g → ℂ)) :=
    fun x hx y hy a b ha hb hab => w947913 hx hy ha hb hab
  exact ⟨f, w999892.w924973 hconv.isPreconnected w083319⟩

theorem w648893 {M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    Nonempty (w841679 g M) := by
  classical
  have w592256 := w914698 hL
  obtain ⟨f, hf⟩ := w686284 hL
  obtain ⟨r, l, hind, hint⟩ :=
    w632292 (w252331 (g := g) M) (w285972 M)
  have hle : r ≤ Fintype.card (w594081 g) := by
    have hmem : ∀ i, ∑ a, (l i a : ℂ) • w252331 (g := g) M a ∈ w666587 g M := fun i =>
      Subalgebra.sum_mem _ fun a _ => by
        rw [Rat.cast_smul_eq_qsmul ℂ]
        exact Subalgebra.smul_mem _ (w343485 M a) _
    let v : Fin r → w666587 g M := fun i => ⟨_, hmem i⟩
    have hq : AlgebraicIndependent ℚ v :=
      AlgebraicIndependent.of_comp (w666587 g M).val
        (hind.restrictScalars (K := ℂ) (algebraMap ℚ ℂ).injective)
    have h1 := hq.cardinalMk_le_trdeg.trans w592256
    rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
    exact_mod_cast h1
  have w112245 : Fintype.card (w594081 g) ≤ r := by
    refine w152763 (w252331 (g := g) M) (fun i => ∑ j, (l i j : ℂ) • w252331 (g := g) M j)
      (fun i => ?_) (fun j => ?_) f hf
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
    · obtain ⟨m, Q, -, -, hQ⟩ := hint j
      exact ⟨m, Q, hQ⟩
  have hr : Fintype.card (w594081 g) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  let e : w594081 g ≃ Fin r := Fintype.equivOfCardEq hr
  refine ⟨⟨fun i a => l (e i) a, hind.comp e e.injective, fun a => ?_⟩⟩
  obtain ⟨m, Q, hm, hQ, hQe⟩ := hint a
  refine ⟨m, fun i => MvPolynomial.rename e.symm (Q i), hm, fun i => (hQ i).rename_isHomogeneous, ?_⟩
  rw [← hQe]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_rename, Function.comp_def, Equiv.apply_symm_apply]

theorem w473439 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Nonempty (w841679 g M) := by
  obtain ⟨c, M₀, w140021⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w648893 (w140021 M hM w646646 h4)⟩

end w439130.w611278
