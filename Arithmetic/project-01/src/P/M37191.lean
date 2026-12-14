module
public import P.M84196
public import P.M49540
public import P.M07123
public import P.M65071
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

def w841679.v423051 {M : ℕ} (N : w841679 g M) (y : w034115 g) (w₀ : w594081 g → ℂ) :
    Set ℂ :=
  {v | ∃ x : w144373 g, (∀ i, (N.v489398 i).1 x = w₀ i) ∧ y.1 x = v}

open Classical in
def w841679.w500836 {M : ℕ} (N : w841679 g M) (y : w034115 g) (j : ℕ)
    (w₀ : w594081 g → ℂ) : ℂ :=
  if hf : (N.v423051 y w₀).Finite then hf.toFinset.val.esymm j else 0

private theorem w867438 {M : ℕ} (N : w841679 g M) (i : w594081 g) :
    N.v489398 i ∈ w544918 g M :=
  Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (w343485 M a)) _

private theorem w722255 {M : ℕ} (N : w841679 g M) (p : MvPolynomial (w594081 g) ℂ) :
    MvPolynomial.aeval N.v489398 p ∈ w544918 g M :=
  Algebra.adjoin_le (Set.range_subset_iff.2 (w867438 N))
    (by rw [Algebra.adjoin_range_eq_range_aeval]; exact AlgHom.mem_range_self _ p)

private theorem eval₂_mem {M : ℕ} (N : w841679 g M) (P : Polynomial (MvPolynomial (w594081 g) ℂ))
    {F : w034115 g} (hF : F ∈ w544918 g M) :
    P.eval₂ (MvPolynomial.aeval N.v489398).toRingHom F ∈ w544918 g M := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (w722255 N _) (Subalgebra.pow_mem _ hF n)

private theorem w877679 {M : ℕ} (N : w841679 g M) (p : MvPolynomial (w594081 g) ℂ)
    (x : w144373 g) : (MvPolynomial.aeval N.v489398 p).1 x = MvPolynomial.eval (fun i => (N.v489398 i).1 x) p := by
  change w999892.v080867 x (MvPolynomial.aeval N.v489398 p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  rfl

private theorem w680379 {M : ℕ} (N : w841679 g M) (P : Polynomial (MvPolynomial (w594081 g) ℂ))
    (F : w034115 g) (x : w144373 g) :
    (P.eval₂ (MvPolynomial.aeval N.v489398).toRingHom F).1 x =
      (P.map (MvPolynomial.eval fun i => (N.v489398 i).1 x)).eval (F.1 x) := by
  have h : (w999892.v080867 x).toRingHom.comp (MvPolynomial.aeval N.v489398).toRingHom =
      MvPolynomial.eval fun i => (N.v489398 i).1 x := RingHom.ext fun p => w877679 N p x
  change (w999892.v080867 x).toRingHom _ = _
  rw [Polynomial.hom_eval₂, h, Polynomial.eval_map]
  rfl

private theorem exists_eval₂_eq_zero {M : ℕ} (N : w841679 g M) {F : w034115 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.v489398)) F) :
    ∃ P : Polynomial (MvPolynomial (w594081 g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.v489398).toRingHom F = 0 := by
  obtain ⟨p, hp, w675870⟩ := hF
  have hind : AlgebraicIndependent ℂ N.v489398 := N.w188392
  let e := hind.aevalEquiv
  refine ⟨p.map e.symm.toAlgHom.toRingHom, fun h => hp (Polynomial.map_injective _ e.symm.injective
    (h.trans (Polynomial.map_zero _).symm)), ?_⟩
  have he : (MvPolynomial.aeval N.v489398).toRingHom.comp e.symm.toAlgHom.toRingHom =
      algebraMap (Algebra.adjoin ℂ (Set.range N.v489398)) (w034115 g) := by
    refine RingHom.ext fun a => ?_
    have := hind.algebraMap_aevalEquiv (e.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  rw [Polynomial.eval₂_map, he, ← Polynomial.aeval_def, w675870]

private theorem w702970 {M : ℕ} (N : w841679 g M) {F : w034115 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.v489398)) F) (hF0 : F ≠ 0) :
    ∃ q : MvPolynomial (w594081 g) ℂ, q ≠ 0 ∧
      ∀ x : w144373 g, MvPolynomial.eval (fun i => (N.v489398 i).1 x) q ≠ 0 → F.1 x ≠ 0 := by
  obtain ⟨P, hP, w887421⟩ := exists_eval₂_eq_zero N hF
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [map_zero, sub_zero] at hPQ hQ
  have hQF : Q.eval₂ (MvPolynomial.aeval N.v489398).toRingHom F = 0 := by
    rw [hPQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at w887421
    exact (mul_eq_zero.1 w887421).resolve_left (pow_ne_zero _ hF0)
  refine ⟨Q.coeff 0, fun h => hQ (Polynomial.X_dvd_iff.2 h), fun x hx w644548 => hx ?_⟩
  have h := w680379 N Q F x
  rw [hQF, w644548, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h
  exact h.symm

private theorem w650838 {M : ℕ} (N : w841679 g M) {F : w034115 g}
    (hF : IsAlgebraic (Algebra.adjoin ℂ (Set.range N.v489398)) F) :
    ∃ P : Polynomial (MvPolynomial (w594081 g) ℂ), P ≠ 0 ∧ P.eval₂ (MvPolynomial.aeval N.v489398).toRingHom F = 0 ∧
      P.derivative.eval₂ (MvPolynomial.aeval N.v489398).toRingHom F ≠ 0 := by
  classical
  have hex : ∃ n, ∃ P : Polynomial (MvPolynomial (w594081 g) ℂ), P ≠ 0 ∧
      P.eval₂ (MvPolynomial.aeval N.v489398).toRingHom F = 0 ∧ P.natDegree = n := by
    obtain ⟨P, hP, w887421⟩ := exists_eval₂_eq_zero N hF
    exact ⟨_, P, hP, w887421, rfl⟩
  obtain ⟨P, hP, w887421, w773064⟩ := Nat.find_spec hex
  refine ⟨P, hP, w887421, fun hD => ?_⟩
  by_cases hd : P.natDegree = 0
  · have hinj : Function.Injective (MvPolynomial.aeval N.v489398) := N.w188392
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at w887421
    have h0 : P.coeff 0 = 0 := hinj (w887421.trans (map_zero _).symm)
    exact hP (by rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero])
  · have h1 := Nat.find_min' hex ⟨P.derivative, Polynomial.derivative_ne_zero.2 hd, hD, rfl⟩
    have h2 := Polynomial.natDegree_derivative_lt hd
    omega

private theorem w936188 (D : Derivation ℂ (w034115 g) (w034115 g)) (f : w594081 g → w034115 g)
    (P : MvPolynomial (w594081 g) ℂ) :
    D (MvPolynomial.aeval f P) = ∑ s, MvPolynomial.aeval f (MvPolynomial.pderiv s P) * D (f s) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have h2 : ∑ s, MvPolynomial.aeval f (p * MvPolynomial.pderiv s (MvPolynomial.X i)) * D (f s) =
        MvPolynomial.aeval f p * D (f i) := by
      rw [Finset.sum_eq_single i (fun s _ hs => by rw [MvPolynomial.pderiv_X_of_ne (Ne.symm hs)]; simp)
        (by simp)]
      simp
    simp only [MvPolynomial.pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, h2]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum,
      add_comm]
    simp only [map_mul, MvPolynomial.aeval_X]
    congr 1
    exact Finset.sum_congr rfl fun s _ => by ring

private theorem w211888 {M : ℕ} (N : w841679 g M) (D : Derivation ℂ (w034115 g) (w034115 g))
    (P : Polynomial (MvPolynomial (w594081 g) ℂ)) (z : w034115 g) :
    D (P.eval₂ (MvPolynomial.aeval N.v489398).toRingHom z) =
      P.derivative.eval₂ (MvPolynomial.aeval N.v489398).toRingHom z * D z +
        ∑ i, (P.sum fun n a => z ^ n * MvPolynomial.aeval N.v489398 (MvPolynomial.pderiv i a)) * D (N.v489398 i) := by
  have w197245 : P.derivative.eval₂ (MvPolynomial.aeval N.v489398).toRingHom z =
      P.sum fun n a => MvPolynomial.aeval N.v489398 a * n * z ^ (n - 1) := by
    rw [Polynomial.derivative_apply, Polynomial.eval₂_sum]
    simp [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  rw [w197245, Polynomial.eval₂_eq_sum]
  simp only [Polynomial.sum_def, map_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Derivation.leibniz,
    Derivation.leibniz_pow, w936188, smul_eq_mul, nsmul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem w687653 {M : ℕ} (N : w841679 g M)
    (halg : ∀ F ∈ w544918 g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.v489398)) F) (f : Frame g M)
    (hf : w725268 M f ≠ 0) : ∃ q : MvPolynomial (w594081 g) ℂ, q ≠ 0 ∧
      ∀ x : w144373 g, MvPolynomial.eval (fun i => (N.v489398 i).1 x) q ≠ 0 → (w999892.v882934 N.v489398).1 x ≠ 0 := by
  have hθ : ∀ s, w252331 M (f s) ∈ w544918 g M := fun s => Algebra.subset_adjoin (w343485 M _)
  choose P _ hPz w513159 using fun s => w650838 N (halg _ (hθ s))
  choose q w190203 hq using fun s => w702970 N (halg _ (eval₂_mem N (P s).derivative (hθ s))) (w513159 s)
  obtain ⟨q₀, w639283, hq₀⟩ := w702970 N (halg _ (Algebra.subset_adjoin (w616626 M f))) hf
  refine ⟨q₀ * ∏ s, q s, mul_ne_zero w639283 (Finset.prod_ne_zero_iff.2 fun s _ => w190203 s), fun x hx w513829 => ?_⟩
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hx
  let e : w594081 g → w034115 g := fun s => (P s).derivative.eval₂ (MvPolynomial.aeval N.v489398).toRingHom (w252331 M (f s))
  let c : Matrix (w594081 g) (w594081 g) (w034115 g) := Matrix.of fun s i =>
    -((P s).sum fun n a => w252331 M (f s) ^ n * MvPolynomial.aeval N.v489398 (MvPolynomial.pderiv i a))
  have w841431 : Matrix.diagonal e * Matrix.of (fun s t => w999892.w459871 (w144373 g) (Pi.single t 1) (w252331 M (f s))) =
      c * Matrix.of (fun i t => w999892.w459871 (w144373 g) (Pi.single t 1) (N.v489398 i)) := by
    refine Matrix.ext fun s t => ?_
    have h := w211888 N (w999892.w459871 (w144373 g) (Pi.single t 1)) (P s) (w252331 M (f s))
    rw [hPz s, map_zero] at h
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [Matrix.of_apply, c, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h.symm
  have w573381 := congrArg (w999892.v080867 x) (congrArg Matrix.det w841431)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, map_mul, map_mul, map_prod] at w573381
  change _ * (w999892.v882934 fun s => w252331 M (f s)).1 x = _ * (w999892.v882934 N.v489398).1 x at w573381
  rw [w513829, mul_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at w573381
  rcases w573381 with ⟨s, -, hs⟩ | w551663
  · exact hq s x (hx.2 s (Finset.mem_univ s)) hs
  · apply hq₀ x hx.1
    change w999892.v080867 x (w637918 fun s => w252331 M (f s)) = 0
    rw [w637918, map_smul, map_mul]
    change _ • (_ * (w999892.v882934 fun s => w252331 M (f s)).1 x) = 0
    rw [w551663, mul_zero, smul_zero]

private theorem w119434 {M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∃ f : Frame g M, w725268 M f ≠ 0 := by
  obtain ⟨K, -, hK⟩ := w682951 g hL.w219980
  obtain ⟨C, hC, w413845⟩ := hK M hL.v585129 hL.w054646
  obtain ⟨t, ht⟩ := w208607 (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.w592122 le_rfl (w708874 t) ht
  have hpos := lt_of_lt_of_le (mul_pos hC (Real.exp_pos _)) (w413845 _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, w593078 M (Γ.act (w708874 t)) f ≠ 0 := by
    by_contra! H
    rw [show w593078 M (Γ.act (w708874 t)) = 0 from funext H, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hκ⟩ := w959643 hΓ.1 1
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 := w629404 M f x
  rw [h0, hκ, hx, one_pow, one_mul] at h1
  exact h1.symm

private theorem w426699 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∃ f : Frame g M, w725268 M f ≠ 0 := by
  obtain ⟨c, M₀, hL⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w119434 (hL M hM w646646 h4)⟩

theorem w841679.w408685 {M : ℕ} {c : ℝ} (hL : w045875 g c M) :
    ∀ (N : w841679 g M) (y : w034115 g), y ∈ w544918 g M →
      ∃ (δ : MvPolynomial (w594081 g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.v423051 y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.w500836 y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.w500836 y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  intro N y hy
  have halg : ∀ F ∈ w544918 g M, IsAlgebraic (Algebra.adjoin ℂ (Set.range N.v489398)) F :=
    fun F hF => w841679.w579621 hL N F hF
  obtain ⟨δ₀, hδ₀, w031074⟩ := w841679.w279797 hL N
  obtain ⟨C, D, hCD⟩ := w841679.w725819 hL N y hy
  obtain ⟨f, hf⟩ := w119434 hL
  obtain ⟨w629516, w431438, w768266⟩ := w687653 N halg f hf
  obtain ⟨P, hP0, w595624, w513159⟩ := w650838 N (halg y hy)
  obtain ⟨w914363, hqd0, w146431⟩ := w702970 N (halg _ (eval₂_mem N P.derivative hy)) w513159
  have hδ : δ₀ * P.leadingCoeff * w914363 * w629516 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hδ₀ (Polynomial.leadingCoeff_ne_zero.2 hP0)) hqd0) w431438
  have hUf : ∀ w₀ : w594081 g → ℂ, MvPolynomial.eval w₀ (δ₀ * P.leadingCoeff * w914363 * w629516) ≠ 0 →
      MvPolynomial.eval w₀ δ₀ ≠ 0 ∧ MvPolynomial.eval w₀ P.leadingCoeff ≠ 0 ∧
        MvPolynomial.eval w₀ w914363 ≠ 0 ∧ MvPolynomial.eval w₀ w629516 ≠ 0 := by
    intro w₀ hw₀
    simp only [map_mul, mul_ne_zero_iff] at hw₀
    exact ⟨hw₀.1.1.1, hw₀.1.1.2, hw₀.1.2, hw₀.2⟩
  have w361248 : ∀ w₀, N.v423051 y w₀ = w518246 (fun x i => (N.v489398 i).1 x) y.1 w₀ := fun w₀ =>
    Set.ext fun v => by simp only [w841679.v423051, w518246, Set.mem_ofPred_eq, funext_iff]
  have hU := w711430 hδ
  obtain ⟨K, hK, hdiff⟩ := w504749 (fun x i => (N.v489398 i).1 x) y.1
    (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) hU.isPreconnected hU.nonempty P
    (fun x => by rw [← w680379 N P y x, w595624]; rfl)
    (fun w₀ hw₀ h0 => (hUf w₀ hw₀).2.1 (by simpa [Polynomial.coeff_map] using congrArg (·.coeff P.natDegree) h0))
    (fun x hx => by rw [Polynomial.derivative_map, ← w680379 N P.derivative y x]; exact w146431 x (hUf _ hx).2.2.1)
    (fun x hx => by
      obtain ⟨r, ψ, hr, w572745, w774950, hψ⟩ := w999892.w173409 N.v489398 x (w768266 x (hUf _ hx).2.2.2)
      refine ⟨r, hr, fun v => w999892.v973109 y (ψ v), fun v w573381 =>
        (w999892.w657559 y (hψ v w573381).1).comp_differentiableWithinAt v (w572745 v w573381), ?_, ?_⟩
      · change w999892.v973109 y (ψ fun i => (N.v489398 i).1 x) = y.1 x
        rw [w774950]
        exact w999892.w748008 y x
      · intro u hu
        obtain ⟨hu', w421116⟩ := hψ u hu
        exact ⟨⟨ψ u, hu'⟩, funext w421116, (w999892.w748008 y ⟨ψ u, hu'⟩).symm⟩)
    (fun w₀ hw₀ s hs => by
      obtain ⟨x₀, φ, hφ, hF⟩ := w031074 w₀ (hUf w₀ hw₀).1 s hs
      exact ⟨x₀, funext fun i => tendsto_nhds_unique (hF _ (w867438 N i))
        ((tendsto_pi_nhds.1 hs i).comp hφ.tendsto_atTop), φ, hφ, hF y hy⟩)
  have hfin : ∀ w₀, (w518246 (fun x i => (N.v489398 i).1 x) y.1 w₀).Finite → (N.v423051 y w₀).Finite :=
    fun w₀ hf => by rw [w361248]; exact hf
  have htf : ∀ w₀ (h1 : (N.v423051 y w₀).Finite) (hf : (w518246 (fun x i => (N.v489398 i).1 x) y.1 w₀).Finite),
      h1.toFinset = hf.toFinset := fun w₀ h1 hf => Finset.ext fun v => by
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, w361248]
  refine ⟨_, K, hδ, fun w₀ hw₀ => ?_, fun j => hdiff j _ fun w₁ _ hf => ?_, fun j => ?_⟩
  · obtain ⟨hf, hc⟩ := hK w₀ hw₀
    exact ⟨hfin w₀ hf, by rw [htf _ _ hf, hc]⟩
  · rw [w841679.w500836, dite_eq_left (hfin w₁ hf), htf _ _ hf]
  · refine ⟨K.choose j * max C 0 ^ j, D * j, fun w₀ hw₀ => ?_⟩
    obtain ⟨hf, hc⟩ := hK w₀ hw₀
    rw [w841679.w500836, dite_eq_left (hfin w₀ hf), htf _ _ hf]
    have hb : ∀ v ∈ hf.toFinset, ‖v‖ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
      intro v w573381
      rw [Set.Finite.mem_toFinset] at w573381
      obtain ⟨x, hx, rfl⟩ := w573381
      calc ‖y.1 x‖ ≤ C * (1 + ‖fun i => (N.v489398 i).1 x‖) ^ D := hCD x
        _ ≤ max C 0 * (1 + ‖w₀‖) ^ D := by
          rw [show (fun i => (N.v489398 i).1 x) = w₀ from hx]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    calc _ ≤ (hf.toFinset.card.choose j : ℝ) * (max C 0 * (1 + ‖w₀‖) ^ D) ^ j := w896902 _ j hb
      _ = _ := by rw [hc, mul_pow, ← pow_mul, mul_assoc]

theorem w841679.w358187 (h : w005582) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M →
    4 ∣ M → ∀ (N : w841679 g M) (y : w034115 g), y ∈ w544918 g M →
      ∃ (δ : MvPolynomial (w594081 g) ℂ) (K : ℕ), δ ≠ 0 ∧
        (∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∃ hf : (N.v423051 y w₀).Finite, hf.toFinset.card = K) ∧
        (∀ j, DifferentiableOn ℂ (N.w500836 y j) {w₀ | MvPolynomial.eval w₀ δ ≠ 0}) ∧
        ∀ j, ∃ (C : ℝ) (D : ℕ), ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 →
          ‖N.w500836 y j w₀‖ ≤ C * (1 + ‖w₀‖) ^ D := by
  obtain ⟨c, M₀, hL⟩ := w254651 h g
  exact ⟨M₀, fun M hM w646646 h4 => w841679.w408685 (hL M hM w646646 h4)⟩

end w439130.w611278
