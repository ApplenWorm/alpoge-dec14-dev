module
public import P.M60333

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open w351061 MvPolynomial

theorem w858131 {K L : Type} [Field K] [NumberField K] [Field L] [CharZero L]
    (D : Derivation ℚ L L) (ι : K →+* L) (c : K) : D (ι c) = 0 := by
  have hint : IsIntegral ℚ (ι c) := (Algebra.IsIntegral.isIntegral (R := ℚ) c).map ι.toRatAlgHom
  have h0 : Polynomial.aeval (ι c) (minpoly ℚ (ι c)) = 0 := minpoly.aeval ℚ (ι c)
  have hsep : (minpoly ℚ (ι c)).Separable := (minpoly.irreducible hint).separable
  have hd := D.map_aeval (minpoly ℚ (ι c)) (ι c)
  rw [h0, map_zero] at hd
  exact (smul_eq_zero.mp hd.symm).resolve_left (hsep.aeval_derivative_ne_zero h0)

theorem w896369 {K L σ : Type} [CommRing K] [Field L] [CharZero L] [Fintype σ] [DecidableEq σ]
    (D : Derivation ℚ L L) (ι : K →+* L) (hι : ∀ c, D (ι c) = 0) (z : σ → L) (p : MvPolynomial σ K) :
    D (eval₂ ι z p) = ∑ l, eval₂ ι z (pderiv l p) * D (z l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hι]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, add_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
    rw [add_comm]
    congr 1
    simp [apply_ite (eval₂ ι z)]

theorem w250757 {K L σ : Type} [CommRing K] [CommRing L] [Fintype σ]
    {p : MvPolynomial σ K} {d : ℕ} (hp : p.IsHomogeneous d) (ι : K →+* L) (c : L) (w : σ → L) :
    eval₂ ι (fun l => c * w l) p = c ^ d * eval₂ ι w p := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : ∑ i, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs']
  ring

theorem w081164 {R : Type} [CommRing R] {n : ℕ} (k : Fin (n + 1)) (c : R)
    (w581994 : Fin n → Fin (n + 1) → R) :
    (Matrix.of (Fin.cons (Pi.single k c) w581994 : Fin (n + 1) → Fin (n + 1) → R)).det =
      (-1) ^ (k : ℕ) * c * (Matrix.of fun r l => w581994 r (k.succAbove l)).det := by
  rw [Matrix.det_succ_row _ 0, Finset.sum_eq_single k]
  · simp [Matrix.submatrix]
  · intro l _ hl
    simp [Pi.single_apply, hl]
  · simp

theorem w561031 {R : Type} [CommRing R] {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) (h0 : M 0 i = 1) (hs : ∀ a : Fin n, M a.succ i = 0) :
    M.det = (-1) ^ (i : ℕ) * (M.submatrix Fin.succ i.succAbove).det := by
  rw [Matrix.det_succ_column _ i, Fin.sum_univ_succ]
  simp [h0, hs]

theorem w851352 {R : Type} [CommRing R] {n : ℕ} (w581994 : Fin n → Fin (n + 1) → R)
    (v : Fin (n + 1) → R) (w573381 : ∀ r, ∑ l, w581994 r l * v l = 0) (k k' : Fin (n + 1)) :
    (Matrix.of (Fin.cons (Pi.single k' 1) w581994 : Fin (n + 1) → Fin (n + 1) → R)).det * v k =
      (Matrix.of (Fin.cons (Pi.single k 1) w581994 : Fin (n + 1) → Fin (n + 1) → R)).det * v k' := by
  set A := Matrix.of (Fin.cons (Pi.single k' 1) w581994 : Fin (n + 1) → Fin (n + 1) → R) with hA
  have hAv : A.mulVec v = Pi.single 0 (v k') := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · simp [hA, Matrix.mulVec, dotProduct, Pi.single_apply]
    · simp [hA, Matrix.mulVec, dotProduct, w573381 r, Pi.single_apply, Fin.succ_ne_zero]
  have h := congrArg (fun u => (A.adjugate.mulVec u) k) hAv
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  have w500772 : A.updateRow 0 (Pi.single k 1) =
      Matrix.of (Fin.cons (Pi.single k 1) w581994 : Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun r => ?_) r
    · simp
    · simp [hA, Matrix.updateRow_ne (Fin.succ_ne_zero r)]
  rw [← w500772, ← Matrix.adjugate_apply]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm] using h

theorem w243417 {R : Type} [CommRing R] {n : ℕ} (z : Fin (n + 2) → R)
    (w094225 : Fin n → Fin (n + 2) → R) (h0 : z 0 = 1) (hD0 : ∀ a, w094225 a 0 = 0)
    (hD : ∀ a c : Fin n, w094225 a c.succ.castSucc = if c = a then 1 else 0) :
    (Matrix.of (Fin.cons (Pi.single (Fin.last _) 1) (Fin.cons z w094225) : Fin (n + 2) → Fin (n + 2) → R)).det =
      (-1) ^ (n + 1) := by
  rw [w081164, w561031 _ 0]
  · have h1 : ((Matrix.of fun r l => (Fin.cons z w094225 : Fin (n + 1) → Fin (n + 2) → R) r
        ((Fin.last _).succAbove l)).submatrix Fin.succ (0 : Fin (n + 1)).succAbove) = 1 := by
      ext a c
      simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ, Fin.succAbove_last, Fin.succAbove_zero,
        hD, Matrix.one_apply]
      by_cases h : a = c
      · simp [h]
      · simp [h, Ne.symm h]
    rw [h1]
    simp
  · simp [h0]
  · intro a
    simp [hD0]

theorem w777301 {R : Type} [CommRing R] {n : ℕ} (y z w : Fin (n + 2) → R) (w094225 w601201 : Fin n → Fin (n + 2) → R)
    (c : R) (d : Fin n → R) (hz : ∀ l, z l = c * w l) (hD : ∀ a l, w094225 a l = d a * w l + c * w601201 a l) :
    (Matrix.of (Fin.cons y (Fin.cons z w094225) : Fin (n + 2) → Fin (n + 2) → R)) =
      Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
        fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R) *
      Matrix.of (Fin.cons y (Fin.cons w w601201) : Fin (n + 2) → Fin (n + 2) → R) := by
  ext r l
  rw [Matrix.mul_apply]
  refine Fin.cases ?_ (fun r => ?_) r
  · simp [Pi.single_apply]
  · refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, hz]
    · simp [Pi.single_apply, add_mul, Finset.sum_add_distrib, hD]

theorem w665242 {R : Type} [CommRing R] {n : ℕ} (c : R) (d : Fin n → R) :
    (Matrix.of (Fin.cons (Pi.single 0 1) (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1) : Fin (n + 2) → Fin (n + 2) → R)).det =
      c ^ (n + 1) := by
  have w313712 : ∀ l : Fin (n + 1), Fin.succ l = 1 ↔ l = 0 := fun l => by
    rw [← Fin.succ_zero_eq_one, Fin.succ_inj]
  have e1 : (Matrix.of fun r l => (Fin.cons (c • Pi.single 1 1)
      fun a => d a • Pi.single 1 1 + c • Pi.single a.succ.succ 1 : Fin (n + 1) → Fin (n + 2) → R) r
        ((0 : Fin (n + 2)).succAbove l)) =
      Matrix.of (Fin.cons (Pi.single 0 c) (fun a => d a • Pi.single 0 1 + c • Pi.single a.succ 1) :
        Fin (n + 1) → Fin (n + 1) → R) := by
    ext r l
    refine Fin.cases ?_ (fun a => ?_) r
    · simp [Pi.single_apply, w313712]
    · simp [Pi.single_apply, w313712, Fin.succ_inj]
  have e2 : (Matrix.of fun (a : Fin n) (l : Fin n) =>
      (d a • Pi.single 0 1 + c • Pi.single a.succ 1 : Fin (n + 1) → R) ((0 : Fin (n + 1)).succAbove l)) =
      c • (1 : Matrix (Fin n) (Fin n) R) := by
    ext a l
    simp [Pi.single_apply, Matrix.one_apply, Fin.succ_ne_zero, eq_comm]
  rw [w081164, e1, w081164, e2, Matrix.det_smul, Matrix.det_one]
  simp only [Fin.val_zero, pow_zero, one_mul, Fintype.card_fin, mul_one]
  ring

theorem w022079 {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℚ R]
    [Algebra.FiniteType ℚ R] (ιR : K →+* R) (p : Ideal R) [hp : p.IsPrime] :
    ∃ ψ : R →+* AlgebraicClosure K, ψ.comp ιR = algebraMap K (AlgebraicClosure K) ∧ ∀ r ∈ p, ψ r = 0 := by
  obtain ⟨m, hm, w527694⟩ := Ideal.exists_le_maximal p hp.ne_top
  letI : Field (R ⧸ m) := Ideal.Quotient.field m
  haveI : Algebra.FiniteType ℚ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ m) (Ideal.Quotient.mkₐ_surjective ℚ m)
  haveI : Module.Finite ℚ (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  letI : Algebra K (R ⧸ m) := ((Ideal.Quotient.mk m).comp ιR).toAlgebra
  haveI : IsScalarTower ℚ K (R ⧸ m) := IsScalarTower.of_algebraMap_eq fun x =>
    RingHom.congr_fun (RingHom.ext_rat _ ((algebraMap K (R ⧸ m)).comp (algebraMap ℚ K))) x
  haveI : Algebra.IsAlgebraic K (R ⧸ m) := Algebra.IsAlgebraic.tower_top (K := ℚ) K
  let φ : (R ⧸ m) →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  refine ⟨φ.toRingHom.comp (Ideal.Quotient.mk m), ?_, fun r hr => ?_⟩
  · ext c
    exact φ.commutes c
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr (w527694 hr)]

theorem w447368 : w230243 := by
  intro K _ _ P N F X hN hF hsmooth i b q
  classical
  obtain ⟨k, rfl⟩ : ∃ k, N = P.n + 3 + k := ⟨N - (P.n + 3), by omega⟩
  have w227498 : ∀ l, X.z l ≠ 0 := by
    intro l
    obtain ⟨c, hc⟩ := X.w069986 l
    have h := P.x_ne c
    rw [X.w734224, hc] at h
    exact right_ne_zero_of_mul h
  have hγ_ne : ∀ c, X.ι (X.γ c) ≠ 0 := fun c => left_ne_zero_of_mul (X.w734224 c ▸ P.x_ne c)
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = X.z (X.e b) := ⟨_, rfl⟩
  have w777082 : c0 ≠ 0 := hc0 ▸ w227498 _
  obtain ⟨w, hw⟩ : ∃ w : Fin (P.n + 2) → P.K, ∀ l, w l = X.z l / c0 := ⟨_, fun _ => rfl⟩
  have hzw : ∀ l, X.z l = c0 * w l := fun l => by rw [hw]; field_simp
  have w492527 : X.z = fun l => c0 * w l := funext hzw
  have w447208 : w (X.e b) = 1 := by rw [hw, ← hc0]; exact div_self w777082
  have hw0 : w 0 = c0⁻¹ := by rw [hw, X.z_zero, one_div]
  have w822741 : ∀ l, w l ∈ P.w667821 b := by
    intro l
    obtain ⟨c, hc⟩ := X.w069986 l
    have h1 : P.x c / P.x b ∈ P.w667821 b := Algebra.subset_adjoin ⟨c, rfl⟩
    have h2 : X.ι (X.γ b / X.γ c) ∈ P.w667821 b := X.w509576 b _
    have : w l = P.x c / P.x b * X.ι (X.γ b / X.γ c) := by
      rw [hw, X.w734224, X.w734224, hc, map_div₀, hc0]
      field_simp [hγ_ne b, hγ_ne c, w227498 l, w227498 (X.e b)]
    rw [this]
    exact Subalgebra.mul_mem _ h1 h2
  haveI : Algebra.FiniteType ℚ (P.w667821 b) :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨Finset.univ.image (fun i => P.x i / P.x b), by simp [Pair.w667821]⟩
  let ιR : K →+* P.w667821 b := X.ι.codRestrict (P.w667821 b) (X.w509576 b)
  let w963894 : Fin (P.n + 2) → P.w667821 b := fun l => ⟨w l, w822741 l⟩
  have w107972 : ∀ p : MvPolynomial (Fin (P.n + 2)) K, ((eval₂ ιR w963894 p : P.w667821 b) : P.K) = eval₂ X.ι w p := by
    intro p
    have h1 : ((P.w667821 b).val.toRingHom).comp ιR = X.ι := RingHom.ext fun _ => rfl
    have h2 : (P.w667821 b).val.toRingHom ∘ w963894 = w := rfl
    have := MvPolynomial.eval₂_comp_left ((P.w667821 b).val.toRingHom) ιR w963894 p
    rw [h1, h2] at this
    exact this
  have w447218 : w963894 (X.e b) = 1 := Subtype.ext (by simp [w963894, w447208])
  have w164261 : eval₂ X.ι X.z F = 0 := (X.w630204 _ F hF).mpr dvd_rfl
  have w168374 : eval₂ X.ι w F = 0 := by
    have h := w250757 hF X.ι c0 w
    rw [← w492527, w164261] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ w777082)
  have w927667 : ∑ l, w963894 l * eval₂ ιR w963894 (pderiv l F) = 0 := by
    have h := congrArg (eval₂Hom ιR w963894) hF.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
    refine h.trans ?_
    have : eval₂ ιR w963894 F = 0 := Subtype.ext (by rw [w107972]; exact w168374)
    rw [this, smul_zero]
  obtain ⟨j, hj, w602861⟩ : ∃ j, j ≠ X.e b ∧ eval₂ ιR w963894 (pderiv j F) ∉ q.asIdeal := by
    by_contra hcon
    push_neg at hcon
    have w264725 : ∀ l, eval₂ ιR w963894 (pderiv l F) ∈ q.asIdeal := by
      intro l
      rcases eq_or_ne l (X.e b) with rfl | hl
      · have hsum := w927667
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (X.e b)), w447218, one_mul] at hsum
        rw [eq_neg_of_add_eq_zero_left hsum]
        exact q.asIdeal.neg_mem_iff.mpr (q.asIdeal.sum_mem fun l' hl' =>
          q.asIdeal.mul_mem_left _ (hcon l' (Finset.ne_of_mem_erase hl')))
      · exact hcon l hl
    obtain ⟨ψ, w776005, w216979⟩ := w022079 ιR q.asIdeal
    have w167635 := hsmooth (fun l => ψ (w963894 l)) (fun l => by
      rw [aeval_def, ← w776005]
      exact (MvPolynomial.eval₂_comp_left ψ ιR w963894 (pderiv l F)).symm.trans (w216979 _ (w264725 l)))
    have := congrFun w167635 (X.e b)
    simp only [w447218, map_one, Pi.zero_apply] at this
    exact one_ne_zero this
  obtain ⟨w695374, w069362⟩ := Fin.exists_succAbove_eq hj.symm
  have w608207 : eval₂ X.ι w (pderiv j F) ≠ 0 := by
    intro h0
    apply w602861
    have : eval₂ ιR w963894 (pderiv j F) = 0 := Subtype.ext (by rw [w107972]; exact h0)
    rw [this]
    exact q.asIdeal.zero_mem
  have w094685 : (1 : P.w667821 b) ∉ q.asIdeal := (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top
  let σ : Fin P.n → Fin (P.n + 2) := fun c => j.succAbove (w695374.succAbove c)
  let w938794 : Fin P.n → P.w667821 b := fun c => if w963894 (σ c) ∈ q.asIdeal then w963894 (σ c) + 1 else w963894 (σ c)
  have w417225 : ∀ c, w938794 c ∉ q.asIdeal := by
    intro c
    by_cases h : w963894 (σ c) ∈ q.asIdeal
    · simp only [w938794, if_pos h]
      intro h'
      exact w094685 (by simpa using q.asIdeal.sub_mem h' h)
    · simpa [w938794, if_neg h] using h
  let U : Fin P.n → P.K := fun c => (w938794 c : P.K)
  have w591960 : ∀ c, U c ≠ 0 := fun c h => w417225 c (by
    have : w938794 c = 0 := Subtype.ext h
    rw [this]
    exact q.asIdeal.zero_mem)
  have w641463 : ∀ a c, P.w107538 a (U c) = P.w107538 a (w (σ c)) := by
    intro a c
    by_cases h : w963894 (σ c) ∈ q.asIdeal <;> simp [U, w938794, h, w963894, Derivation.map_one_eq_zero]
  have w886568 : ∀ a c, P.w107538 a (X.ι c) = 0 := fun a c => w858131 _ _ _
  have w013873 : ∀ r, ∑ l, (Fin.cons X.z (fun a l => P.w107538 a (X.z l)) : Fin (P.n + 1) → Fin (P.n + 2) → P.K) r l *
      eval₂ X.ι X.z (pderiv l F) = 0 := by
    intro r
    refine Fin.cases ?_ (fun a => ?_) r
    · have h := congrArg (eval₂Hom X.ι X.z) hF.sum_X_mul_pderiv
      simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X] at h
      simpa [w164261] using h
    · have h := w896369 (P.w107538 a) X.ι (w886568 a) X.z F
      rw [w164261, map_zero] at h
      simpa [mul_comm] using h.symm
  have hadj := w851352 (Fin.cons X.z (fun a l => P.w107538 a (X.z l)))
    (fun l => eval₂ X.ι X.z (pderiv l F)) w013873 j (Fin.last _)
  have w874786 := w243417 X.z (fun a l => P.w107538 a (X.z l)) X.z_zero
    (fun a => by rw [X.z_zero]; exact Derivation.map_one_eq_zero _) (fun a c => X.dual c a)
  have w169742 := w777301 (Pi.single j 1) X.z w (fun a l => P.w107538 a (X.z l)) (fun a l => P.w107538 a (w l)) c0
    (fun a => P.w107538 a c0) hzw (fun a l => by rw [hzw l, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring)
  have w454687 := w665242 c0 (fun a => P.w107538 a c0)
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (Matrix.of fun a c => P.w107538 a (w (σ c))).det := ⟨_, rfl⟩
  have w952942 : (Matrix.of (Fin.cons (Pi.single j 1) (Fin.cons w fun a l => P.w107538 a (w l)) :
      Fin (P.n + 2) → Fin (P.n + 2) → P.K)).det = (-1) ^ (j : ℕ) * ((-1) ^ (w695374 : ℕ) * Δ) := by
    rw [w081164, w561031 _ w695374, hΔ, mul_one]
    · congr 3
    · simp [w069362, w447208]
    · intro a
      simp [w069362, w447208, Derivation.map_one_eq_zero]
  have w065034 : P.w965591 U = (∏ c, U c)⁻¹ * Δ := by
    rw [hΔ, ← Matrix.det_transpose, ← Finset.prod_inv_distrib, ← Matrix.det_mul_column]
    unfold Pair.w965591
    congr 1
    ext c a
    simp [w641463, div_eq_inv_mul]
  have w361038 : eval₂ X.ι X.z (pderiv j F) = c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) := by
    have h := w250757 (hF.pderiv (i := j)) X.ι c0 w
    rw [← w492527, show P.n + 3 + k - 1 = P.n + 2 + k by omega] at h
    exact h
  have w036682 : (-1 : P.K) ^ (P.n + 1) * eval₂ X.ι X.z (pderiv j F) =
      c0 ^ (P.n + 1) * ((-1) ^ (j : ℕ) * ((-1) ^ (w695374 : ℕ) * Δ)) * eval₂ X.ι X.z (pderiv (Fin.last _) F) := by
    have h := hadj
    rw [w874786, w169742, Matrix.det_mul, w454687, w952942] at h
    linear_combination h
  have w013595 : eval₂ X.ι X.z (pderiv (Fin.last _) F) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, w361038] at w036682
    have : c0 ^ (P.n + 2 + k) * eval₂ X.ι w (pderiv j F) = 0 := by simpa using w036682
    exact mul_ne_zero (pow_ne_zero _ w777082) w608207 this
  have hsq : ∀ m : ℕ, ((-1 : P.K) ^ m) * (-1) ^ m = 1 := fun m => by rw [← mul_pow]; norm_num
  obtain ⟨ε, hε⟩ : ∃ ε : P.K, ε = (-1) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (w695374 : ℕ) := ⟨_, rfl⟩
  have w243958 : ε * ε = 1 := by
    rw [hε]
    linear_combination ((-1 : P.K) ^ (j : ℕ) * (-1) ^ (j : ℕ) * (-1) ^ (w695374 : ℕ) * (-1) ^ (w695374 : ℕ)) * hsq (P.n + 1) +
      ((-1 : P.K) ^ (w695374 : ℕ) * (-1) ^ (w695374 : ℕ)) * hsq j + hsq w695374
  have hε_ne : ε ≠ 0 := fun h => by simp [h] at w243958
  have w328843 : Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) = ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F) := by
    apply mul_left_cancel₀ (pow_ne_zero (P.n + 1) w777082)
    rw [hε]
    linear_combination (-((-1 : P.K) ^ (j : ℕ) * (-1) ^ (w695374 : ℕ))) * w036682 +
      ((-1 : P.K) ^ (P.n + 1) * (-1) ^ (j : ℕ) * (-1) ^ (w695374 : ℕ)) * w361038 -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F)) * hsq j -
      (c0 ^ (P.n + 1) * Δ * eval₂ X.ι X.z (pderiv (Fin.last _) F) * ((-1 : P.K) ^ (j : ℕ)) ^ 2) * hsq w695374
  have hneg : ∀ m : ℕ, ((-1 : P.K) ^ m) ∈ P.w667821 b := fun m =>
    Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) m
  have w492985 : ∀ c, (w938794 c : P.K) * (U c)⁻¹ = 1 := fun c => mul_inv_cancel₀ (w591960 c)
  have hP : (∏ c, U c) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ => w591960 c
  refine ⟨1, fun _ => w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)), fun _ _ => U, ?_, ?_, ?_⟩
  · intro _
    unfold Pair.w317210
    refine ⟨eval₂ ιR w963894 (pderiv j F), w602861, ?_⟩
    rw [w107972]
    have : eval₂ X.ι w (pderiv j F) * (w i * w 0 ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F))) =
        w i * w 0 ^ k * (∏ c, U c) * ε := by
      rw [div_eq_mul_inv, mul_inv, inv_eq_of_mul_eq_one_right w243958]
      field_simp <;> ring
    rw [this]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (w822741 i)
      (Subalgebra.pow_mem _ (w822741 0) _)) (Subalgebra.prod_mem _ fun c _ => (w938794 c).2)) ?_
    rw [hε]
    exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (hneg _) (hneg _)) (hneg _)
  · intro _ _ c
    show P.w000290 b q (U c)
    unfold Pair.w000290 Pair.w317210
    refine ⟨w591960 c, fun j' => ⟨0, ⟨1, w094685, ?_⟩, ⟨w938794 c, w417225 c, ?_⟩⟩⟩
    · rw [pow_zero, one_mul]
      exact Subalgebra.mul_mem _ (1 : P.w667821 b).2 (w938794 c).2
    · simp only [pow_zero, one_mul, w492985]
      exact Subalgebra.one_mem _
  · simp only [pow_zero, div_one, Finset.univ_unique, Finset.sum_singleton, Finset.prod_singleton]
    rw [w065034, hzw i, hw0, div_eq_iff w013595]
    have e1 : c0⁻¹ ^ k * c0 ^ (k + 1) = c0 := by
      rw [inv_pow, pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ w777082), one_mul]
    have e2 : (∏ c, U c) * (∏ c, U c)⁻¹ = 1 := mul_inv_cancel₀ hP
    have w694113 : (ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero hε_ne w608207)
    calc c0 * w i = w i * (c0⁻¹ ^ k * c0 ^ (k + 1)) * ((∏ c, U c) * (∏ c, U c)⁻¹) *
          ((ε * eval₂ X.ι w (pderiv j F))⁻¹ * (ε * eval₂ X.ι w (pderiv j F))) := by
            rw [e1, e2, w694113]; ring
      _ = w i * c0⁻¹ ^ k * (∏ c, U c) / (ε * eval₂ X.ι w (pderiv j F)) * (∏ c, U c)⁻¹ *
          (ε * c0 ^ (k + 1) * eval₂ X.ι w (pderiv j F)) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [← w328843]; ring

end w439130.V.w874488
