import P.M90018

set_option autoImplicit false
noncomputable section
namespace w872523.P.v930162
open Matrix Module Polynomial
open Fintype (card)
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w648953 {x : Matrix ι ι ℤ} {K : ℕ} (h : ∀ i j, |x i j| ≤ K) {μ : ℂ} (r : (v930430 ℂ x).charpoly.IsRoot μ) : ‖μ‖ ≤ card ι * K := by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ μ).symm.trans r)
  rw [sub_mulVec, sub_eq_zero] at e
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 v0)
  rw [← norm_smul, show μ • v = v930430 ℂ x *ᵥ v from e ▸ _root_.funext fun i => by simp [mulVec_diagonal]]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * ‖v‖) fun j _ => ?_).trans (by simp [mul_assoc]))
  rw [norm_mul]
  exact mul_le_mul (by simpa using (Int.cast_le (R := ℝ)).2 (h i j)) (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
theorem v585129 {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) {a b : Matrix ι ι ℤ} {m : ℕ} (m0 : 0 < m) (e : Q * v930430 ℝ b = m • ((v930430 ℝ a)ᵀ * Q)) :
    (∀ μ, (v930430 ℂ (b * a)).charpoly.IsRoot μ → 0 ≤ μ) ∧ (IsNilpotent (b * a) → a = 0) := by
  obtain ⟨C, u, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hQ.isStrictlyPositive
  obtain ⟨D, h1⟩ := u.exists_left_inv
  have h2 : Dᴴ * Cᴴ = 1 := by rw [← conjTranspose_mul, mul_eq_one_comm.1 h1, conjTranspose_one]
  rw [star_eq_conjTranspose, ← conjTranspose_eq_transpose_of_trivial, ← Nat.cast_smul_eq_nsmul ℝ] at e
  have s : C * v930430 ℝ (b * a) * D = (m : ℝ) • ((C * v930430 ℝ a * D)ᴴ * (C * v930430 ℝ a * D)) :=
    calc _ = Dᴴ * (Cᴴ * C * v930430 ℝ b) * v930430 ℝ a * D := by simp only [w099627, ← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = _ := by simp only [e, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have w059609 := (posSemidef_conjTranspose_mul_self (C * v930430 ℝ a * D)).smul (Nat.cast_nonneg (α := ℝ) m)
  refine ⟨fun μ r => ?_, fun n => ?_⟩
  · rw [show v930430 ℂ (b * a) = (D * (C * v930430 ℝ (b * a))).map Complex.ofRealHom by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]; ext; simp, charpoly_map, charpoly_mul_comm, s,
      w059609.1.charpoly_eq, IsRoot, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at r
    obtain ⟨i, -, r⟩ := r
    rw [show μ = w059609.1.eigenvalues i by simpa [sub_eq_zero] using r]
    exact Complex.zero_le_real.2 (w059609.eigenvalues_nonneg i)
  · have t := congrArg trace s
    rw [trace_mul_cycle, h1, Matrix.one_mul, show trace (v930430 ℝ (b * a)) = 0 from (isNilpotent_trace_of_isNilpotent (n.map (Int.castRingHom ℝ).mapMatrix)).eq_zero,
      trace_smul, eq_comm, smul_eq_zero_iff_right (by exact_mod_cast m0.ne'), trace_conjTranspose_mul_self_eq_zero_iff] at t
    have := congrArg (D * · * C) t
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul] at this
    rw [Matrix.mul_assoc, h1, Matrix.mul_one] at this
    ext i j
    simpa using congrFun (congrFun this i) j
variable {A : Type} [Ring A] {r : ℕ} (b : Basis (Fin r) ℤ A) {s : A →+* Matrix ι ι ℤ} (inj : Function.Injective s)
def v675756 : A →+* Matrix (Fin r) (Fin r) ℂ := (Int.castRingHom ℂ).mapMatrix.comp (Algebra.leftMulMatrix b).toRingHom
variable (A) in
def w676138 : A →ₗ[ℤ] A →ₗ[ℤ] ℤ := (LinearMap.mul ℤ A).compr₂ (LinearMap.trace ℤ A ∘ₗ LinearMap.mul ℤ A)
theorem w620657 (x y : A) : w676138 A x y = LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) :=
  congrArg (LinearMap.trace ℤ A) (LinearMap.ext fun _ => rfl : LinearMap.mul ℤ A (x * y) = LinearMap.mulLeft ℤ (x * y))
theorem w167655 : w739387 b = (of fun i j => w676138 A (b i) (b j)).det := by simp only [w620657, w739387]
theorem w487661 (x y : A) : (w676138 A x y : ℂ) = (v675756 b (x * y)).charpoly.roots.sum := by
  rw [← trace_eq_sum_roots_charpoly, w620657, LinearMap.trace_eq_matrix_trace ℤ b, Algebra.toMatrix_lmul_eq]
  exact AddMonoidHom.map_trace (Int.castRingHom ℂ) _
include inj
theorem v485831 (x : A) {μ : ℂ} (h : μ ∈ (v675756 b x).charpoly.roots) : (v930430 ℂ (s x)).charpoly.IsRoot μ := by
  have z : (s x).charpoly.eval₂ (Int.castRingHom A) x = 0 := inj ((hom_eval₂ _ _ s x).trans
    ((congrArg ((s x).charpoly.eval₂ · (s x)) (RingHom.ext_int _ _)).trans ((s x).aeval_self_charpoly.trans s.map_zero.symm)))
  have e : aeval (v675756 b x) (v930430 ℂ (s x)).charpoly = 0 := by
    rw [show v930430 ℂ (s x) = (s x).map (Int.castRingHom ℂ) from rfl, charpoly_map, aeval_def, eval₂_map, RingHom.ext_int (RingHom.comp _ _) ((v675756 b).comp (Int.castRingHom A)),
      ← hom_eval₂, z, map_zero]
  have := spectrum.subset_polynomial_aeval (v675756 b x) (v930430 ℂ (s x)).charpoly ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots h), rfl⟩
  exact by_contra fun n => spectrum.mem_iff.1 this (by rw [e, sub_zero]; exact (Ne.isUnit n).map _)
theorem v164908 {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (ad : ∀ a, ∃ (m : ℕ) (c : A), 0 < m ∧ Q * v930430 ℝ (s c) = m • ((v930430 ℝ (s a))ᵀ * Q)) : w739387 b ≠ 0 := fun z => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 ((w167655 b).symm.trans z)
  obtain ⟨a, rfl⟩ := b.equivFun.surjective v
  have f : (w676138 A).flip a = 0 := b.ext fun i => by
    rw [← b.sum_equivFun a, LinearMap.flip_apply, map_sum]
    exact (Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (mul_comm _ _)).trans (congrFun e i)
  obtain ⟨m, c, m0, h⟩ := ad a
  obtain ⟨p1, p2⟩ := v585129 hQ m0 h
  rw [← map_mul] at p1 p2
  have z := Multiset.all_zero_of_le_zero_le_of_sum_eq_zero (fun μ h => p1 μ (v485831 b inj (c * a) h))
    ((w487661 b _ _).symm.trans (Int.cast_eq_zero.2 (LinearMap.congr_fun f c)))
  have n := (v675756 b (c * a)).aeval_self_charpoly
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _), Multiset.map_congr rfl fun μ h => (by rw [z μ h, map_zero, sub_zero] : X - C μ = X),
    Multiset.map_const', Multiset.prod_replicate, map_pow, aeval_X, ← map_pow, ← map_zero (v675756 b)] at n
  have := p2 (IsNilpotent.map ⟨_, Algebra.leftMulMatrix_injective b (Matrix.map_injective (Int.cast_injective (α := ℂ)) n)⟩ s)
  exact v0 (by rw [inj (this.trans s.map_zero.symm), map_zero])
theorem le {X : ℕ} (sp : Submodule.span ℤ (Set.range (Subtype.val : {a : A // ∀ i j, |s a i j| ≤ X} → A)) = ⊤) :
    |w739387 b| ≤ (r.factorial * (r * (card ι * (card ι * (X * X)))) ^ r : ℕ) := by
  obtain ⟨v, w573381⟩ := not_forall.1 fun h => one_ne_zero (b.det_self.symm.trans (DFunLike.congr_fun
    (MultilinearMap.ext_of_span_eq_top (g := fun _ => Subtype.val) (fun _ => sp) (φ := b.det.toMultilinearMap) (φ' := 0) h) ⇑b))
  have g : (of fun i j => w676138 A (v i) (v j)) = (b.toMatrix fun i => v i)ᵀ * (of fun i j => w676138 A (b i) (b j)) * b.toMatrix fun i => v i := by
    ext i j
    rw [of_apply, ← b.sum_repr (v i), ← b.sum_repr (v j)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_apply, transpose_apply, of_apply, Finset.sum_mul, Finset.mul_sum,
      Basis.toMatrix_apply]
    first
    | exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    | exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  replace w573381 : (b.toMatrix fun i => (v i : A)).det ≠ 0 := w573381
  have d : |(of fun i j => w676138 A (v i) (v j)).det| ≤ (card (Fin r)).factorial • ((r * (card ι * (card ι * (X * X))) : ℕ) : ℤ) ^ card (Fin r) :=
      det_le (abv := AbsoluteValue.abs) fun i j => by
    show |w676138 A (v i) (v j)| ≤ _
    have := (norm_multiset_sum_le (v675756 b (v i * v j)).charpoly.roots).trans (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun μ h => w648953 (K := card ι * (X * X)) (fun k l => by
      rw [map_mul, mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * X : ℤ) fun t _ => (abs_mul _ _).trans_le
        (mul_le_mul ((v i).2 k t) ((v j).2 t l) (abs_nonneg _) (by positivity))).trans (by simp))) (v485831 b inj (v i * v j) h)))
    rw [← w487661, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    exact_mod_cast this
  rw [g, det_mul, det_mul, det_transpose, Fintype.card_fin, nsmul_eq_mul, mul_right_comm, abs_mul, ← w167655] at d
  exact (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs (mul_ne_zero w573381 w573381))).trans (d.trans_eq (by push_cast; rfl))
omit inj
theorem v814383 {O : Subring (Matrix ι ι ℤ)} {X : ℕ} (w942729 : v721114 X (O : Set (Matrix ι ι ℤ))) :
    Submodule.span ℤ (Set.range (Subtype.val : {a : O // ∀ i j, |O.subtype a i j| ≤ X} → O)) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨y, m, e⟩ := (AddSubgroup.closure_le ((Submodule.span ℤ (Set.range (Subtype.val : {a : O // ∀ i j, |O.subtype a i j| ≤ X} → O))).toAddSubgroup.map
    O.subtype.toAddMonoidHom)).2 (fun a h => ⟨⟨a, h.1⟩, Submodule.subset_span ⟨⟨_, h.2⟩, rfl⟩, rfl⟩) (w942729 x.2)
  exact (Subtype.ext e : y = x) ▸ m
theorem v952775 {R X n r : ℕ} (w641148 : w299695.w524132 R) (w229224 : n ≤ R) (rk : r ≤ R * R) : X ≤ w857491 2 R X ∧ r.factorial * (r * (n * (n * (X * X)))) ^ r ≤ w857491 2 R X := by
  have w588463 : 1 ≤ R := le_trans (by norm_num) w641148
  have a : ∀ j, w299695.Le j R R := fun _ => .v570375 le_rfl
  have w038366 : R * 8 * (R * R) ≤ w299695.E 2 R := w299695.up (w299695.w938564 w641148 ((((a 0).mul .v952775).mul ((a 0).mul (a 0))).mono))
  have up : ∀ n ≤ R * 8 * (R * R), (X + 2) ^ n ≤ w857491 2 R X := fun n h => Nat.pow_le_pow_right (by omega) (h.trans w038366)
  have w295574 : X ≤ (X + 2) ^ R := (Nat.le_add_right X 2).trans (Nat.le_self_pow (by omega) _)
  have w162929 : R ≤ (X + 2) ^ R := (Nat.lt_pow_self (by omega)).le
  refine ⟨w295574.trans (up R (by nlinarith [Nat.mul_le_mul w588463 w588463])), le_trans ?_ (up _ le_rfl)⟩
  rw [pow_mul (X + 2) (R * 8), pow_mul (X + 2) R]
  generalize (X + 2) ^ R = Y at w295574 w162929
  have r2 := rk.trans (Nat.mul_le_mul w162929 w162929)
  have c1 := w229224.trans w162929
  have : r * (r * (n * (n * (X * X)))) ≤ Y * Y * (Y * Y * (Y * (Y * (Y * Y)))) := by gcongr
  refine (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)).trans ?_
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left (this.trans_eq (by ring : _ = Y ^ 8)) _).trans (Nat.pow_le_pow_right (pow_pos (w588463.trans w162929) _) rk)
theorem v301926 {A : Type} [Ring A] {s : A →+* Matrix ι ι ℤ} (inj : Function.Injective s) : ∃ r ≤ card ι * card ι, Nonempty (Basis (Fin r) ℤ A) := by
  replace inj : Function.Injective s.toAddMonoidHom.toIntLinearMap := inj
  have := Module.Finite.of_injective _ inj
  have : Module.IsTorsionFree ℤ A := inj.moduleIsTorsionFree _ (map_smul _)
  have : Module.Free ℤ A := Module.free_of_finite_type_torsion_free'
  exact ⟨_, (LinearMap.finrank_le_finrank_of_injective inj).trans (by simp [finrank_matrix]), ⟨finBasis ℤ A⟩⟩
end w872523.P.v930162
theorem w872523.P.w739387 : w872523.w771909 := by
  intro ι _ _ R X Q O w641148 w229224 hQ ad w942729
  obtain ⟨r, rk, ⟨b⟩⟩ := v930162.v301926 O.subtype_injective
  obtain ⟨n1, w570428⟩ := v930162.v952775 (X := X) w641148 w229224 (rk.trans (Nat.mul_le_mul w229224 w229224))
  exact ⟨w942729.trans (AddSubgroup.closure_mono fun a h => ⟨h.1, fun i j => (h.2 i j).trans (Nat.cast_le.2 n1)⟩), r, b,
    v930162.v164908 b O.subtype_injective hQ fun a => (ad a a.2).imp fun _ ⟨c, m0, w871141, e⟩ => ⟨⟨c, w871141⟩, m0, e⟩,
    (v930162.le b O.subtype_injective (v930162.v814383 w942729)).trans (Nat.cast_le.2 w570428)⟩
