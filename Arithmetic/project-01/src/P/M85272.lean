import P.M72279
import P.M60958
import P.M42234
set_option autoImplicit false

namespace w858682.G
open MvPolynomial w955610 E291425 w740347 w456828 w740347.v514832 Matrix
open w740347.v879065 (w075181 w896880 w592333)
attribute [local irreducible] w731930
variable {M κ δ k G : ℕ} {D : w886607 M κ δ}
def w816339 (x : w480226 M) : Prop := ∀ j, ∃ q : ℚ, x j = q

theorem v957874 (ok : D.v364617 k G) (w382937 : D.w892880) {a b : Fin (M + 1) → w387038 M w687479} (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (w085426 : ∀ j, bind₁ b (a j) = X j) (w925231 : ∀ j, bind₁ a (b j) = X j) (w425014 : ∀ x, w816339 x → w816339 (v644959 a x)) (w744003 : ∀ x, w816339 x → w816339 (v644959 b x)) :
    ∃ D' : w886607 M κ δ, D'.v364617 k G ∧ D'.w892880 ∧ ∀ y ∈ D'.P 1, v644959 a y ∈ D.P 1 := by
  obtain ⟨F, hF⟩ : ∃ F : Fin (M + 1) → w387038 M w687479, ∀ j, F j = bind₁ a (bind₁ D.F (b j)) := ⟨_, fun _ => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I, I = D.I.comap (bind₁ b) := ⟨_, rfl⟩
  have w552650 : ∀ P, P ∈ I ↔ bind₁ b P ∈ D.I := fun P => by rw [hI, Ideal.mem_comap]
  have w772004 : ∀ (L : Type) [Field L] [Algebra w687479 L] (y : Fin (M + 1) → L), v644959 a (v987712 F y) = v987712 D.F (v644959 a y) := fun L _ _ y => by
    rw [show v987712 F y = v644959 b (v987712 D.F (v644959 a y)) from funext fun j => by
      rw [v987712, hF, ← w914551, ← w914551]; rfl, w404763 w085426]
  have w951878 : ∀ y : w480226 M, I ≤ w001567 w687479 y ↔ D.I ≤ w001567 w687479 (v644959 a y) := fun y => ⟨fun h P p => (w914551 a y P).trans (h ((w552650 _).2 (by
    rwa [w800331 w085426]))), fun h P p => (congrArg (aeval · P) (w404763 w925231 y)).symm.trans ((w914551 b _ P).trans (h ((w552650 P).1 p)))⟩
  have e0 : ∀ y : w480226 M, v644959 a y = 0 → y = 0 := fun y h => by rw [← w404763 w925231 y, h, w846534 hb]
  have := D.prime
  let D' : w886607 M κ δ := ⟨D.two, D.pos, I, hI ▸ Ideal.IsPrime.comap _, fun P p m => by
      rw [w552650, ← w624867 hb]; exact D.hom _ ((w552650 P).1 p) m,
    ((Ideal.quotientEquivAlgOfEq w687479 (Ideal.ext fun P => (w552650 P).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := (Ideal.Quotient.mkₐ w687479 D.I).comp (bind₁ b))
        ((Ideal.Quotient.mkₐ_surjective w687479 D.I).comp fun P => ⟨_, w800331 w085426 P⟩))).trdeg_eq.trans D.dim,
    F, fun j => by
      have := (hb j).aeval D.F D.w169362
      rw [mul_one] at this
      rw [hF]
      exact w129489 ha this, fun P p => by
      rw [w552650, bind₁_bind₁, show (fun j => bind₁ b (F j)) = fun j => bind₁ D.F (b j) from funext fun j => by rw [hF, w800331 w085426],
        ← bind₁_bind₁]
      exact D.maps _ ((w552650 P).1 p),
    fun y h z => e0 y (D.nd _ ((w951878 y).1 h) (by rw [← w772004, z, w846534 ha]))⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ v : w480226 M, v818239 (v644959 a v) ≤ v818239 v + C := w974735 a ha
  obtain ⟨C', hC'⟩ : ∃ C : ℝ, ∀ v : w480226 M, v818239 (v644959 b v) ≤ v818239 v + C := w974735 b hb
  have w188036 : ∀ l y, y ∈ D'.P l ↔ v644959 a y ∈ D.P l := fun l y => ⟨fun h => ⟨mt (e0 y) h.1, (w951878 y).1 h.2.1, w425014 y h.2.2.1,
      h.2.2.2.map (Z := fun v w => v644959 a v = w) (C := C) (fun v w e => (w772004 _ v).trans (congrArg _ e)) (fun v w e => by rw [← e]; exact hC v) rfl⟩,
    fun h => ⟨fun z => h.1 (by rw [z, w846534 ha]), (w951878 y).2 h.2.1, (congrArg w816339 (w404763 w925231 y)).mp (w744003 _ h.2.2.1),
      h.2.2.2.map (Z := fun w v => v644959 a v = w) (C := C') (fun w v e => (w772004 _ v).trans (congrArg _ e))
        (fun w v e => by rw [← w404763 w925231 v, e]; exact hC' w) rfl⟩⟩
  refine ⟨D', ⟨ok.le, fun y h => (w951878 y).2 (ok.cut _ fun P p d => ?_), fun y h => (ok.w006465 _ ((w188036 _ y).1 h)).imp fun c u => (w188036 _ _).2 (by
      rwa [w084188 ha, pow_one, show D'.F = F from rfl, w772004]), fun H ⟨u, e, l, v⟩ => ?_⟩, ⟨fun P p l => ?_, fun L _ _ x φ V e t hφ v w => ?_⟩,
    fun y => (w188036 1 y).1⟩
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun m u => (w914551 a y _).trans (h _ ((w552650 _).2 (by rw [w800331 w085426]; exact D.hom P p m))
      ((w129489 ha (homogeneousComponent_isHomogeneous m P)).totalDegree_le.trans ((Finset.mem_range_succ_iff.1 u).trans d)))
  · obtain ⟨x, p, q⟩ := ok.dense (bind₁ b H) ⟨mt (w552650 H).2 u, e, l, w129489 hb v⟩
    exact ⟨v644959 b x, (w188036 _ _).2 (by rwa [w404763 w085426]), (w914551 b x H).trans_ne q⟩
  · rw [← w800331 w925231 P, w382937.1 _ ((w552650 P).1 p) (w129489 hb l), map_zero]
  have s : ∀ j, x j ∈ Submodule.span w687479 (Set.range (v644959 a x)) := fun j => congrFun (w404763 w925231 x) j ▸ w091946 (hb j) (v644959 a x)
  refine (w382937.2 L (v644959 a x) φ V (Ideal.ext fun P => (Eq.congr_left (w914551 a x P)).trans ((Ideal.ext_iff.1 e _).trans ((w552650 _).trans (by
      rw [w800331 w085426])))) (eq_top_iff.2 (t.ge.trans (IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun j =>
    (Submodule.span_le (p := Subalgebra.toSubmodule (IntermediateField.adjoin w687479 (Set.range (v644959 a x))).toSubalgebra)).2
      (IntermediateField.subset_adjoin _ _) (s j))))) ?_ (fun c u O o => (v c u O o).trans (Finset.sup_le fun j _ => w660917 o (s j))) w).trans
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => w091946 (ha j) x))
  rw [← w772004, ← show φ ∘ x = v987712 F x from hφ]
  exact funext fun j => by rw [Function.comp_apply, v644959, comp_aeval_apply]; rfl

theorem v343061 (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ) (x : w480226 M) (h : w816339 x) : w816339 (A.map (algebraMap ℚ w687479) *ᵥ x) := fun j => by
  choose q hq using h
  exact ⟨(A *ᵥ q) j, by rw [show x = algebraMap ℚ w687479 ∘ q from funext hq, ← RingHom.map_mulVec]; rfl⟩

theorem w683317 (det : w222084) : w492923 := fun M κ δ D k G ok g U w382937 w130028 w586492 w383021 low => by
  have := ok.le
  have := D.two
  have li : ∀ c : Fin (M + 1) → w687479, ∑ l, C (c l) * X l ∈ D.I → c = 0 := fun c h => funext fun i => by
    simpa [Pi.single_apply] using congrArg (eval (Pi.single i 1)) (w382937.1 _ h (.sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _))
  obtain ⟨y, w223984, y2⟩ := w139207.v761929 (isHomogeneous_X w687479) li ok.dense (g := 0) (H := 1) ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, le_rfl,
    isHomogeneous_one _ _⟩ (by omega)
  simp only [eval_X] at y2
  obtain ⟨B, hB⟩ : ∃ B, B = (of y)ᵀ.adjugate := ⟨_, rfl⟩
  have w858269 : B.det ≠ 0 := by rw [hB, det_adjugate, det_transpose]; exact pow_ne_zero _ y2
  obtain ⟨z, w617143, w020316⟩ := ok.dense _ (w139207.w123764 (w139207.w143375 (g := 1) (H := fun i => ∑ l, C (B i l) * X l) fun i =>
    ⟨fun q => w858269 (det_eq_zero_of_row_eq_zero i (congrFun (li _ q))), 1, le_rfl, .sum _ _ _ fun l _ => isHomogeneous_C_mul_X _ _⟩)
      (by rw [Fintype.card_fin]; omega))
  simp only [map_prod, map_sum, map_mul, eval_C, eval_X, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const] at w020316
  replace w020316 : ∀ i, (B *ᵥ z) i ≠ 0 := w020316
  obtain ⟨A, hA⟩ : ∃ A : Matrix _ _ ℚ, A.map (algebraMap ℚ w687479) = diagonal (fun i => ((B *ᵥ z) i)⁻¹) * B := by
    choose q hq using fun i => (w223984 i).1.2.2.1
    have e : B = (of q)ᵀ.adjugate.map (algebraMap ℚ w687479) := by
      rw [hB, show (of y)ᵀ = (algebraMap ℚ w687479).mapMatrix (of q)ᵀ from Matrix.ext fun i j => hq j i, ← RingHom.map_adjugate]; rfl
    choose r hr using v343061 (of q)ᵀ.adjugate z w617143.2.2.1
    exact ⟨of fun i j => (r i)⁻¹ * (of q)ᵀ.adjugate i j, Matrix.ext fun i j => by rw [diagonal_mul, e, hr]; simp⟩
  have w160042 : IsUnit A.det := Ne.isUnit ((map_ne_zero (algebraMap ℚ w687479)).1 (by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, det_mul, det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (w020316 i)) w858269))
  have ev : ∀ (N : Matrix (Fin (M + 1)) _ w687479) (x : w480226 M), v644959 (fun i => w075181 (N i) X) x = N *ᵥ x := fun N x => funext fun i => w592333 _ _
  have w136914 : ∀ N N' : Matrix (Fin (M + 1)) (Fin (M + 1)) ℚ, N * N' = 1 → ∀ j, bind₁ (fun i => w075181 (N'.map (algebraMap ℚ w687479) i) X)
      (w075181 (N.map (algebraMap ℚ w687479) j) X) = X j := fun N N' e j => MvPolynomial.funext fun x => by
    rw [v035323.w279976, w592333, eval_X, show v035323.v644959 (fun i => w075181 (N'.map (algebraMap ℚ w687479) i) X) x = N'.map (algebraMap ℚ w687479) *ᵥ x from
      funext fun i => w592333 _ _]
    exact (congrFun (mulVec_mulVec x _ _) j).trans (by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec])
  obtain ⟨D', o, m, p⟩ := v957874 ok w382937 (fun j => w896880 _ (isHomogeneous_X w687479)) (fun j => w896880 _ (isHomogeneous_X w687479))
    (w136914 _ _ (nonsing_inv_mul A w160042)) (w136914 _ _ (mul_nonsing_inv A w160042)) (fun x h => by rw [ev]; exact v343061 _ x h) fun x h => by rw [ev]; exact v343061 _ x h
  refine ⟨D', o, m, fun v h => ?_⟩
  obtain ⟨x, hx, e⟩ : ∃ x ∈ D.P 1, ∀ i, v i = ((B *ᵥ z) i)⁻¹ * (B *ᵥ x) i := ⟨_, p v h, fun i => by
    refine Eq.trans ?_ (mulVec_diagonal (fun i => ((B *ᵥ z) i)⁻¹) _ i)
    rw [mulVec_mulVec, ← hA, ev, mulVec_mulVec, ← Matrix.map_mul, mul_nonsing_inv A w160042,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]⟩
  obtain ⟨j, v0⟩ := Function.ne_iff.1 h.1
  replace v0 : v j ≠ 0 := v0
  have w647341 := zero_le_one.trans w383021
  have w269440 : ∀ w i, (of fun l => if l = i then w else y l).det = (B *ᵥ w) i := fun w i => by
    rw [hB, ← cramer_eq_adjugate_mulVec, cramer_transpose_apply]
    exact congrArg Matrix.det (Matrix.ext fun k l => by by_cases e : k = i <;> simp [updateRow_apply, e])
  have c : ((M + 1) * (2 * (M + 1) * (1 + (M + 1))) : ℕ) ≤ T 4 k := w560616 3 0 ((Le.v570375 (w718892 0)).mul
    ((Le.mul Le.v952775 (Le.v570375 (w718892 0))).mul (Le.v570375 (w718892 0))))
  rw [one_mulVec, ← w148100 v (inv_ne_zero v0)]
  refine ((w569644 (Fin.cons 1 ((v j)⁻¹ • v) : Fin (M + 2) → w687479) Fin.succ).trans ((w139207.w961853 _).trans (Finset.sum_le_card_nsmul _ _
    (2 * (M + 1 : ℕ) * (U + (1 : ℕ) * (M + 1 : ℕ))) fun i _ => ?_))).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by linarith)))
  swap
  · rw [Finset.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.2 w383021) (show (0 : ℝ) ≤ (M + 1) * (M + 1) * (M + 1) by positivity)]
  by_cases i0 : v i = 0
  · refine le_trans ?_ (show (0 : ℝ) ≤ _ by positivity)
    have := w956927 ![1, (0 : w687479)] 2
    rw [show (fun i => ![1, (0 : w687479)] i ^ 2) = ![1, 0] from funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩)] at this
    rw [Pi.smul_apply, i0, smul_zero]
    push_cast at this
    linarith
  have x0 : ∀ i, v i ≠ 0 → (B *ᵥ x) i ≠ 0 := fun i a => right_ne_zero_of_mul ((e i).symm.trans_ne a)
  let ν : Fin 2 × Fin (M + 1) → w480226 M := fun u => if u = (0, j) then x else if u = (1, i) then z else y u.2
  have n : ∀ k, ν (0, k) = (if k = j then x else y k) ∧ ν (1, k) = (if k = i then z else y k) ∧
      ν (Equiv.swap (0, j) (1, i) (0, k)) = (if k = j then z else y k) ∧ ν (Equiv.swap (0, j) (1, i) (1, k)) = if k = i then x else y k :=
    fun k => ⟨by simp [ν], by simp [ν], by by_cases u : k = j <;> simp [ν, Equiv.swap_apply_def, u],
      by by_cases u : k = i <;> simp [ν, Equiv.swap_apply_def, u]⟩
  have t := det _ 1 (g.submatrix (Equiv.funUnique _ _) (Equiv.funUnique _ _)) (fun _ => ν) (fun _ => Equiv.swap (0, j) (1, i)) U
    (by rwa [det_submatrix_equiv_self]) (fun l => by
      simp only [Fin.forall_fin_two, n, w269440]
      exact ⟨⟨x0 j v0, w020316 j⟩, w020316 i, x0 i i0⟩) (by linarith) fun u => by
      rw [submatrix_mulVec_equiv]
      refine (w569644 _ _).trans (le_trans (le_of_eq ?_) (low (ν (u 0)) ?_))
      · exact congrArg (fun w => v818239 (g *ᵥ w)) (funext fun l => Fin.prod_univ_one _)
      · simp only [ν]
        split_ifs
        exacts [hx, D.v034485 (by omega) w617143, D.v034485 (by omega) (w223984 _).1]
  simp only [Fin.prod_univ_two, n, w269440, Fin.sum_univ_one] at t
  refine le_trans (le_of_eq ?_) t
  rw [← w148100 _ (mul_ne_zero (x0 j v0) (w020316 i))]
  refine congrArg v818239 (funext (Fin.forall_fin_two.2 ⟨mul_one _, ?_⟩))
  show (B *ᵥ x) j * (B *ᵥ z) i * ((v j)⁻¹ * v i) = (B *ᵥ z) j * (B *ᵥ x) i
  rw [e i, e j, mul_inv, inv_inv, mul_mul_mul_comm, mul_left_comm ((B *ᵥ x) j), mul_inv_cancel₀ (x0 j v0), mul_one,
    mul_inv_cancel_left₀ (w020316 i)]

end w858682.G
