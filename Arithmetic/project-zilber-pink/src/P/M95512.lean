import P.M57438
import P.M36673
import P.M68019

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w236753
open Matrix Complex w174642.B w581521.v568754 Filter Topology Metric
open w810138 (v460876 w300491 w613553 w467740 w238469 w499241 w040329 v886128 toR toC w073643 den w131941)
open w581521.w964983 (v930430)
variable {g : ℕ}

theorem w277898 {m q : ℕ} (f : w300491 (m + 1) →* ℂ) (h : ∀ c : ℂ, f (c • 1) = c ^ q) (a : w300491 (m + 1)) (d : a.det ≠ 0) :
    f a ^ (m + 1) = a.det ^ q := by
  have z : ∀ u : w300491 (m + 1), u.det ≠ 0 → f u ≠ 0 := fun u p => (((isUnit_iff_isUnit_det u).2 p.isUnit).map f).ne_zero
  have w391106 : ∀ u a a' : w300491 (m + 1), u.det ≠ 0 → u * a = a' * u → f a = f a' := fun u a a' p e =>
    mul_left_cancel₀ (z u p) (by rw [← map_mul, e, map_mul, mul_comm])
  refine diagonal_transvection_induction_of_det_ne_zero (fun a => f a ^ (m + 1) = a.det ^ q) a d (fun D _ => ?_)
    (fun ⟨i, j, w842588, c⟩ => ?_) fun A B _ _ p p' => by rw [map_mul, det_mul, mul_pow, mul_pow, p, p']
  · have k : ∀ c, f (diagonal D) = f (diagonal fun p => D (p + c)) := fun c =>
      w391106 ((1 : w300491 (m + 1)).submatrix (Equiv.addRight c) id) _ _ (by
        rw [det_permute, det_one, mul_one]; exact Int.cast_ne_zero.2 (Units.ne_zero _)) (Matrix.ext fun p r => by
          rw [mul_diagonal, diagonal_mul]
          by_cases e : p + c = r <;> simp [one_apply, e])
    have := map_prod (f.comp (diagonalRingHom (Fin (m + 1)) ℂ : (Fin (m + 1) → ℂ) →* _)) (fun c p => D (p + c)) Finset.univ
    rw [show (∏ c, fun p => D (p + c)) = fun _ => ∏ p, D p from funext fun p =>
      (Finset.prod_apply _ _ _).trans (Equiv.prod_comp (Equiv.addLeft p) D)] at this
    rw [det_diagonal, ← h, smul_one_eq_diagonal]
    refine Eq.trans ?_ this.symm
    rw [← Fin.prod_const]
    exact Finset.prod_congr rfl fun c _ => k c
  · change f (transvection i j c) ^ _ = (transvection i j c).det ^ q
    have d1 := det_transvection_of_ne i j w842588 c
    have := w391106 (diagonal fun p => if i = p then 2 else 1) (transvection i j c) (transvection i j (c + c)) (by
      rw [det_diagonal]; simp) (Matrix.ext fun p r => by
        rw [mul_diagonal, diagonal_mul]
        simp only [transvection, Matrix.add_apply, one_apply, single_apply]
        split_ifs <;> first | ring1 | (exfalso; grind))
    rw [← transvection_mul_transvection_same i j w842588, map_mul] at this
    rw [d1, one_pow, mul_left_cancel₀ (z _ (d1 ▸ one_ne_zero)) (this.symm.trans (mul_one _).symm), one_pow]

def w665339 (τ : w300491 g) : w300491 g →ₗ[ℂ] v460876 g ℂ := ⟨⟨fun s => w073643 τ * s * ((w073643 τ)ᵀ * J (Fin g) ℂ), fun _ _ => by
  rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => (congrArg (· * _) (Matrix.mul_smul _ _ _)).trans (Matrix.smul_mul _ _ _)⟩
theorem w822838 (τ s : w300491 g) : w665339 τ s = w073643 τ * s * ((w073643 τ)ᵀ * J (Fin g) ℂ) := rfl
theorem w783613 (τ : w300491 g) {s : w300491 g} (h : s.IsSymm) : w238469 (w665339 τ s) := by
  simp only [w238469, w822838, transpose_mul, transpose_transpose, J_transpose, h.eq, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
theorem w316243 (τ s : w300491 g) (h : w665339 τ s = 0) : s = 0 := by
  have e : fromCols (0 : w300491 g) (1 : w300491 g) * w073643 τ = 1 := by simp [w073643, fromCols_mul_fromRows]
  have := congrArg (fun M => fromCols (0 : w300491 g) (1 : w300491 g) * (M * J (Fin g) ℂ) * (fromCols (0 : w300491 g) (1 : w300491 g))ᵀ) h
  simp only [w822838, Matrix.mul_assoc _ _ (J (Fin g) ℂ), J_squared, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_eq_zero] at this
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← transpose_mul, e, transpose_one, one_mul, mul_one] at this
theorem w466870 {τ : w300491 g} (t : τ ∈ w499241 g) (s : w300491 g) : toC (w040329 τ) * w665339 τ s - w665339 τ s * toC (w040329 τ) = (2 : ℂ) • I • w665339 τ s := by
  obtain ⟨a, -, -, b⟩ := v805736.w418758.w046573 t
  rw [w822838, Matrix.mul_assoc _ _ (toC _), Matrix.mul_assoc _ _ (toC _), ← b, ← transpose_mul, Matrix.mul_assoc (J _ _), a,
    ← Matrix.mul_assoc (toC _), ← Matrix.mul_assoc (toC _), a, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_neg, smul_neg, sub_neg_eq_add, two_smul]
theorem w921866 (β : w467740 g) {τ : w300491 g} (t : τ ∈ w499241 g) (s : w300491 g) : β.1.map (Int.castRingHom ℂ) * w665339 τ s =
    w665339 (w810138.v089970 β.1 τ) (den β.1 τ * s * (den β.1 τ)ᵀ) * β.1.map (Int.castRingHom ℂ) := by
  have a : β.1.map (Int.castRingHom ℂ) * w073643 τ = w073643 (w810138.v089970 β.1 τ) * den β.1 τ := by
    rw [← fromBlocks_toBlocks (β.1.map _), w073643, w073643, fromBlocks_mul_fromRows, fromRows_mul, w810138.v089970,
      nonsing_inv_mul_cancel_right _ _ (((w810138.w465531 g).2.1 β).2 τ t).1.isUnit, mul_one, mul_one, one_mul]
    rfl
  have b := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 β.2)
  rw [map_mul, map_mul, show (Int.castRingHom ℂ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℂ by
    ext (i | i) (j | j) <;> simp [J, one_apply]] at b
  replace b : (β.1.map (Int.castRingHom ℂ))ᵀ * (J (Fin g) ℂ * β.1.map (Int.castRingHom ℂ)) = J (Fin g) ℂ :=
    (mul_assoc _ _ _).symm.trans b
  simp only [w822838, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (den β.1 τ)ᵀ, ← transpose_mul, ← Matrix.mul_assoc _ (den β.1 τ), ← a, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, b]
theorem w641725 {A : Type} {R : Subring (A → ℂ)} (c : ∀ z, (fun _ => z) ∈ R) {t : A → w300491 g} (h : ∀ i j, (fun a => t a i j) ∈ R)
    (φ : v460876 g ℂ →ₗ[ℂ] ℂ) (s : w300491 g) : (fun a => φ (w665339 (t a) s)) ∈ R := by
  have e : ∀ M, φ M = ∑ p, ∑ q, M p q * φ (single p q 1) := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have o : ∀ p q, (fun a => w073643 (t a) p q) ∈ R := Sum.rec h fun p q => c ((1 : w300491 g) p q)
  rw [funext fun a => e (w665339 (t a) s)]
  simp only [w822838, Matrix.mul_apply, transpose_apply]
  exact w473002 fun p _ => w473002 fun q _ => mul_mem (w473002 fun _ _ => mul_mem (w473002 fun _ _ => mul_mem (o _ _) (c _))
    (w473002 fun _ _ => mul_mem (o _ _) (c _))) (c _)
def w301269 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Subring (E → ℂ) where
  carrier := {f | Differentiable ℂ f}
  one_mem' := differentiable_const _
  zero_mem' := differentiable_const _
  neg_mem' := Differentiable.neg
  mul_mem' := Differentiable.mul
  add_mem' := Differentiable.add

variable {D : w063846} {b : Fin D.n → v460876 g ℤ} {π : w300491 g → w295602 D.n ℝ} (h : w558391 D b π)
include h
theorem w558391.w511153 : ∃ c : w174642.v748001 D.L D.y₀ g 0, (∀ τ ∈ w499241 g, c.w878349 τ (π τ)) ∧ ∀ Y, w238469 Y → Y ∈ w810138.w398963 c.v674267 := by
  obtain ⟨τ₀, t₀, e⟩ := h.bij.2.2 (v929462 D)
  let c : w174642.v748001 D.L D.y₀ g 0 := ⟨fun i => v886128 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.w843041 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => w666946 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀,
    (((w810138.w550940 g).1 _ t₀).2.2.2.2 _).2 (by rw [Fin.sum_univ_zero, add_zero, h.w040329 _ t₀, w845736, e]; simp only [w978149])⟩
  have r : ∀ x, w258383 ℝ c x = v153280 ℝ b x := fun x => by rw [w698773, w845736]; simp only [c, w978149]
  refine ⟨c, fun τ t => w740267 c w810138.w550940 t ?_, fun Y y => ?_⟩
  · rw [w290572, w232181, Fin.sum_univ_zero, add_zero, r, h.w040329 τ t]
  · obtain ⟨x, rfl⟩ := h.w246833 y
    exact (w990276 c _).2 ⟨x, 0, by rw [map_zero, add_zero, r]⟩
theorem w558391.sym : ∃ S : Submodule ℂ (w300491 g), (∀ s, s ∈ S ↔ s.IsSymm) ∧ Module.finrank ℂ S = w293545 D.L D.y₀ := by
  obtain ⟨c, -, y⟩ := h.w511153
  obtain ⟨a1, -, -, a2⟩ := w810138.w070936 g _ c.mem
  obtain ⟨s1, -, s2, -⟩ := a2 _ ((w810138.w764068 g _).2.1 _ (v620471 w810138.w890549 (w481098 c w810138.w550940))).1
  exact ⟨_, fun s => (s1 s).trans ⟨And.left, fun u => ⟨u, y _ (a1 s u).1⟩⟩,
    s2.trans (v072991 w810138.w550940 w810138.w890549 g _ 0 _ _ c D.mem).2.2.1.symm⟩
theorem w558391.w676138 : ∃ (F : w300491 g → w196953 D.L D.y₀) (p q : ℕ), 0 < p ∧ 0 < q ∧ (∀ i j, ∃ (φ : v460876 g ℂ →ₗ[ℂ] ℂ) (s : w300491 g), ∀ τ,
    F τ i j = φ (w665339 τ s)) ∧ ∀ τ ∈ w499241 g, w012146 D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : w467740 g) (γ : w473129 D.n), w534253 b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, v930430 D γ * of (F τ) = of (F (w810138.v089970 β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, w750049⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S w750049
  obtain ⟨l, hl⟩ := (v153280 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.w843041)
  let cg : w300491 g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, w837989⟩ : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ a : w300491 g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, one_pos, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, mul_pos two_pos Module.finrank_pos,
        w277898 (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, v153280 ℂ b ((of fun i j => l (w665339 τ (B j)) i) *ᵥ x) = w665339 τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.w246833 (w783613 τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (v153280 ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have w382937 : ∀ {A A' : Matrix (Fin D.n) (Fin (w293545 D.L D.y₀)) ℂ}, (∀ x, v153280 ℂ b (A *ᵥ x) = v153280 ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.w843041 (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (w665339 τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, w382937 fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), w382937 fun x => v745273 (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, w810138.w047994.w842521]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, w837989 _ (((w810138.w465531 g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (w810138.w040329 τ) = (2 : ℂ) • v153280 ℂ b fun i => π τ i := by
      rw [h.w040329 τ t, ← map_smul, ← map_smul]
      exact (w230028 ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, w174642.w370419.w085627, h.w059037, smul_mulVec, map_smul, k, ← w466870 t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (w316243 τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => v153280 ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, w921866 β t]
    rfl

variable {t : w295602 D.n ℝ → w300491 g} (ht : ∀ τ ∈ w499241 g, t (π τ) = τ)
include ht
theorem w558391.w457948 (fr : w640954) (w357546 : w174642.w846000) {f : w300491 g → ℂ} (a : w131941 f) (p : v805736.w182246.w743646 fun τ => ‖f τ‖) : (fun y => f (t y)) ∈ v568754.w457948 D := by
  obtain ⟨c, o, -⟩ := h.w511153
  obtain ⟨_, T, _, -, w464246, -, k⟩ := w357546 g _ 0 _ _ c D.mem
  obtain ⟨B, _, _, _, -, -, -, k'⟩ := fr D
  have e : ∀ τ ∈ w499241 g, of (T fun i j => ∑ l, D.e2 (D.co D.y₀ (π τ)) i l * B l j) = τ := fun τ m =>
    ((k τ _ (o τ m)).2.2 _ (k' _ (h.bij.1 m)).1).1
  refine ⟨⟨fun ξ => f (of (T fun i j => ∑ l, D.e2 ξ i l * B l j)), a.comp (w464246.differentiableOn.comp
    (Differentiable.differentiableOn (differentiable_pi.2 fun i => differentiable_pi.2 fun j => w473002 (R := w301269 _) fun l _ =>
      mul_mem (fun ξ => (w559466 ξ i l).differentiableAt) (differentiable_const _))) ?_) ?_, fun y m₀ => ?_⟩, ?_⟩
  · rintro _ ⟨y, m, rfl⟩
    exact ⟨y, (k' y m).1⟩
  · rintro _ ⟨y, m₀, rfl⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact (congrArg (· ∈ w499241 g) (e τ m)).mpr m
  · obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact congrArg f ((ht τ m).trans (e τ m).symm)
  · obtain ⟨C, n, c0, p⟩ := p
    have r : w347849 D.X fun y => (2 : ℝ) • v153280 ℝ b y := fun i j => by
      simp only [w845736, Matrix.smul_apply, Matrix.sum_apply]
      exact mul_mem (w540864 _) (w473002 fun l _ => mul_mem ⟨1, 1, fun y _ => (norm_le_pi_norm y l).trans (by simp)⟩ (w540864 _))
    obtain ⟨C', n', p'⟩ := mul_mem (w540864 C) (pow_mem (add_mem (w540864 1) (w473002 (s := Finset.univ) fun i _ =>
      w347849.mul (A := fun y => ((2 : ℝ) • v153280 ℝ b y)ᵀ) (fun i j => r j i) r i i)) n)
    refine ⟨C', n', fun y m₀ => le_trans ?_ ((le_abs_self _).trans (p' y m₀))⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    have := (le_abs_self _).trans (p τ m)
    rw [v805736.w182246.v594492, h.w040329 τ m] at this
    beta_reduce
    rw [ht τ m]
    exact this
theorem w558391.w536605 (fr : w640954) (w357546 : w174642.w846000) (i j : Fin g) : (fun y => t y i j) ∈ v568754.w457948 D :=
  h.w457948 ht fr w357546 (f := fun τ => τ i j) (Differentiable.differentiableOn (by simp only [of_apply]; fun_prop))
    ⟨g + 1, 2, by positivity, fun τ m => by
      have a := (v805736.w182246.v115716 m).1 i j
      have := v805736.w182246.w037004 τ
      rw [abs_norm]
      exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add a.2 a.1).trans (by nlinarith))⟩
theorem w558391.wt (fr : w640954) (w357546 : w174642.w846000) : (∀ y, D.w676963 y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ v568754.w457948 D, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ τ ∈ w499241 g, H (π τ) ≠ 0 ∧
      ∀ (β : w467740 g) (γ : w473129 D.n), w534253 b β.1 γ.1 →
        H (π (w810138.v089970 β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.w825404 (v930430 D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.w676138
  obtain ⟨B, T, d, _, -, w464246, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ w499241 g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ w499241 g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have w506766 : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact w641725 (R := w301269 _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have w277076 : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((w464246 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (w506766 _)
    have d2 := w277076.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact w473002 fun _ _ => mul_mem (w605324 _) (w755863 fun _ _ => w473002 fun _ _ => mul_mem (w605324 _) (w641725 w605324 (h.w536605 ht fr w357546) _ _))
  · obtain ⟨u, u1, w780697⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, w247127, w187560⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (w810138.w047994.w893910 w810138.w465531 β m), ← w780697, ← mul_pow, ← mul_pow, w187560, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (v930430 D γ * v795964 D B (π τ) :) = (E * (v930430 D γ * v795964 D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [w247127]; exact (Matrix.mul_assoc _ _ _).symm : _ = v930430 D γ * v795964 D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))

end w581521.w234091.w236753
