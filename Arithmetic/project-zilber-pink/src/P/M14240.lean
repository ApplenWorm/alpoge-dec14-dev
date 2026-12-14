import P.M84143

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w581521.Z.w601201
open Matrix MvPolynomial Filter Topology Metric
variable {s N i : ℕ} {A : w779472 s → Fin s → w779472 s} {p : w779472 s} {f g : w779472 s → ℂ}

def v489123 (ν : Fin s →₀ ℕ) : List (Fin s) := (List.finRange s).flatMap fun a => List.replicate (ν a) a
@[to_additive] theorem prod_wd {M : Type} [CommMonoid M] (g : Fin s → M) (ν : Fin s →₀ ℕ) :
    ((v489123 ν).map g).prod = ∏ a, g a ^ ν a := by
  rw [Fin.prod_univ_def, v489123]
  induction List.finRange s with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate, List.prod_replicate,
      List.map_cons, List.prod_cons]
theorem w110719 (ν : Fin s →₀ ℕ) : (v489123 ν).length = ν.degree := by
  rw [v489123, List.length_flatMap, ← Fin.sum_univ_def, Finsupp.degree_eq_sum]; simp
theorem w858866 (ν : Fin s →₀ ℕ) (b : Fin s) : (v489123 ν).count b = ν b := by
  rw [v489123, List.count_flatMap, ← Fin.sum_univ_def]; simp [List.count_replicate]
def v208596 (ν : v327689 s i) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => ν.1 a
theorem w040237 : Function.Injective (v208596 : v327689 s i → _) := fun _ _ e => Subtype.ext (funext fun a => Fin.ext (DFunLike.congr_fun e a))
theorem w484942 (ν : v327689 s i) : (v208596 ν).degree ≤ i := (Finsupp.degree_eq_sum _).trans_le ν.2
theorem w030159 {α : Fin s →₀ ℕ} (h : α.degree ≤ i) : ∃ ν : v327689 s i, v208596 ν = α := ⟨⟨fun a => ⟨α a, Nat.lt_succ_of_le
  ((Finsupp.le_degree a α).trans h)⟩, (Finsupp.degree_eq_sum α).ge.trans h⟩, Finsupp.ext fun _ => rfl⟩
abbrev v288669 (s : ℕ) := MvPolynomial (Fin s) ℂ
def S (f : w779472 s → ℂ) (p : w779472 s) : v288669 s →ₗ[ℂ] ℂ := (basisMonomials _ _).constr ℂ fun ν => w080424 (w739279 s) (v489123 ν) f p
theorem w964164 (ν : Fin s →₀ ℕ) : S f p (monomial ν 1) = w080424 (w739279 s) (v489123 ν) f p := (basisMonomials _ _).constr_basis ℂ _ ν
theorem w383450 (hf : AnalyticAt ℂ f p) (b : Fin s) (P : v288669 s) : S (w080424 (w739279 s) [b] f) p P = S f p (P * X b) := by
  induction P using MvPolynomial.induction_on' with
  | add P Q h k => rw [add_mul, map_add, map_add, h, k]
  | monomial ν c =>
    rw [← mul_one c, ← smul_eq_mul c, ← smul_monomial, smul_mul_assoc, map_smul, map_smul, ← pow_one (X b),
      ← monomial_add_single, w964164, w964164, ← v987712]
    exact congrArg _ (v639631 hf (List.perm_iff_count.2 fun a => by
      simp [w858866, List.count_singleton, Finsupp.single_apply])).self_of_nhds
def w135607 (k : ℕ) (R : v288669 s) : Prop := ∀ α : Fin s →₀ ℕ, k ≤ α.degree → R.coeff α = 0
theorem v891008 {P : v288669 s} (h : w135607 (i + 1) P) (T : v288669 s →ₗ[ℂ] ℂ) :
    T P = ∑ μ : v327689 s i, P.coeff (v208596 μ) * T (monomial (v208596 μ) 1) := by
  simp only [← smul_eq_mul, ← map_smul T, ← map_sum T]
  refine congrArg T (MvPolynomial.ext _ _ fun α => ?_)
  simp only [coeff_sum, coeff_smul, coeff_monomial]
  rcases le_or_gt α.degree i with l | l
  · obtain ⟨ν, rfl⟩ := w030159 l
    simp [w040237.eq_iff]
  · exact (h α l).trans (Finset.sum_eq_zero fun μ _ => by rw [if_neg fun e : v208596 μ = α => (w484942 μ).not_gt (e ▸ l), smul_zero]).symm
theorem w209064 (M : Matrix (Fin s) (Fin s) ℂ) (l : List (Fin s)) : (l.map M.toMvPolynomial).prod.IsHomogeneous l.length := by
  induction l with
  | nil => exact isHomogeneous_one _ _
  | cons a l ih => rw [List.length_cons, add_comm]; exact (M.toMvPolynomial_isHomogeneous a).mul ih
theorem sym (hA : AnalyticAt ℂ A p) (l : List (Fin s)) : ∀ h, AnalyticAt ℂ h p → ∃ R, w135607 l.length R ∧ ∀ f, AnalyticAt ℂ f p →
    w080424 A l (fun w => h w * f w) p = S f p (C (h p) * (l.map (of (A p)).toMvPolynomial).prod + R) := by
  induction l using List.reverseRecOn with
  | nil => exact fun h _ => ⟨0, fun _ _ => rfl, fun f _ => by
      rw [add_zero, C_mul', map_smul, List.map_nil, List.prod_nil, ← C_1, C_apply, w964164,
        List.eq_nil_of_length_eq_zero (w110719 0)]; rfl⟩
  | append_singleton l a ih =>
    intro h hh
    have w277002 := fun b => hh.fun_mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA a) b)
    have w085608 := fun f (hf : AnalyticAt ℂ f p) b => w464246 (A := w739279 s) analyticAt_const hf [b]
    obtain ⟨R, r1, r2⟩ := ih _ (w464246 hA hh [a])
    choose Q w087246 w105579 using fun b => ih _ (w277002 b)
    refine ⟨C (w080424 A [a] h p) * (l.map (of (A p)).toMvPolynomial).prod + R + ∑ b, Q b * X b, fun α e => ?_, fun f hf => ?_⟩
    · rw [List.length_append, List.length_singleton] at e
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, ((w209064 _ l).C_mul _).coeff_eq_zero (by omega), r1 α (by omega), coeff_sum, zero_add, zero_add]
      refine Finset.sum_eq_zero fun b _ => notMem_support_iff.1 fun m => ?_
      rw [support_mul_X, Finset.mem_map] at m
      obtain ⟨β, m, rfl⟩ := m
      exact mem_support_iff.1 m (w087246 b β (by simpa using e))
    · rw [v987712, (w602365 (w078504 hh hf a) l).self_of_nhds, add hA ((w464246 hA hh _).fun_mul hf) (hh.fun_mul (w464246 hA hf _)), r2 f hf,
        show (fun w => h w * w080424 A [a] f w) = fun w => ∑ b, 1 * (h w * A w a b * w080424 (w739279 s) [b] f w) from funext fun w =>
          (congrArg _ (w310048 _ _)).trans ((Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => by
            rw [one_mul, mul_right_comm, ← mul_assoc]; rfl)),
        (v957874 _ _ hA (fun b _ => (w277002 b).fun_mul (w085608 f hf b)) l).self_of_nhds]
      simp only [one_mul, w105579 _ _ (w085608 f hf _), w383450 hf, ← map_sum, ← map_add]
      rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, toMvPolynomial, add_left_comm,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact congrArg (fun x => S f p (_ + x)) (Finset.sum_congr rfl fun b _ => by
        rw [← C_mul_X_eq_monomial, map_mul, of_apply]; ring)
def v130047 (i : ℕ) (M : Matrix (Fin s) (Fin s) ℂ) : Matrix (v327689 s i) (v327689 s i) ℂ :=
  of fun μ ν => (bind₁ M.toMvPolynomial (monomial (v208596 ν) 1)).coeff (v208596 μ)
theorem w514229 (g : Fin s → v288669 s) (ν : Fin s →₀ ℕ) : bind₁ g (monomial ν 1) = ((v489123 ν).map g).prod := by
  rw [prod_wd]
  exact (aeval_monomial g ν 1).trans (by rw [map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _])
theorem w059886 (M M' : Matrix (Fin s) (Fin s) ℂ) : (v130047 i (M * M')).det = (v130047 i M).det * (v130047 i M').det := by
  rw [mul_comm, ← det_mul]
  refine congrArg det (Matrix.ext fun μ ν => ?_)
  rw [v130047, of_apply, funext (toMvPolynomial_mul M M'), ← bind₁_bind₁]
  exact (v891008 (i := i) (fun α e => by
    rw [w514229]; exact (w209064 M _).coeff_eq_zero (((w110719 _).trans_le (w484942 ν)).trans_lt e).ne')
    (lcoeff ℂ (v208596 μ) ∘ₗ (bind₁ M'.toMvPolynomial).toLinearMap)).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem w344779 (s i : ℕ) : ∃ m, ∀ M : Matrix (Fin s) (Fin s) ℂ, (v130047 i M).det = M.det ^ m := by
  obtain ⟨m, hm⟩ : ∃ m, ∀ a, ∑ ν : v327689 s i, v208596 ν a = m := by
    rcases isEmpty_or_nonempty (Fin s) with _ | ⟨⟨b⟩⟩
    · exact ⟨0, isEmptyElim⟩
    refine ⟨∑ ν : v327689 s i, v208596 ν b, fun a => Fintype.sum_bijective (fun ν : v327689 s i => (⟨fun c => ν.1 (Equiv.swap a b c),
      (Equiv.sum_comp (Equiv.swap a b) fun c => (ν.1 c : ℕ)).trans_le ν.2⟩ : v327689 s i)) (Function.Involutive.bijective fun ν =>
        Subtype.ext (funext fun c => congrArg ν.1 (Equiv.swap_apply_self a b c))) _ _ fun ν => ?_⟩
    simp [v208596]
  have d : ∀ D : Fin s → ℂ, (v130047 i (diagonal D)).det = (diagonal D).det ^ m := fun D => by
    have : v130047 i (diagonal D) = diagonal fun ν => ∏ a, D a ^ v208596 ν a := Matrix.ext fun μ ν => by
      have e : ∀ a, (diagonal D).toMvPolynomial a = C (D a) * X a := fun a => (Finset.sum_eq_single a
        (fun b _ n => by rw [diagonal_apply_ne' _ n, map_zero]) (by simp)).trans (by rw [diagonal_apply_eq, C_mul_X_eq_monomial])
      rw [v130047, of_apply, w514229, prod_wd]
      simp only [e, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
      rw [← prod_wd X, ← w514229, bind₁_X_left, AlgHom.id_apply, coeff_C_mul, coeff_monomial]
      rcases eq_or_ne ν μ with rfl | n
      exacts [by simp, by rw [if_neg (w040237.ne n), mul_zero, diagonal_apply_ne' _ n]]
    rw [this, det_diagonal, det_diagonal, Finset.prod_comm, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun a _ => by rw [Finset.prod_pow_eq_pow_sum, hm]
  refine ⟨m, fun M => diagonal_transvection_induction (fun M => (v130047 i M).det = M.det ^ m) M (fun D _ => d D)
    (fun ⟨a, b, n, c⟩ => ?_) fun M M' h h' => by rw [w059886, h, h', det_mul, mul_pow]⟩
  have e1 := w059886 (i := i) (transvection a b c) (transvection a b (-c))
  have e2 := w059886 (i := i) (transvection a b c * transvection a b c) (diagonal (Pi.mulSingle a 2))
  rw [transvection_mul_transvection_same _ _ n, add_neg_cancel, transvection_zero, ← diagonal_one, d, diagonal_one, det_one,
    one_pow] at e1
  rw [show transvection a b c * transvection a b c * diagonal (Pi.mulSingle a 2) = diagonal (Pi.mulSingle a 2) * transvection a b c by
    rw [transvection_mul_transvection_same _ _ n]
    ext x y
    rw [mul_diagonal, diagonal_mul]
    by_cases h : a = x ∧ b = y
    · obtain ⟨rfl, rfl⟩ := h
      simp [transvection, n, n.symm, two_mul]
    rw [transvection, transvection, Matrix.add_apply, Matrix.add_apply, single_apply_of_ne _ _ _ _ _ h, single_apply_of_ne _ _ _ _ _ h]
    rcases eq_or_ne x y with rfl | h <;> simp [h], w059886, w059886, mul_comm, d,
    mul_left_inj' (pow_ne_zero _ (by rw [det_diagonal, Finset.prod_pi_mulSingle']; simp)), left_eq_mul₀ (left_ne_zero_of_mul_eq_one e1.symm)] at e2
  rw [TransvectionStruct.det, one_pow]
  exact e2

theorem w223540 : w229598 := fun s i => (w344779 s i).imp fun m hm A h f p hA hh hf => by
  choose R r1 r2 using fun ν : v327689 s i => sym hA (v489123 (v208596 ν)) h hh
  simp only [w110719, ← w514229] at r1 r2
  have z : ∀ (ν : v327689 s i) α, (v208596 ν).degree < α.degree → (bind₁ (of (A p)).toMvPolynomial (monomial (v208596 ν) 1)).coeff α = 0 :=
    fun ν α e => by rw [w514229]; exact (w209064 _ _).coeff_eq_zero ((w110719 _).trans_lt e).ne'
  have t : (h p • v130047 i (of (A p))).BlockTriangular fun ν => (v208596 ν).degree := fun μ ν e => mul_eq_zero_of_right _ (z ν _ e)
  have t' := t.add (N := of fun μ ν => (R ν).coeff (v208596 μ)) fun μ ν e => r1 ν _ e.le
  have e := t.det.trans (.trans (Finset.prod_congr rfl fun k _ => congrArg det (Matrix.ext fun μ ν =>
    (add_eq_left.2 (r1 ν _ (ν.2.trans μ.2.symm).le)).symm)) t'.det.symm)
  rw [← hm, mul_comm _ (_ ^ _), ← det_smul, e, ← det_transpose, v778588, v778588, ← det_mul]
  refine congrArg det (Matrix.ext fun ν μ => (r2 ν _ (hf μ)).trans ((v891008 (i := i) (fun α e => ?_) _).trans
    (Finset.sum_congr rfl fun l _ => by rw [w964164, MvPolynomial.coeff_add, coeff_C_mul]; rfl)))
  rw [MvPolynomial.coeff_add, coeff_C_mul, z ν α ((w484942 ν).trans_lt e), r1 ν α ((w484942 ν).trans (Nat.le_of_succ_le e)), mul_zero, add_zero]

end w581521.Z.w601201
