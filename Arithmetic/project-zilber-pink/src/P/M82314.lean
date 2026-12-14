import P.M36900

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w873567.H
open Polynomial Module Algebra Finset

variable {F E : Type} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
local notation "B" => integralClosure A E
local notation "ι" => algebraMap F E
theorem w095575 {a : F} (h : a ∈ A) : ι a ∈ B := (B).algebraMap_mem ⟨a, h⟩
theorem val {x : E} (h : x ∉ B) : ∃ O : ValuationSubring E, (∀ b ∈ B, b ∈ O) ∧ x ∉ O :=
  Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (B).toSubring) h
theorem v807956 [FiniteDimensional F E] (O : ValuationSubring E) {y : E} (hy : y ∈ O) :
    ∃ s ∈ B, s * y ∈ B ∧ ¬ O.valuation s < 1 := by
  have i := IsIntegral.of_finite F y
  obtain ⟨j, w630743, w367541⟩ := (minpoly F y).support.exists_max_image (fun n => A.valuation ((minpoly F y).coeff n))
    (support_nonempty.2 (minpoly.ne_zero i))
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (show ((minpoly F y * C ((minpoly F y).coeff j)⁻¹).map ι).IsRoot y by
    rw [IsRoot, eval_map, ← aeval_def, map_mul, minpoly.aeval, zero_mul])
  have c0 := mem_support_iff.1 w630743
  have e : ∀ n, (X * q).coeff n - q.coeff n * y = ι ((minpoly F y).coeff n * ((minpoly F y).coeff j)⁻¹) := fun n => by
    rw [← coeff_mul_C (minpoly F y), ← coeff_map, hq, sub_mul, coeff_sub, coeff_C_mul, mul_comm y]
  have m : ∀ n, (X * q).coeff n - q.coeff n * y ∈ B := fun n => e n ▸ w095575 A ((A.valuation_le_one_iff _).1 (by
    rw [map_mul, map_inv₀]
    refine mul_inv_le_one_of_le₀ ((em _).elim (w367541 n) fun c => ?_) zero_le
    rw [notMem_support_iff.1 c, map_zero]; exact zero_le))
  have b : ∀ n, (X * q).coeff n ∈ B := fun n => by_contra fun c' => by
    obtain ⟨V, v, c⟩ := val A c'
    clear c'
    refine c ((V.mem_or_inv_mem' y).elim (fun h => ?_) fun h => ?_)
    · have k : ∀ k n, (X * q).natDegree < n + k → (X * q).coeff n ∈ V := fun k => by
        induction k with
        | zero => exact fun n l => coeff_eq_zero_of_natDegree_lt l ▸ zero_mem V
        | succ k ih =>
          exact fun n l => by
            simpa only [sub_add_cancel] using add_mem (v _ (m n)) 
              (mul_mem (show q.coeff n ∈ V from coeff_X_mul q n ▸ ih (n + 1) (by omega)) h)
      exact k _ n (Nat.lt_add_left n (Nat.lt_succ_self _))
    · clear c
      obtain rfl | w253539 := eq_or_ne y 0
      · simpa using v _ (m n)
      induction n with
      | zero => simp
      | succ n ih => simpa [w253539] using mul_mem (sub_mem ih (v _ (m n))) h
  by_contra! c
  have l : ∀ n, O.valuation (q.coeff n) < 1 := fun n => c _ (coeff_X_mul q n ▸ b (n + 1)) (by simpa using sub_mem (b n) (m n))
  have := O.valuation.map_sub_lt (x := (X * q).coeff j) (y := q.coeff j * y) (g := 1) (by cases j <;> simp [l])
    (by rw [map_mul]; exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff y).2 hy)).trans_lt (l j))
  rw [e, mul_inv_cancel₀ c0, map_one, map_one] at this
  exact this.false
variable [CharZero F] [FiniteDimensional F E] [IsGalois F E] {A} {π : A} (u : ¬ IsUnit π) (ar : ∀ a : A, a ≠ 0 → ∃ k, a ∣ π ^ k)
  (w837908 : π ≠ 0)
include ar w837908 in
theorem v757872 {x : E} (h : ∀ g ∈ B, trace F E (x * g) ∈ A) : finrank F E * ι π * x ∈ B := by_contra fun c => by
  classical
  obtain ⟨O, o, c⟩ := val A c
  have p0 : (π : F) ≠ 0 := fun z => w837908 (Subtype.ext z)
  have n0 : (finrank F E : F) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have lt : O.valuation (ι π) < 1 := lt_of_not_ge fun ge => c (by
    have f : ∀ a : F, ι a ∈ O := fun a => (A.mem_or_inv_mem a).elim (fun h => o _ (w095575 A h)) fun h => by
      obtain rfl | a0 := eq_or_ne a 0
      · simp
      obtain ⟨k, b, e⟩ := ar ⟨_, h⟩ fun z => inv_ne_zero a0 (congrArg Subtype.val z)
      have e' : a * π ^ k = b := by rw [show (π : F) ^ k = a⁻¹ * b from congrArg Subtype.val e, mul_inv_cancel_left₀ a0]
      have := (O.valuation_le_one_iff _).2 (o _ (w095575 A b.2))
      rw [← e', map_mul, map_mul, map_pow, map_pow] at this
      exact (O.valuation_le_one_iff _).1 ((le_mul_of_one_le_right' (one_le_pow_of_one_le' ge k)).trans this)
    obtain ⟨p, p1, p2⟩ := IsIntegral.of_finite F (finrank F E * ι π * x)
    obtain ⟨b, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O)).1 ⟨p.map ((ι).codRestrict O f), p1.map _, by
      rw [eval₂_map]; exact p2⟩
    exact e ▸ b.2)
  obtain ⟨s, s1, s2, w624511⟩ := v807956 A O ((O.mem_or_inv_mem _).resolve_left c)
  have x0 : x ≠ 0 := fun z => c (by simp [z])
  have ac : ∀ (g : Gal(E/F)), ∀ b ∈ B, g b ∈ B := fun g b hb => IsIntegral.map (g.restrictScalars A) hb
  let I : Ideal B :=
    { carrier := {b | ∀ g ∈ B, (finrank F E * π : F)⁻¹ * trace F E (b * g) ∈ A}
      zero_mem' := fun g _ => by simp
      add_mem' := fun a b g hg => by simpa [add_mul, mul_add] using add_mem (a g hg) (b g hg)
      smul_mem' := fun a b hb g hg => by simpa [mul_assoc, mul_left_comm] using hb _ (mul_mem a.2 hg) }
  have w237090 : ∀ τ : Gal(E/F), (⟨τ s, ac τ s s1⟩ : B) ∈ I := fun τ g hg => by
    convert h _ (mul_mem s2 (ac τ.symm g hg)) using 1
    rw [← trace_eq_of_algEquiv τ.symm, ← smul_eq_mul, ← map_smul, Algebra.smul_def]
    simp only [map_mul, map_inv₀, map_natCast, AlgEquiv.symm_apply_apply]
    congr 1; field_simp
  obtain ⟨χ, hχ⟩ : ∃ χ : (B)[X], χ = ∏ τ : Gal(E/F), (X - C ⟨τ s, ac τ s s1⟩) - X ^ Fintype.card Gal(E/F) := ⟨_, rfl⟩
  have c1 : χ.map (Ideal.Quotient.mk I) = 0 := by
    simp [hχ, Polynomial.map_prod, Ideal.Quotient.eq_zero_iff_mem.2 (w237090 _)]
  have c2 : χ.map (B).val.toRingHom = MulSemiringAction.charpoly Gal(E/F) s - X ^ Fintype.card Gal(E/F) := by
    simp [hχ, Polynomial.map_prod, MulSemiringAction.charpoly_eq]
  obtain ⟨w, hw⟩ := (C_dvd_iff_dvd_coeff (algebraMap A B π) χ).2 fun k => by
    obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) (χ.coeff k).1).2 fun τ => by
      rw [show (χ.coeff k).1 = _ from (coeff_map (B).val.toRingHom k).symm.trans (congrArg (·.coeff k) c2), coeff_sub, map_sub,
        coeff_X_pow, apply_ite τ, map_one, map_zero]
      exact congrArg (· - _) (MulSemiringAction.smul_coeff_charpoly s k τ)
    have := Ideal.Quotient.eq_zero_iff_mem.1 ((coeff_map _ k).symm.trans (congrArg (·.coeff k) c1)) 1 (one_mem _)
    rw [mul_one, ← ha, trace_algebraMap, nsmul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ n0] at this
    exact ⟨algebraMap A B ⟨_, this⟩, Subtype.ext (ha.symm.trans ((congrArg ι (mul_inv_cancel_left₀ p0 a).symm).trans
      (map_mul ι π.1 _)))⟩
  have := congrArg (fun p => O.valuation (p.eval s)) c2
  simp only [eval_sub, MulSemiringAction.eval_charpoly, eval_pow, eval_X, zero_sub, Valuation.map_neg, map_pow] at this
  rw [eval_map, show s = (B).val.toRingHom ⟨s, s1⟩ from rfl, eval₂_at_apply, hw, eval_mul, eval_C, map_mul, map_mul] at this
  exact ((one_le_pow_of_one_le' (not_lt.1 w624511) _).trans (this.ge.trans
    (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (o _ (w.eval _).2))))).not_gt lt
include u ar w837908 in
theorem v072991 : ∃ e : Basis (Fin (finrank F E)) F E, (∀ i, e i ∈ B) ∧ ∀ g ∈ B, ∀ i, π * e.repr g i ∈ A := by
  classical
  have p0 : (π : F) ≠ 0 := fun z => w837908 (Subtype.ext z)
  have dA : ∀ e : Fin (finrank F E) → E, (∀ i, e i ∈ B) → discr F e ∈ A := fun e h =>
    (IsIntegrallyClosed.isIntegral_iff.1 (discr_isIntegral F h)).elim fun a c => c ▸ a.2
  have ex : ∃ k, ∃ e : Fin (finrank F E) → E, (∀ i, e i ∈ B) ∧ discr F e / π ^ k ∉ A := by
    obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral A F E
    have n := discr_not_zero_of_basis F (b.reindex (b.indexEquiv (finBasis F E)))
    have m : ∀ i, b.reindex (b.indexEquiv (finBasis F E)) i ∈ B := fun i => b.reindex_apply _ i ▸ hb _
    obtain ⟨k, c, e⟩ := ar ⟨_, dA _ m⟩ fun z => n (congrArg Subtype.val z)
    refine ⟨k + 1, _, m, fun h => u (.of_mul_eq_one (⟨_, h⟩ * c) (Subtype.ext ?_))⟩
    have e' : (π : F) ^ k = _ * c := congrArg Subtype.val e
    change π.1 * (_ / π ^ (k + 1) * c) = 1
    rw [div_mul_eq_mul_div, ← e', pow_succ]; field_simp
  obtain ⟨e, e1, e2⟩ := Nat.find_spec ex
  haveI : Nonempty (Fin (finrank F E)) := ⟨⟨0, finrank_pos⟩⟩
  obtain ⟨e, rfl⟩ : ∃ b : Basis _ F E, ⇑b = e := ⟨_, coe_basisOfLinearIndependentOfCardEqFinrank (by_contra fun c => e2 (by
    rw [discr_zero_of_not_linearIndependent F c, zero_div]; exact zero_mem _)) (Fintype.card_fin _)⟩
  refine ⟨e, e1, fun g hg i => by_contra fun c => e2 ?_⟩
  have a0 : e.repr g i ≠ 0 := fun z => c (by simp [z])
  obtain z | ⟨k, hk⟩ := (Nat.find ex).eq_zero_or_eq_succ_pred.imp_right fun c => (⟨_, c⟩ : ∃ k, Nat.find ex = k + 1)
  · simpa [z] using dA e e1
  have := not_not.1 (not_and.1 (not_exists.1 (Nat.find_min ex (k.lt_succ_self.trans_eq hk.symm))
    (Matrix.vecMul e ((Matrix.updateCol 1 i (e.repr g)).map ι))) fun j => by
      obtain rfl | n := eq_or_ne j i
      · simpa [Matrix.vecMul, dotProduct, mul_comm (e _), ← Algebra.smul_def] using hg
      · simpa [Matrix.vecMul, dotProduct, n, Matrix.one_apply, apply_ite ι] using e1 j)
  rw [discr_of_matrix_vecMul, ← Matrix.cramer_apply, Matrix.cramer_one, Module.End.one_apply] at this
  convert mul_mem (mul_mem this (pow_mem ((A.mem_or_inv_mem _).resolve_left c) 2)) π.2 using 1
  rw [hk, pow_succ π.1 k]; field_simp

theorem w401429 : w192501 := by
  intro F E _ _ _ _ _ _ A π T u ar w837908 w744651 w193074 w878625
  classical
  obtain ⟨e, e1, e2⟩ := v072991 (E := E) u ar w837908
  have tr : ∀ g i, trace F E (e.traceDual i * g) = e.repr g i := fun g i => by
    conv_lhs => rw [← e.sum_repr g]
    simp only [mul_sum, mul_smul_comm, map_sum, map_smul, e.trace_traceDual_mul]
    simp
  obtain ⟨p, hp⟩ : ∃ p, p = algebraMap F E π := ⟨_, rfl⟩
  have pB : p ∈ integralClosure A E := hp ▸ w095575 A π.2
  have d1 : ∀ i, finrank F E * p * (p * e.traceDual i) ∈ integralClosure A E := fun i => hp ▸ v757872 ar w837908 fun g hg => by
    rw [mul_assoc, ← Algebra.smul_def, map_smul, tr]; exact e2 g hg i
  have d2 : ∑ i, e.traceDual i * e i = 1 := sub_eq_zero.1 ((traceForm_nondegenerate F E).1 _ fun y => by
    rw [traceForm_apply, sub_mul, map_sub, one_mul, trace_eq_matrix_trace e y, sum_mul, map_sum, sub_eq_zero]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, tr, mul_comm]; exact (leftMulMatrix_eq_repr_mul e y i i).symm)
  have d3 : ∀ g j, ∑ i, algebraMap F E (e.repr (g * e i) j) * e.traceDual i = g * e.traceDual j := fun g j => by
    rw [← e.traceDual.sum_repr (g * _)]
    exact sum_congr rfl fun i _ => by rw [e.traceDual_repr_apply, traceForm_apply, Algebra.smul_def, ← tr]; congr 3; ring
  rw [← hp]
  obtain ⟨c, hc⟩ : ∃ c : E, c = finrank F E * p ^ 3 := ⟨_, rfl⟩
  have w010438 : c ∈ integralClosure A E := hc ▸ mul_mem (natCast_mem _ _) (pow_mem pB 3)
  have key : ∀ m, ∀ f ∈ integralClosure A E, c ^ (2 * m + 1) * T (m + 1) f ∈ integralClosure A E := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
    have sp : ∀ v ∈ integralClosure A E, ∀ w ∈ integralClosure A E,
        c ^ (2 * m) * (T (m + 1) (v * w) - v * T (m + 1) w - T (m + 1) v * w) ∈ integralClosure A E := fun v w573381 w hw => by
      rw [w193074, Nat.sum_antidiagonal_succ]
      cases m with
      | zero => simp [w744651]
      | succ m =>
        rw [Nat.sum_antidiagonal_succ']
        simp only [w744651, AddMonoidHom.id_apply, add_sub_cancel_left, mul_sum]
        refine sum_mem fun q hq => ?_
        have := mem_antidiagonal.1 hq
        convert mul_mem (ih q.1 (by omega) v w573381) (ih q.2 (by omega) w hw) using 1
        rw [← this]; ring
    intro f hf
    have M : ∀ i j, e.repr (p * f * e i) j ∈ A := fun i j => by
      rw [mul_assoc, hp, ← Algebra.smul_def, map_smul]; exact e2 _ (mul_mem hf (e1 i)) j
    have s1 : ∀ i, c ^ (2 * m) * (T (m + 1) (p * f) * e i + p * f * T (m + 1) (e i) -
        ∑ j, algebraMap F E (e.repr (p * f * e i) j) * T (m + 1) (e j)) ∈ integralClosure A E := fun i => by
      convert sub_mem (sum_mem fun j (_ : j ∈ univ) => add_mem (sp _ (w095575 A (M i j)) _ (e1 j))
        (mul_mem (pow_mem w010438 (2 * m)) (mul_mem (w878625 (m + 1) ⟨_, M i j⟩) (e1 j)))) (sp _ (mul_mem pB hf) _ (e1 i)) using 1
      rw [sum_congr rfl fun j _ => (mul_add _ _ _).symm.trans (congrArg _ (sub_add_cancel _ _)), ← mul_sum, sum_sub_distrib,
        ← map_sum, (sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm).trans (e.sum_repr (p * f * e i))]
      ring
    have s2 := sum_mem fun i (_ : i ∈ univ) => mul_mem (d1 i) (s1 i)
    have w624511 : ∑ i, e.traceDual i * ∑ j, algebraMap F E (e.repr (p * f * e i) j) * T (m + 1) (e j) =
        ∑ j, p * f * e.traceDual j * T (m + 1) (e j) := by
      simp only [← d3 (p * f), mul_sum, sum_mul]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    convert sub_mem s2 (mul_mem (mul_mem (natCast_mem _ (finrank F E)) (pow_mem pB 2)) (add_mem (sp _ pB _ hf)
      (mul_mem (pow_mem w010438 (2 * m)) (mul_mem (hp ▸ w878625 (m + 1) π : T (m + 1) p ∈ integralClosure A E) hf)))) using 1
    rw [sum_congr rfl fun i _ => show _ = finrank F E * p ^ 2 * c ^ (2 * m) * (T (m + 1) (p * f) * (e.traceDual i * e i) +
      p * f * e.traceDual i * T (m + 1) (e i) - e.traceDual i * ∑ j, algebraMap F E (e.repr (p * f * e i) j) * T (m + 1) (e j)) by
        ring, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, d2, w624511, pow_succ]
    nth_rw 2 [hc]
    ring
  intro m f hf
  rw [← hc]
  cases m with
  | zero => simpa [w744651] using hf
  | succ m => rw [show 2 * (m + 1) = 2 * m + 1 + 1 from rfl, pow_succ', mul_assoc]; exact mul_mem w010438 (key m f hf)

end w581521.w873567.H
