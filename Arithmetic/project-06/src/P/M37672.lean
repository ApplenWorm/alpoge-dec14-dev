module
public import P.M61427
public import P.M53231
public import P.M71293

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace w461327.H
variable {X Y : w935529} {τ τ' : ℍ}

theorem w074843 {k : ℤ} (hk : k ≠ 0) : w891620 (k • X) τ τ' ↔ w891620 X τ τ' := by
  have : (k : ℂ) ≠ 0 := Int.cast_ne_zero.2 hk
  refine and_congr (by rw [det_smul, Fintype.card_fin, mul_pos_iff_of_pos_left (by positivity)]) ?_
  rw [← mul_right_inj' this (b := (X 0 0 : ℂ) * τ + X 0 1)]
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  constructor <;> intro h <;> linear_combination h

theorem w633604 (h : w891620 X τ τ') : w891620 X.adjugate τ' τ :=
  ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩

theorem w528651 {τ'' : ℍ} (h : w891620 X τ' τ'') (h' : w891620 Y τ τ') : w891620 (X * Y) τ τ'' :=
  ⟨by rw [det_mul]; exact mul_pos h.1 h'.1, by
    simp only [mul_apply, Fin.sum_univ_two]; push_cast
    linear_combination (X 0 0 - X 1 0 * τ'' : ℂ) * h'.2 + (Y 1 0 * τ + Y 1 1 : ℂ) * h.2⟩

theorem w919259 (g : SL(2, ℤ)) (τ : ℍ) : w891620 g.1 τ (g • τ) := ⟨by simp, by
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [mul_div_cancel₀ _ (by simpa [denom] using denom_ne_zero g τ)]⟩

theorem w936267 {τ'' : ℍ} (h : w891620 X τ τ') (h' : w891620 X τ τ'') : τ' = τ'' := by
  refine UpperHalfPlane.ext (mul_left_cancel₀ (fun z => ?_) (h.2.symm.trans h'.2))
  have a : X 1 0 = 0 := by simpa [τ.im_ne_zero] using congrArg Complex.im z
  have b : X 1 1 = 0 := by simpa [a] using z
  simpa [det_fin_two, a, b] using h.1

theorem w288477 (h : X.det ≠ 0) : ∃ (k : ℤ) (Y : w935529), k ≠ 0 ∧ v785893 Y ∧ X = k • Y := by
  induction' e : X.det.natAbs using Nat.strong_induction_on with n ih generalizing X
  by_cases c : v785893 X
  · exact ⟨1, X, one_ne_zero, c, (one_smul _ _).symm⟩
  simp only [v785893, not_forall] at c
  obtain ⟨k, Y, rfl, u⟩ := c
  rw [det_smul, Fintype.card_fin] at h e
  have w450000 : k ≠ 0 := fun z => h (by simp [z])
  obtain ⟨l, Z, a, b, rfl⟩ := ih _ (by
    rw [← e, Int.natAbs_mul, Int.natAbs_pow]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.2 (right_ne_zero_of_mul h))
      (Nat.one_lt_pow two_ne_zero (by rw [Int.isUnit_iff] at u; omega))) (right_ne_zero_of_mul h) rfl
  exact ⟨k * l, Z, mul_ne_zero w450000 a, b, smul_smul _ _ _⟩

theorem w745991 (c : w192991 τ) (pr : v785893 X) (h : w891620 X τ τ') (h' : w891620 Y τ τ') : ∃ k : ℤ, k ≠ 0 ∧ Y = k • X := by
  obtain ⟨k, e⟩ := c _ (w528651 (w633604 h) h')
  have e2 : X.det • Y = k • X := by rw [← smul_one_mul, ← mul_adjugate, Matrix.mul_assoc, e, mul_smul_one]
  obtain ⟨g, a, b, w586492, co, w986238, w779527⟩ := Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left k h.1.ne')
  rw [w986238, w779527, mul_comm a, mul_comm b, mul_smul, mul_smul, smul_right_inj (by positivity)] at e2
  obtain ⟨s, t, st⟩ := Int.isCoprime_iff_gcd_eq_one.2 co
  obtain ⟨u, rfl⟩ := pr a (s • X + t • Y) (by
    rw [smul_add, smul_comm a t, e2, smul_smul, smul_smul, ← add_smul, mul_comm a, st, one_smul])
  have : Y = (u⁻¹.1 * b) • X := by rw [mul_smul, ← e2, smul_smul]; simp
  exact ⟨_, fun z => h'.1.ne' (by rw [this, z, zero_smul]; simp), this⟩

theorem w574632 (N : ℕ) (X Y : w935529) : v040221 N (X * Y) = v040221 N X * v040221 N Y := Matrix.map_mul (f := Int.castRingHom _)
theorem w048352 (N : ℕ) (k : ℤ) (X : w935529) : v040221 N (k • X) = (k : ZMod N) • v040221 N X := by ext; simp [-zsmul_eq_mul]
theorem w019863 (N : ℕ) (X : w935529) : (v040221 N X).det = X.det := ((Int.castRingHom (ZMod N)).map_det X).symm
theorem w952884 (N : ℕ) (X : w935529) : v040221 N X.adjugate = (v040221 N X).adjugate := (Int.castRingHom (ZMod N)).map_adjugate X

theorem w290733 {t : ℝ} (ht : 0 < t) (s : Finset ℤ) (h : 0 ∉ s) : ∑ k ∈ s, exp (-2 * π * (k ^ 2 * t)) ≤ 6 / √t := by
  have r := sqrt_pos.2 ht
  rw [← mul_self_sqrt ht.le, sqrt_mul_self r.le]
  generalize √t = r' at r
  have q : exp (-r') < 1 := exp_lt_one_iff.2 (by linarith)
  have q0 := exp_pos (-r')
  have g : ∀ (s : Finset ℤ) (f : ℤ → ℕ), (∀ k ∈ s, |k| = f k + 1) → Set.InjOn f s →
      ∑ k ∈ s, exp (-2 * π * (k ^ 2 * (r' * r'))) ≤ 3 / r' := fun s f a b => by
    refine (Finset.sum_le_sum (g := fun k => 3 * exp (-r') * exp (-r') ^ f k) fun k hk => ?_).trans ?_
    · have : (k : ℝ) ^ 2 = (f k + 1) ^ 2 := by rw [← sq_abs]; exact_mod_cast congrArg (· ^ (2 : ℕ)) (a k hk)
      rw [this, mul_assoc 3, ← pow_succ', ← exp_nat_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_one_lt_three.le (exp_pos _).le)
      rw [← exp_add]
      push_cast
      refine exp_le_exp.2 ?_
      nlinarith [pi_gt_three, sq_nonneg ((f k + 1) * r'), sq_nonneg ((f k + 1) * r' - 1)]
    · rw [← Finset.mul_sum, ← Finset.sum_image (f := fun n => exp (-r') ^ n) b]
      refine (mul_le_mul_of_nonneg_left (sum_le_hasSum _ (fun _ _ => by positivity)
        (hasSum_geometric_of_lt_one q0.le q)) (by positivity)).trans ?_
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) r]
      have := mul_le_mul_of_nonneg_left (add_one_le_exp r') q0.le
      rw [← exp_add, neg_add_cancel, exp_zero] at this
      linarith
  have n : ∀ k ∈ s, k ≠ 0 := fun k a z => h (z ▸ a)
  rw [← Finset.sum_filter_add_sum_filter_not s (0 < ·), show 6 / r' = 3 / r' + 3 / r' by ring]
  refine add_le_add (g _ (fun k => k.natAbs - 1) ?_ ?_) (g _ (fun k => k.natAbs - 1) ?_ ?_) <;>
    simp only [Set.InjOn, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq, Int.abs_eq_natAbs] <;> grind

variable {p : ℕ} [Fact p.Prime] {i y : ℕ} {U : Sub p}

theorem w059789 {t : ℝ} (ht : 1 ≤ (p : ℝ) ^ 2 * t) (s : Finset ℤ) (h : 0 ∉ s) (c : Prop) (f : ℤ → Prop)
    (hf : ∀ k, f k → (k : ZMod p) ≠ 0 → c) :
    ∑ k ∈ s, (if f k then exp (-2 * π * (k ^ 2 * t)) else 0) ≤ 6 + if c then 6 / √t else 0 := by
  have t0 : 0 < t := pos_of_mul_pos_right (one_pos.trans_le ht) (by positivity)
  rw [← Finset.sum_filter]
  split_ifs with k
  · exact (w290733 t0 _ (by simp [h])).trans (by simp)
  have d : ∀ a ∈ s.filter f, a / p * p = a := fun a ha => Int.ediv_mul_cancel
    ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 (by_contra fun n => k (hf a (Finset.mem_filter.1 ha).2 n)))
  have := w290733 (one_pos.trans_le ht) ((s.filter f).image (· / (p : ℤ))) (by
    simp only [Finset.mem_image, not_exists, not_and]
    exact fun a ha z => h (by have := d a ha; rw [z, zero_mul] at this; exact this ▸ (Finset.mem_filter.1 ha).1))
  rw [Finset.sum_image fun a ha b hb e => by rw [← d a ha, ← d b hb]; exact congrArg (· * _) e] at this
  refine (Finset.sum_congr rfl fun a ha => ?_).trans_le (this.trans ((div_le_self (by norm_num)
    (one_le_sqrt.2 ht)).trans_eq (add_zero _).symm))
  conv_lhs => rw [← d a ha]
  push_cast; ring_nf

theorem w895442 {k : ZMod p} (h : k ≠ 0) {A : w892617 p} (a : w280460 U (k • A)) : w280460 U A := fun B b => by
  have := a B b
  rwa [w378046, w665458, mul_eq_zero_iff_left h, w378046] at this

theorem w042703 (h : ∀ X, ¬w891620 X τ τ') : v490912 i y U τ τ' = 0 := by
  have : IsEmpty {X // w891620 X τ τ'} := ⟨fun X => h _ X.2⟩
  exact tsum_empty

theorem w831814 (c : w192991 τ) (pr : v785893 X) (h : w891620 X τ τ') (w223984 : 1 ≤ y) (y2 : y ≤ p ^ (4 - i)) :
    v490912 i y U τ τ' ≤ 12 + (if v040221 p X ∈ U then 6 / √(X.det / √y) else 0) +
      y / p ^ (4 - i) * if w280460 U (v040221 p X) then 6 / √(X.det * √y / p ^ 2) else 0 := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have D : (1 : ℝ) ≤ X.det := by exact_mod_cast h.1
  have s1 : 1 ≤ √(y : ℝ) := one_le_sqrt.2 (Nat.one_le_cast.2 w223984)
  have w501625 : (y : ℝ) ≤ p ^ (4 - i) := by exact_mod_cast y2
  have s2 : √(y : ℝ) ≤ p ^ 2 := sqrt_le_iff.2 ⟨by positivity, w501625.trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ p1 (by omega))⟩
  refine Real.tsum_le_of_sum_le (fun _ => by unfold wt; positivity) fun s => ?_
  choose k w450000 hk using fun Y : {Y // w891620 Y τ τ'} => w745991 c pr h Y.2
  have n : 0 ∉ s.image k := by simp [w450000]
  have a := w059789 (p := p) (t := X.det / √y) (by rw [mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith) _ n
    (v040221 p X ∈ U) (fun k => (k : ZMod p) • v040221 p X ∈ U) fun k a b => (U.smul_mem_iff b).1 a
  have b := mul_le_mul_of_nonneg_left (w059789 (p := p) (t := X.det * √y / p ^ 2)
    (by rw [mul_div_cancel₀ _ (by positivity)]; nlinarith) _ n
    (w280460 U (v040221 p X)) (fun k => w280460 U ((k : ZMod p) • v040221 p X)) fun k a b => w895442 b a)
    (by positivity : 0 ≤ (y : ℝ) / p ^ (4 - i))
  have := (div_le_one (by positivity)).2 w501625
  refine le_trans (le_of_eq ?_) ((add_le_add a b).trans (by linarith))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_image fun a _ b _ e => Subtype.ext (by rw [hk a, hk b, e])]
  refine Finset.sum_congr rfl fun Y _ => ?_
  conv_lhs => rw [hk Y]
  simp only [wt, w048352, det_smul, Fintype.card_fin, mul_ite, mul_zero]
  push_cast; ring_nf

theorem w689898 (c : w192991 τ) (h : w891620 X τ τ') (a : v040221 p X ≠ 0) (b : v040221 p X ∈ U) {n : ℕ} (n1 : n < p)
    (w570428 : (n ^ 2 * X.det) ^ 2 ≤ y) : n ≤ lo y U τ τ' := by
  obtain ⟨l, Z, w702372, pr, e⟩ := w288477 h.1.ne'
  have hz := (w074843 w702372).1 (e ▸ h)
  have f : {X | w891620 X τ τ' ∧ w322395 y U X}.Finite := ((Set.finite_Icc (-y : ℤ) y).image (· • Z)).subset
    fun Y hY => by
      obtain ⟨k, -, rfl⟩ := w745991 c pr hz hY.1
      have := (Int.le_self_sq _).trans hY.2.2.2
      rw [det_smul, Fintype.card_fin] at this
      have := (le_mul_of_one_le_right (sq_nonneg k) hz.1).trans this
      exact ⟨k, abs_le.1 ((Int.le_self_sq _).trans (by rwa [sq_abs])), rfl⟩
  have x0 : X ≠ 0 := fun z => h.1.ne' (by simp [z])
  refine le_of_eq_of_le (by simp) (Set.ncard_le_ncard_of_injOn (s := Finset.Icc 1 n) (fun k : ℕ => (k : ℤ) • X)
    (fun k hk => ?_) (fun a _ b _ e => Nat.cast_injective (smul_left_injective ℤ x0 e)) f)
  obtain ⟨w456038, w475049⟩ := Finset.mem_Icc.1 hk
  refine ⟨(w074843 (by omega)).2 h, ?_, w048352 p k X ▸ U.smul_mem _ b, le_trans ?_ w570428⟩
  · rw [w048352, Int.cast_natCast]
    exact smul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).1 (Nat.not_dvd_of_pos_of_lt w456038 (by omega))) a
  · have := h.1
    rw [det_smul, Fintype.card_fin]; gcongr

variable {g h A φ : w892617 p}

theorem w512122 (hg : g.det ≠ 0) (hh : h.det ≠ 0) : g * A * h ∈ v481252 g h U ↔ A ∈ U :=
  ⟨fun ⟨B, b, e⟩ => by
    rwa [← ((isUnit_iff_isUnit_det g).2 hg.isUnit).mul_left_cancel
      (((isUnit_iff_isUnit_det h).2 hh.isUnit).mul_right_cancel (show g * B * h = g * A * h from e))],
    fun a => ⟨A, a, rfl⟩⟩

theorem w855558 (hg : g.det ≠ 0) (hh : h.det ≠ 0) : w280460 (v481252 g h U) (g * A * h) ↔ w280460 U A := by
  have k : ∀ B, w624301 (g * A * h) (g * B * h) = g.det * h.det * w624301 A B := fun B => by
    simp only [w504946, mul_apply, Fin.sum_univ_two, det_fin_two]; ring
  exact ⟨fun a B b => by simpa [k, hg, hh] using a _ ((w512122 hg hh).2 b),
    by rintro a _ ⟨B, b, rfl⟩; exact (k B).trans (by rw [a B b, mul_zero])⟩

theorem w731089 (hg : g.det ≠ 0) (hh : h.det ≠ 0) (A : w892617 p) : g * (g⁻¹ * A * h⁻¹) * h = A := by
  rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hh.isUnit, mul_nonsing_inv_cancel_left _ _ hg.isUnit]

theorem w920766 (hg : g.det ≠ 0) (hh : h.det ≠ 0) (c : w263970 i U) : w263970 i (v481252 g h U) :=
  ⟨(Submodule.equivMapOfInjective _ (LinearMap.injective_iff_surjective.2 fun A => ⟨_, w731089 hg hh A⟩)
    U).finrank_eq.symm.trans c.1, c.2.imp (And.imp_right fun a A b => by
      rw [← w731089 hg hh A] at b ⊢
      rw [det_mul, det_mul, a _ ((w855558 hg hh).1 b), mul_zero, zero_mul])
    (And.imp_right fun ⟨A, a, b⟩ => ⟨_, (w512122 hg hh).2 a, by simp [*]⟩)⟩

end w461327.H
