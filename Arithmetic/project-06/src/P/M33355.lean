module
public import P.M93375
public import P.M71879

@[expose] public section

open w387988 UpperHalfPlane Matrix Finset Real Module
open scoped MatrixGroups Classical

namespace w461327.I
open H
noncomputable section
variable {p : ℕ} [Fact p.Prime] {φ A B : w892617 p}

theorem w444673 (a : w536022 φ A) (b : w536022 φ B) : w536022 φ (A * B) := by
  obtain ⟨c, a⟩ := a
  obtain ⟨d, b⟩ := b
  exact ⟨d * c, by rw [Matrix.mul_assoc, b, Matrix.mul_smul, ← Matrix.mul_assoc, a, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]⟩
theorem w627318 (n : φ ≠ 0) (d : IsUnit A.det) (a : w536022 φ A) : w536022 φ A⁻¹ := by
  obtain ⟨c, a⟩ := a
  have e : φ * A⁻¹ = c • (A⁻¹ * φ) := by
    rw [← nonsing_inv_mul_cancel_left A φ d, a, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ d, ← Matrix.mul_smul _ c (φ * A), ← a, nonsing_inv_mul_cancel_left _ _ d]
  have c0 : c ≠ 0 := fun z => n (by rw [← nonsing_inv_mul_cancel_left A φ d, a, z]; simp)
  exact ⟨c⁻¹, by rw [e, inv_smul_smul₀ c0]⟩
theorem w175681 (a : w536022 φ A) : w536022 φ (-A) := a.imp fun c h => by simp [h]
theorem w637391 (t : φ.trace = 0) (d : A.det ≠ 0) {k : ZMod p} (h : A * φ = k • φ) : w536022 φ A := by
  have e : φ.adjugate = -φ := by
    rw [trace_fin_two] at t
    simp [adjugate_fin_two, w536605, eq_neg_of_add_eq_zero_left t]
  have := congrArg (fun X => adjugate X * A) h
  simp only [adjugate_mul_distrib, adjugate_smul, e, Matrix.mul_assoc, adjugate_mul, Fintype.card_fin, Matrix.neg_mul,
    smul_neg, neg_inj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Nat.add_one_sub_one, pow_one] at this
  exact ⟨k / A.det * k, by rw [h, mul_smul, ← this, smul_smul, div_mul_cancel₀ _ d]⟩

theorem w619452 (s : Finset ℕ) : ∑ m ∈ s, 1 / √m ≤ 1 + 2 * √s.card := by
  suffices h : ∀ s : Finset ℕ, 0 ∉ s → ∑ m ∈ s, 1 / √m ≤ 2 * √s.card by
    rw [← sum_erase s (a := 0) (by simp)]
    refine (h _ (by simp)).trans (le_add_of_nonneg_of_le zero_le_one ?_)
    gcongr; exact erase_subset _ _
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s h ih =>
    intro z
    have n : a ∉ s := fun c => (h a c).false
    have c : (insert a s).card ≤ a := (card_le_card fun x hx => mem_Icc.2 ⟨Nat.pos_of_ne_zero fun e => z (e ▸ hx),
      (mem_insert.1 hx).elim le_of_eq fun e => (h x e).le⟩).trans (by simp)
    have := ih fun e => z (mem_insert_of_mem e)
    rw [card_insert_of_notMem n] at c ⊢
    rw [sum_insert n]
    have r : 0 < √(s.card + 1 : ℕ) := by positivity
    have k : 1 / √a ≤ 1 / √(s.card + 1 : ℕ) := by gcongr
    refine (add_le_add (k.trans ((div_le_iff₀ r).2 ?_)) this).trans_eq (sub_add_cancel _ _)
    have e1 : √(s.card + 1 : ℕ) ^ 2 = s.card + 1 := by rw [sq_sqrt (by positivity)]; simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) s.card), sq_nonneg (√(s.card + 1 : ℕ) - √s.card)]

def w467740 (φ M : w892617 p) (b : Bool) (X : w935529) (m : ℕ) : Prop := ¬p ∣ m ∧
  if b then X.det = m ∧ w536022 φ (M⁻¹ * v040221 p X) else X.det = p * m ∧ φ.det = 0 ∧ ∃ c : ZMod p, M⁻¹ * v040221 p X = c • φ

theorem w861419 (φ : w892617 p) : 1 ≤ w794211 φ ∧ √(p ^ (4 - if φ.det = 0 then 3 else 2) : ℕ) = w794211 φ ^ 2 ∧
    (p : ℝ) = w794211 φ ^ (if φ.det = 0 then 4 else 2) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  have e : (p : ℝ) = w794211 φ ^ (if φ.det = 0 then 4 else 2) := by
    rw [w794211, ← rpow_natCast, ← rpow_mul (by positivity)]
    split_ifs <;> norm_num
  refine ⟨one_le_rpow p1 (by split_ifs <;> norm_num), ?_, e⟩
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), Nat.cast_pow, e]
  split_ifs <;> ring

theorem w609620 {M : w892617 p} (hM : IsUnit M.det) {U : Sub p} (h1 : ∀ A, A.det ≠ 0 → A ∈ U ∨ w280460 U A → w536022 φ A)
    (h2 : φ.det = 0 → ∀ A, w280460 U A → ∃ c : ZMod p, A = c • φ) {τ τ' : ℍ} (c : w192991 τ) : ∃ (b : Bool) (m : ℕ),
    v490912 (if φ.det = 0 then 3 else 2) (p ^ (4 - if φ.det = 0 then 3 else 2)) (v481252 M 1 U) τ τ' ≤ 24 + 12 * w794211 φ * (1 / √m) ∧
      (m ≠ 0 → ∃ X, v785893 X ∧ w891620 X τ τ' ∧ w467740 φ M b X m) := by
  by_cases ex : ∃ X, w891620 X τ τ'
  swap
  · exact ⟨true, 0, (w042703 (not_exists.1 ex)).trans_le (by simp), fun z => absurd rfl z⟩
  obtain ⟨X, pr, h⟩ := D.w767861 ex.choose_spec
  have p0 := (Fact.out : p.Prime).pos
  have k := w831814 (i := if φ.det = 0 then 3 else 2) (U := v481252 M 1 U) c pr h (Nat.one_le_pow _ _ p0) le_rfl
  obtain ⟨w087246, w105579, w358612⟩ := w861419 φ
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h.1.le
  have n0 : 0 < n := by have := h.1; omega
  have r : 0 < √n := by positivity
  have e : v040221 p X = M * (M⁻¹ * v040221 p X) * 1 := by rw [Matrix.mul_one, mul_nonsing_inv_cancel_left _ _ hM]
  have dt : (M⁻¹ * v040221 p X).det = 0 ↔ p ∣ n := by
    rw [det_mul, mul_eq_zero_iff_left (isUnit_nonsing_inv_det M hM).ne_zero, w019863, hn, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
  rw [w105579, Nat.cast_pow, div_self (by positivity), one_mul, e, hn, Int.cast_natCast, sqrt_div' _ (by positivity),
    sqrt_div' _ (by positivity), sqrt_mul (by positivity), sqrt_sq (by positivity), sqrt_sq (by positivity)] at k
  simp only [w512122 (U := U) hM.ne_zero (show (1 : w892617 p).det ≠ 0 by simp),
    w855558 (U := U) hM.ne_zero (show (1 : w892617 p).det ≠ 0 by simp)] at k
  generalize v490912 _ _ (v481252 M 1 U) τ τ' = μ at k ⊢
  have q0 : 0 < w794211 φ := by linarith
  have a1 : 6 / (√n / w794211 φ) = 6 * w794211 φ * (1 / √n) := by field_simp
  have a2 : φ.det ≠ 0 → 6 / (√n * w794211 φ / p) = 6 * w794211 φ * (1 / √n) := fun z => by rw [w358612, ite_eq_right z]; field_simp
  have a0 : 0 ≤ 6 * w794211 φ * (1 / √n) := by positivity
  rw [a1] at k
  by_cases d : p ∣ n
  · have a3 : 6 * w794211 φ * (1 / √n) ≤ 6 := by
      rw [mul_one_div, div_le_iff₀ r]
      gcongr
      refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd n0 d)))
      rw [w358612]; exact pow_le_pow_right₀ w087246 (by split_ifs <;> simp)
    by_cases z : φ.det = 0 ∧ w280460 U (M⁻¹ * v040221 p X)
    · obtain ⟨m, rfl⟩ := d
      rw [ite_eq_left z.1] at w358612
      have w560602 : 6 / (√(p * m : ℕ) * w794211 φ / p) = 6 * w794211 φ * (1 / √m) := by
        rw [Nat.cast_mul, sqrt_mul (by positivity), w358612, show w794211 φ ^ 4 = (w794211 φ ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
        field_simp
      have w531508 : 0 ≤ 6 * w794211 φ * (1 / √m) := by positivity
      rw [ite_eq_left z.2, w560602] at k
      by_cases d : p ∣ m
      · have m0 := Nat.pos_of_mul_pos_left n0
        have : 6 * w794211 φ * (1 / √m) ≤ 6 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          gcongr
          refine le_sqrt_of_sq_le (le_trans ?_ (Nat.cast_le.2 (Nat.le_of_dvd m0 d)))
          rw [w358612]; exact pow_le_pow_right₀ w087246 (by simp)
        exact ⟨true, 0, by split_ifs at k <;> simp <;> linarith, fun z => absurd rfl z⟩
      · exact ⟨false, m, by split_ifs at k <;> linarith, fun _ => ⟨X, pr, h, d, by simpa using hn, z.1, h2 z.1 _ z.2⟩⟩
    · refine ⟨true, 0, ?_, fun z => absurd rfl z⟩
      split_ifs at k with x y y <;> simp <;> first | linarith | (rw [a2 fun w => z ⟨w, y⟩] at k; linarith)
  · by_cases z : w536022 φ (M⁻¹ * v040221 p X)
    · refine ⟨true, n, ?_, fun _ => ⟨X, pr, h, d, hn, z⟩⟩
      have w142267 : w280460 U (M⁻¹ * v040221 p X) → φ.det ≠ 0 := fun y w => d (dt.1 (by
        obtain ⟨c, e⟩ := h2 w _ y
        rw [e, det_smul, w, mul_zero]))
      split_ifs at k with x y y <;> first | linarith | (rw [a2 (w142267 y)] at k; linarith)
    · have := not_or.1 (mt (h1 _ (mt dt.1 d)) z)
      rw [ite_eq_right this.1, ite_eq_right this.2] at k
      exact ⟨true, 0, by simp; linarith, fun z => absurd rfl z⟩

theorem w620601 {X : w935529} {e m : ℕ} (h : X.det = p ^ e * m) (d : ¬p ∣ m) : v201174 p X = m := by
  rw [v201174, h, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.ordCompl_self_pow_mul _ _ Fact.out, Nat.factorization_eq_zero_of_not_dvd d, pow_zero, Nat.div_one]

theorem w601430 (n : φ ≠ 0) (t : φ.trace = 0) {τ s s' : ℍ} (c : w192991 τ) (ce : w106374 p τ) {σ σ' : ℂ ≃+* ℂ}
    (e : σ (w949631 τ) = w949631 s) (e' : σ' (w949631 τ) = w949631 s') {M M' : w892617 p} (hM : IsUnit M.det) (hM' : IsUnit M'.det)
    {X X' : w935529} {b m} (pr : v785893 X) (w634831 : v785893 X') (h : w891620 X τ s) (h' : w891620 X' τ s') (a : w467740 φ M b X m)
    (a' : w467740 φ M' b X' m) : w949631 s = w949631 s' ∧ (s = s' → w536022 φ (M⁻¹ * M')) := by
  have cm := w528651 h' (w633604 h)
  have p0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨W, k, hW, w371869, d, d'⟩ : ∃ (W : w935529) (k : ℕ), w891620 W s s' ∧ W.det = m ^ 2 ∧ X.det = p ^ k * m ∧
      X'.det = p ^ k * m := by
    cases b
    · have z : ∀ {M : w892617 p} {X}, IsUnit M.det → w467740 φ M false X m → v040221 p X * φ = 0 := fun {M X} hM ⟨_, _, d, c, e⟩ => by
        have : φ * φ = 0 := by
          rw [trace_fin_two] at t
          rw [det_fin_two] at d
          simp only [w536605, mul_apply, Fin.sum_univ_two, Matrix.zero_apply]
          grind
        rw [← mul_nonsing_inv_cancel_left M (v040221 p X) hM, e, Matrix.mul_assoc, Matrix.smul_mul, this]; simp
      obtain ⟨W, w247127, -, w187560⟩ := D.v687809 (l := p) cm (by rw [w574632, w952884]; exact D.w118672 n (z hM' a') (z hM a))
      refine ⟨W, 1, w247127, mul_left_cancel₀ (pow_ne_zero 2 p0) ?_, by simpa using a.2.1, by simpa using a'.2.1⟩
      rw [← w187560, det_mul, D.w161724, a.2.1, a'.2.1]; ring
    · exact ⟨_, 0, cm, by rw [det_mul, D.w161724, a.2.1, a'.2.1, sq], by simpa using a.2.1, by simpa using a'.2.1⟩
  constructor
  · obtain ⟨Z, w617143, w020316⟩ := D.w767861 hW
    obtain ⟨z, hz⟩ := Int.eq_ofNat_of_zero_le w020316.1.le
    have w269440 := D.w004309 (D.w666025 c h) w617143 w020316 hW
    rw [hz, w371869] at w269440
    have := (ce ![s, τ, s'] _ _ _ (fun i => by fin_cases i; exacts [⟨σ, e⟩, ⟨.refl _, rfl⟩, ⟨σ', e'⟩]) (D.w789514 pr) w634831 w617143
      (w633604 h) h' w020316).2
    rw [w620601 (D.w161724.trans d) a.1, w620601 d' a.1, w620601 (e := 0) (m := z) (by simpa using hz) fun x =>
      a.1 ((Fact.out : p.Prime).dvd_of_dvd_pow (x.trans (by exact_mod_cast w269440))), Nat.gcd_self, ← sq,
      mul_eq_right₀ (pow_ne_zero _ fun x => a.1 (by simp [x]))] at this
    exact D.v638593 w020316 (by rw [hz, this]; rfl)
  · rintro rfl
    have sg : v040221 p X' = v040221 p X ∨ v040221 p X' = -v040221 p X := (D.v484508 c pr h h' (d'.trans d.symm)).imp (congrArg _)
      fun x => by rw [x]; ext; simp
    cases b
    · obtain ⟨-, -, -, x, ex⟩ := a
      obtain ⟨-, -, -, y, w445233⟩ := a'
      have w445233 : v040221 p X' = y • (M' * φ) := by rw [← Matrix.mul_smul, ← w445233, mul_nonsing_inv_cancel_left _ _ hM']
      have w253539 : y ≠ 0 := fun z => D.w783217 w634831 (by rw [w445233, z, zero_smul])
      have w396367 : (M⁻¹ * M').det ≠ 0 := by rw [det_mul]; exact ((isUnit_nonsing_inv_det M hM).mul hM').ne_zero
      have : M⁻¹ * M' * φ = y⁻¹ • (M⁻¹ * v040221 p X') := by rw [w445233, Matrix.mul_smul, inv_smul_smul₀ w253539, Matrix.mul_assoc]
      rcases sg with z | z
      · exact w637391 t w396367 (by rw [this, z, ex, smul_smul])
      · exact w637391 t w396367 (by rw [this, z, Matrix.mul_neg, ex, ← _root_.neg_smul, smul_smul])
    · have u : IsUnit (v040221 p X').det := by
        rw [w019863, a'.2.1, Int.cast_natCast]; exact Ne.isUnit (mt (ZMod.natCast_eq_zero_iff _ _).1 a.1)
      have := w444673 (show w536022 φ (M⁻¹ * v040221 p X') from sg.elim (fun z => z ▸ a.2.2) fun z => by
        rw [z, Matrix.mul_neg]; exact w175681 a.2.2)
        (w627318 n (by rw [det_mul]; exact (isUnit_nonsing_inv_det _ hM').mul u) a'.2.2)
      rwa [Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hM', Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ u] at this

theorem w732955 (hC : v089376) (hI : w378099) {σ : ℂ ≃+* ℂ} {P P' Q Q' : w196953} {M M' : w892617 p} (c : w192991 P.τ)
    (a : v667774 σ P P' p M) (b : v667774 σ Q Q' p M') (e : Q.τ = P.τ) (e' : Q'.τ = P'.τ) : M' = M ∨ M' = -M := by
  obtain ⟨X, x1, w838305, -, x⟩ := hI σ P Q P' Q' 1 c (e ▸ D.w171810 _) (D.w102934 a) (D.w102934 b)
  have x := x p M M' (Fact.out : p.Prime).one_lt a b
  rcases D.v484508 (D.w495080 hC c (D.w102934 a)) (D.w207312 (by simp)) (D.w171810 _) (e' ▸ x1) w838305 with rfl | rfl
  · exact (show M = M' ∨ M = -M' by simpa [v040221] using x).imp Eq.symm fun z => by rw [z, neg_neg]
  · rw [show v040221 p (-1) = -1 by ext; simp [one_apply]] at x
    simpa [v040221, eq_comm, or_comm] using x

end
end w461327.I
