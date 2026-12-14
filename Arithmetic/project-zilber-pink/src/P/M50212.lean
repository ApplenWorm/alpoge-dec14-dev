import Mathlib
import P.M39599
import P.M85267
import P.M84747
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open Matrix

section
open Polynomial

theorem w932983 (p : ℤ[X]) (hp : p.Monic) : ∃ (k : ℕ) (h : ℤ[X]), p = X ^ k * h ∧ h.Monic ∧ h.coeff 0 ≠ 0 := by
  obtain ⟨h, e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp.ne_zero 0
  rw [map_zero, sub_zero] at e n
  exact ⟨_, h, e, (monic_X.pow _).of_mul_monic_left (e ▸ hp), fun z => n (X_dvd_iff.2 z)⟩

theorem w246998 {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {μ : ℂ} {B : ℕ} (hμ : ‖μ‖ ≤ B) :
    ‖(p.map (Int.castRingHom ℂ)).eval μ‖ ≤ ((c : ℝ) + 1) * C * ((B : ℝ) + 1) ^ c := by
  rw [eval_map, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd) μ]
  refine (norm_sum_le _ _).trans ?_
  have w277002 : (0 : ℝ) ≤ B := B.cast_nonneg
  have : ∀ i ∈ Finset.range (c + 1), ‖(Int.castRingHom ℂ) (p.coeff i) * μ ^ i‖ ≤ C * ((B : ℝ) + 1) ^ c := fun i hi => by
    rw [norm_mul, norm_pow, eq_intCast, Complex.norm_intCast]
    refine mul_le_mul (by exact_mod_cast hc i) ((pow_le_pow_left₀ (norm_nonneg _) (hμ.trans (by linarith)) i).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))) (by positivity) (by positivity)
  refine (Finset.sum_le_sum this).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

theorem w316891 (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) (μ : ℂ) :
    ((P.map (evalRingHom t) - C (q.eval t)).map (Int.castRingHom ℂ)).eval μ =
      (w209888.w543396.ev P μ).eval (t : ℂ) - (q.map (Int.castRingHom ℂ)).eval (t : ℂ) := by
  rw [Polynomial.map_sub, eval_sub, map_C, eval_C, eval_intCast_map, Int.cast_id]
  congr 1
  exact RingHom.congr_fun (f := (evalRingHom μ).comp ((mapRingHom (Int.castRingHom ℂ)).comp (mapRingHom (evalRingHom t))))
    (g := (evalRingHom (t : ℂ)).comp ((evalRingHom (C μ)).comp (mapRingHom (mapRingHom (Int.castRingHom ℂ)))))
    (ringHom_ext' (ringHom_ext' (RingHom.ext_int _ _) (by simp)) (by simp)) P

theorem w790081 {R : Type} [CommRing R] (φ : ℤ →+* R) (P : ℤ[X][X]) (q : ℤ[X]) (t : ℤ) :
    (P.map (evalRingHom t) - C (q.eval t)).map φ = P.map (eval₂RingHom φ (φ t)) - C (q.eval₂ φ (φ t)) := by
  have e : φ.comp (evalRingHom t) = eval₂RingHom φ (φ t) := ringHom_ext (fun a => by simp) (by simp)
  rw [Polynomial.map_sub, map_C, Polynomial.map_map, e]
  exact congrArg (_ - C ·) (RingHom.congr_fun e q)
end

theorem w675582 {n l : ℕ} [Fact l.Prime] {R : w427199 n ℚ_[l]} (hR : ∀ i j, ‖R i j‖ ≤ 1) (z : w295602 n ℚ_[l]) : ‖R *ᵥ z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i => by
    simp only [mulVec, dotProduct]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg z) fun j _ =>
      (norm_mul_le _ _).trans ((mul_le_mul (hR i j) (norm_le_pi_norm z j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem w536662 {n l : ℕ} [Fact l.Prime] (S w682678 : w427199 n ℚ_[l]) (K V w182391 M : w427199 n ℤ) (w020806 ρ : ℤ) (hq : w020806 ≠ 0) (hρ : ρ ≠ 0)
    (hS : (w020806 : ℚ_[l]) • (S - 1) = w182391.map (Int.castRingHom ℚ_[l]))
    (hP : (ρ : ℚ_[l]) • (1 - w682678) = M.map (Int.castRingHom ℚ_[l]))
    (hK : V * w182391 * M = K * M) (w557112 : ¬ (l : ℤ) ∣ K.det) (hSP : S * w682678 = w682678) (x : w295602 n ℚ_[l]) :
    ‖x - w682678 *ᵥ x‖ ≤ ‖S *ᵥ x - x‖ := by
  let ι : ℤ_[l] →+* ℚ_[l] := PadicInt.Coe.ringHom
  let w646443 := K.map (Int.castRingHom ℤ_[l])
  have hu : IsUnit w646443.det := by
    have e : w646443.det = ((K.det : ℤ) : ℤ_[l]) := (RingHom.map_det (Int.castRingHom ℤ_[l]) K).symm
    rw [e, PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => w557112 ((PadicInt.norm_int_lt_one_iff_dvd _).1 h))
  have w151872 : ∀ Z : w427199 n ℤ, (Z.map (Int.castRingHom ℤ_[l])).map ι = Z.map (Int.castRingHom ℚ_[l]) := fun Z =>
    Matrix.ext fun i j => by simp [ι]
  let R : w427199 n ℚ_[l] := (w020806 : ℚ_[l]) • ((w646443⁻¹ * V.map (Int.castRingHom ℤ_[l])).map ι)
  have hR : ∀ i j, ‖R i j‖ ≤ 1 := fun i j => by
    simp only [R, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, norm_mul]
    exact (mul_le_mul (Padic.norm_int_le_one w020806) (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e1 : (S - 1) * (1 - w682678) = S - 1 := by rw [mul_sub, mul_one, sub_mul, one_mul, hSP, sub_self, sub_zero]
  have w873201 : (ρ : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hρ
  have e2 : 1 - w682678 = (ρ : ℚ_[l])⁻¹ • M.map (Int.castRingHom ℚ_[l]) := by rw [← hP, smul_smul, inv_mul_cancel₀ w873201, one_smul]
  have w694113 : (w646443⁻¹).map ι * w646443.map ι = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hu, Matrix.map_one _ (map_zero ι) (map_one ι)]
  have q0 : (w020806 : ℚ_[l]) ≠ 0 := Int.cast_ne_zero.2 hq
  have e0 : S - 1 = (w020806 : ℚ_[l])⁻¹ • w182391.map (Int.castRingHom ℚ_[l]) := by rw [← hS, smul_smul, inv_mul_cancel₀ q0, one_smul]
  have key : R * (S - 1) = 1 - w682678 := by
    calc R * (S - 1) = R * (S - 1) * (1 - w682678) := by rw [mul_assoc, e1]
      _ = (ρ : ℚ_[l])⁻¹ • ((w646443⁻¹).map ι * (V * w182391 * M).map (Int.castRingHom ℚ_[l])) := by
          rw [e0, e2]
          simp only [R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.map_mul, w151872, mul_assoc]
          congr 1
          field_simp
      _ = 1 - w682678 := by rw [hK, Matrix.map_mul, ← w151872 K, ← mul_assoc, w694113, one_mul, e2]
  have h1 : (S - 1) *ᵥ x = S *ᵥ x - x := by rw [sub_mulVec, one_mulVec]
  calc ‖x - w682678 *ᵥ x‖ = ‖R *ᵥ (S *ᵥ x - x)‖ := by rw [← h1, mulVec_mulVec, key, sub_mulVec, one_mulVec]
    _ ≤ _ := w675582 hR _

section
open Polynomial

theorem w491706 {s : Multiset ℂ} {w488775 : ℝ} (h1 : 0 ≤ w488775) (h : ∀ a ∈ s, ‖a‖ ≤ w488775) :
    ‖(s.map fun a => (0 : ℂ) - a).prod‖ ≤ w488775 ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    calc _ ≤ w488775 * w488775 ^ Multiset.card s := mul_le_mul (by rw [zero_sub, norm_neg]; exact h a (Multiset.mem_cons_self a s))
          (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)) (norm_nonneg _) h1
      _ = _ := by ring

theorem w978979 {n : ℕ} (A : w427199 n ℤ) (S : Set ℂ) (hS : S.Finite)
    (ex : ∀ w064955 M2 : w427199 n ℂ, (∀ μ ∈ S, ∀ v, A.map (Int.castRingHom ℂ) *ᵥ v = μ • v → w064955 *ᵥ v = M2 *ᵥ v) → w064955 = M2)
    (y : ℤ[X]) (hy : ∀ μ ∈ S, (y.map (Int.castRingHom ℂ)).eval μ = 0 ↔ μ = 0) :
    ∃ (ρ : ℤ) (V : w427199 n ℤ), ρ ≠ 0 ∧ (V * aeval A y) * (V * aeval A y) = ρ • (V * aeval A y) ∧
      A * (ρ • 1 - V * aeval A y) = 0 ∧ ∀ w488775 : ℝ, 1 ≤ w488775 → (∀ μ ∈ S, ‖(y.map (Int.castRingHom ℂ)).eval μ‖ ≤ w488775) →
        |(ρ : ℝ)| ≤ w488775 ^ n := by
  set ι := Int.castRingHom ℂ
  set Z := aeval A y
  have hZc : Z.map ι = aeval (A.map ι) (y.map ι) := w209888.w543396.w179757 ι A y
  obtain ⟨k, h, hχ, hm, h0⟩ := w932983 Z.charpoly (charpoly_monic Z)
  set ρ := h.coeff 0
  set V : w427199 n ℤ := -aeval Z h.divX
  set w281531 : ℂ → ℂ := fun μ => (y.map ι).eval μ
  have ev : ∀ μ v, A.map ι *ᵥ v = μ • v → Z.map ι *ᵥ v = w281531 μ • v := fun μ v e => by
    rw [hZc]; exact w209888.w543396.w376445 e _
  have hc : (Z.map ι).charpoly = X ^ k * h.map ι := by rw [charpoly_map, hχ, Polynomial.map_mul, Polynomial.map_pow, map_X]
  have w432456 : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v → μ ≠ 0 → (h.map ι).eval (w281531 μ) = 0 := fun μ m v z e n => by
    have t := w209888.w543396.w376445 (ev μ v e) (Z.map ι).charpoly
    rw [aeval_self_charpoly, zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    rw [hc, eval_mul, eval_pow, eval_X] at t'
    exact (mul_eq_zero.1 t').resolve_left (pow_ne_zero _ (mt (hy μ m).1 n))
  have hd : ∀ w : ℂ, (h.map ι).eval w = w * (h.divX.map ι).eval w + ρ := fun w => by
    conv_lhs => rw [← X_mul_divX_add h]
    simp [ρ]
  have hM : ∀ μ v, A.map ι *ᵥ v = μ • v → (V * Z).map ι *ᵥ v = ((ρ : ℂ) - (h.map ι).eval (w281531 μ)) • v := fun μ v e => by
    have w951878 : V.map ι = -aeval (Z.map ι) (h.divX.map ι) := by
      rw [Matrix.map_neg _ (map_neg ι), w209888.w543396.w179757]
    rw [Matrix.map_mul, ← mulVec_mulVec, ev μ v e, mulVec_smul, w951878, neg_mulVec, w209888.w543396.w376445 (ev μ v e), hd, smul_neg,
      smul_smul, ← neg_smul]
    congr 1; ring
  have mv : ∀ μ ∈ S, ∀ v, v ≠ 0 → A.map ι *ᵥ v = μ • v →
      ((ρ : ℂ) - (h.map ι).eval (w281531 μ) = 0 ∧ μ = 0) ∨ ((ρ : ℂ) - (h.map ι).eval (w281531 μ) = ρ ∧ μ ≠ 0) := fun μ m v z e => by
    by_cases n : μ = 0
    · left; refine ⟨?_, n⟩
      rw [show w281531 μ = 0 from (hy μ m).2 n, hd, zero_mul, zero_add, sub_self]
    · right; exact ⟨by rw [w432456 μ m v z e n, sub_zero], n⟩
  have inj : Function.Injective fun M : w427199 n ℤ => M.map ι := Matrix.map_injective (Int.castRingHom ℂ).injective_int
  refine ⟨ρ, V, h0, inj (ex ((V * Z * (V * Z)).map ι) ((ρ • (V * Z)).map ι) fun μ m v e => ?_),
    inj (ex ((A * (ρ • 1 - V * Z)).map ι) ((0 : w427199 n ℤ).map ι) fun μ m v e => ?_), fun w488775 w747348 hb => ?_⟩
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_mul, ← mulVec_mulVec, hM μ v e, mulVec_smul, hM μ v e, smul_smul,
      show (ρ • (V * Z)).map ι = (ρ : ℂ) • (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul, eq_intCast], smul_mulVec, hM μ v e, smul_smul]
    rcases mv μ m v z e with ⟨t, -⟩ | ⟨t, -⟩ <;> rw [t] <;> ring_nf
  · obtain rfl | z := eq_or_ne v 0
    · simp
    rw [Matrix.map_zero _ (map_zero ι), zero_mulVec, Matrix.map_mul, ← mulVec_mulVec,
      show (ρ • 1 - V * Z).map ι = (ρ : ℂ) • 1 - (V * Z).map ι from Matrix.ext fun i j => by
        rw [Matrix.map_apply, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, map_sub,
          smul_eq_mul, smul_eq_mul, map_mul, eq_intCast, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp, sub_mulVec, smul_mulVec, one_mulVec, hM μ v e, ← sub_smul,
      mulVec_smul, e, smul_smul]
    rcases mv μ m v z e with ⟨t, t'⟩ | ⟨t, t'⟩
    · rw [t', mul_zero, zero_smul]
    · rw [t, sub_self, zero_mul, zero_smul]
  have w217862 := IsAlgClosed.splits (h.map ι)
  have w098450 : ∀ ν ∈ (h.map ι).roots, ‖ν‖ ≤ w488775 := fun ν hν => by
    have w575353 : (h.map ι).eval ν = 0 := (mem_roots (hm.map ι).ne_zero).1 hν
    have r1 : (Z.map ι).charpoly.eval ν = 0 := by rw [hc, eval_mul, w575353, mul_zero]
    rw [eval_charpoly] at r1
    obtain ⟨v, z, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.2 r1
    have e : Z.map ι *ᵥ v = ν • v := by
      rw [sub_mulVec, sub_eq_zero] at w573381
      rw [← w573381]; funext i; simp [mulVec_diagonal]
    let Φ : ℂ[X] := ∏ rr ∈ hS.toFinset, (X - C (w281531 rr))
    have h1 : aeval (Z.map ι) Φ = 0 := ex _ _ fun μ m w e' => by
      rw [w209888.w543396.w376445 (ev μ w e'), zero_mulVec, eval_prod]
      rw [Finset.prod_eq_zero (hS.mem_toFinset.2 m) (by simp), zero_smul]
    have h2 := w209888.w543396.w376445 e Φ
    rw [h1, zero_mulVec] at h2
    have h3 := (smul_eq_zero.1 h2.symm).resolve_right z
    rw [eval_prod, Finset.prod_eq_zero_iff] at h3
    obtain ⟨rr, m, t⟩ := h3
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at t
    exact t ▸ hb rr (hS.mem_toFinset.1 m)
  have e0 : (ρ : ℂ) = ((h.map ι).roots.map fun a => (0 : ℂ) - a).prod := by
    rw [← w217862.eval_eq_prod_roots_of_monic (hm.map ι) 0, ← coeff_zero_eq_eval_zero, coeff_map]
    rfl
  have c1 : Multiset.card (h.map ι).roots ≤ n := by
    rw [splits_iff_card_roots.1 w217862, natDegree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
    have := charpoly_natDegree_eq_dim Z
    rw [hχ, (monic_X.pow k).natDegree_mul hm, natDegree_X_pow, Fintype.card_fin] at this
    omega
  calc |(ρ : ℝ)| = ‖(ρ : ℂ)‖ := (Complex.norm_intCast ρ).symm
    _ ≤ w488775 ^ Multiset.card (h.map ι).roots := e0 ▸ w491706 (by linarith) w098450
    _ ≤ w488775 ^ n := pow_le_pow_right₀ w747348 c1
end

section
open Polynomial w209888.w543396 w581521.L
open w692049 (w277309 w962158)

theorem w257202 (K B : ℕ) : K ≤ (B + 2) ^ K := K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) K)

theorem w180846 {p : ℤ[X]} {c C : ℕ} (hd : p.natDegree ≤ c) (hc : ∀ i, |p.coeff i| ≤ C) {z c' : ℕ} (hz : z ≤ c') :
    |p.eval (z : ℤ)| ≤ ((c + 1) * C * (c' + 1) ^ c : ℕ) := by
  have t := w246998 hd hc (μ := (z : ℂ)) (B := c') (by rw [Complex.norm_natCast]; exact_mod_cast hz)
  rw [show ((z : ℂ)) = (((z : ℤ) : ℤ) : ℂ) by push_cast; rfl, eval_intCast_map, eq_intCast, Complex.norm_intCast] at t
  exact_mod_cast t

theorem w020206 (p : ℤ[X]) (t : ℤ) : aeval (t : ℚ) p = ((p.eval t : ℤ) : ℚ) := by
  rw [aeval_def, eval₂_at_intCast, eq_intCast, Int.cast_id]

theorem w277931 {n : ℕ} (G : w427199 n ℤ[X]) (w828684 : ℤ) (hG : ∀ i j, (G i j).coeff 0 = if i = j then w828684 else 0) (N w : ℤ)
    (q : ℤ[X]) (u' : ℤ) (hq : q.eval (w828684 * N * w) = w828684 * u') (hu : u' ≠ 0) (hQ : w828684 ≠ 0) :
    ∃ H : w427199 n ℤ, (((q.eval (w828684 * N * w) : ℤ) : ℚ))⁻¹ • G.map (aeval ((w828684 * N * w : ℤ) : ℚ)) =
      (u' : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • w277309 H) := by
  have k : ∀ i j, ∃ h : ℤ, (G i j).eval (w828684 * N * w) = (if i = j then w828684 else 0) + w828684 * N * w * h := fun i j => by
    obtain ⟨h, e⟩ := sub_dvd_eval_sub (w828684 * N * w) 0 (G i j)
    exact ⟨h, by rw [← hG, coeff_zero_eq_eval_zero, ← sub_eq_iff_eq_add', e, sub_zero]⟩
  choose H hH using k
  refine ⟨Matrix.of H, Matrix.ext fun i j => ?_⟩
  have q0 : (w828684 : ℚ) ≠ 0 := Int.cast_ne_zero.2 hQ
  have u0 : (u' : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, w277309, Matrix.of_apply,
    w020206, hH, hq]
  split_ifs <;> push_cast <;> field_simp <;> ring


theorem w355488 {n l : ℕ} [Fact l.Prime] {c : ℤ} {X W : w427199 n ℚ} {Y : w427199 n ℤ} (h : (c : ℚ) • (X - W) = w277309 Y) :
    (c : ℚ_[l]) • (E.v734540 X - E.v734540 W) = Y.map (Int.castRingHom ℚ_[l]) := Matrix.ext fun i j => by
  have := congrArg (fun r : ℚ => (r : ℚ_[l])) (congrFun (congrFun h i) j)
  simpa [E.v734540, w277309] using this

theorem w624871 {n l : ℕ} [Fact l.Prime] : (E.v734540 (1 : w427199 n ℚ) : w427199 n ℚ_[l]) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem w735079 : w794137 := by
  intro D
  have a2 : w810138.F.w410957 := w810138.F.w774639 w810138.F.w094303
  obtain ⟨c, w450325⟩ := w937140 a2 (1 + D.n + D.n)
  obtain ⟨e1, he1⟩ : ∃ e, e = (c + 1) + c + (c + 1) * c := ⟨_, rfl⟩
  obtain ⟨e2, w441559⟩ : ∃ e, e = (c + 1) + (1 + e1) + c := ⟨_, rfl⟩
  refine ⟨c + e1 + e2 * D.n, fun 𝔱 x B a f d w057948 hT => ?_⟩
  set ι := Int.castRingHom ℂ
  set w849624 := ad D.L ℤ a
  set w751243 := w849624.map ι
  have w087246 : ad D.L ℚ (w684624 a) = w277309 w849624 := (w240050.w769822.w600122 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (w684624 a)).map (Rat.cast : ℚ → ℂ) = w751243 := w087246 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  have hx : x ∈ D.X := w057948.1
  have H : w234091.w776185 D x (w684624 a) := by
    show ad D.L ℝ x *ᵥ w729349 (w684624 a) = 0
    refine Submodule.span_induction (p := fun y _ => ad D.L ℝ y *ᵥ w729349 (w684624 a) = 0) ?_ ?_ ?_ ?_ w057948.2.2
    · rintro _ ⟨b, hb, rfl⟩
      rw [w605519, w691207, w506176, show ad D.L ℚ (w684624 a) *ᵥ b = 0 from ((hT.ker b).1.1 hb)]
      funext i; simp [w729349]
    · rw [w611040, zero_mulVec]
    · intro y z _ _ hy hz; rw [w512220, add_mulVec, hy, hz, add_zero]
    · intro r y _ hy; rw [w758509, smul_mulVec, hy, smul_zero]
  have w647299 := @ex D x hx (w684624 a) H w751243 hA
  have ex' : ∀ w064955 M2 : w427199 D.n ℂ, (∀ μ ∈ w467740 w751243, ∀ v, w751243 *ᵥ v = μ • v → w064955 *ᵥ v = M2 *ᵥ v) → w064955 = M2 :=
    fun w064955 M2 hh => w647299 fun μ m _ v k => hh μ m v k
  obtain ⟨s1, s2, w624511⟩ := v657442 w849624
  have hfr : ∀ (μ : ℂ) v, v ≠ 0 → w751243 *ᵥ v = μ • v → ‖μ‖ ≤ B := fun μ v z e => by
    have t := w376445 e (f.map ι)
    rw [← w179757, hT.w455305.2.2.2.1, Matrix.map_zero _ (map_zero ι), zero_mulVec] at t
    have t' := (smul_eq_zero.1 t.symm).resolve_right z
    refine hT.w455305.2.2.2.2 μ (mem_rootSet.2 ⟨hT.w455305.1.ne_zero, ?_⟩)
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq]; exact t'
  have w773264 : ∀ μ ∈ w467740 w751243, ‖μ‖ ≤ B := fun μ m => by
    rcases m with rfl | ⟨v, z, e | e⟩
    · simp
    · exact hfr μ v z e
    · exact norm_neg μ ▸ hfr (-μ) v z (by rw [neg_smul, ← e, neg_mulVec, neg_neg])
  obtain ⟨P, q, m, z₀, u⟩ := w450325 (w467740 w751243) B s1 s2 fun μ hμ => ⟨(w624511 μ hμ).1, w773264 μ hμ, (w624511 μ hμ).2⟩
  obtain ⟨w513159, hPc, hqs, hm0, hz₀, w190203, hqz⟩ := u.sz
  have hy0 : ∀ μ ∈ w467740 w751243, ((P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).map ι).eval μ = 0 ↔ μ = 0 := fun μ hμ => by
    rw [w316891, Int.cast_natCast, ← u.zero (.inl rfl), sub_eq_zero]
    exact ⟨fun t => u.inj hμ (.inl rfl) t, fun t => t ▸ rfl⟩
  obtain ⟨ρ, V, w401770, w432643, w571516, w833284⟩ := w978979 w849624 (w467740 w751243) s1 ex' _ hy0
  obtain ⟨C1, w351613⟩ : ∃ C1 : ℕ, C1 = (c + 1) * (B + 2) ^ c * (c + 1) ^ c := ⟨_, rfl⟩
  have hqc : ∀ i, |q.coeff i| ≤ ((B + 2) ^ c : ℕ) := hqs.2
  have hQz : |q.eval (z₀ : ℤ)| ≤ C1 := w351613 ▸ w180846 hqs.1 hqc hz₀
  have hPz : ∀ k, |(P.coeff k).eval (z₀ : ℤ)| ≤ C1 := fun k => w351613 ▸ w180846 (hPc k).1 (hPc k).2 hz₀
  have w590547 : (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).natDegree ≤ c :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_map_le (f := evalRingHom (z₀ : ℤ)) (p := P)).trans w513159) (by rw [natDegree_C]; exact Nat.zero_le _))
  have hyc : ∀ i, |(P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ))).coeff i| ≤ ((2 * C1 : ℕ) : ℤ) := fun i => by
    rw [coeff_sub, coeff_map, coeff_C, coe_evalRingHom, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    push_cast
    split_ifs
    · linarith [hPz i, hQz]
    · rw [abs_zero]; linarith [hPz i, abs_nonneg ((P.coeff i).eval (z₀ : ℤ))]
  obtain ⟨w488775, w652742⟩ : ∃ w488775 : ℕ, w488775 = (c + 1) * (2 * C1) * (B + 1) ^ c := ⟨_, rfl⟩
  have w274547 : 0 < C1 := by rw [w351613]; positivity
  have w322710 : 0 < w488775 := by rw [w652742]; positivity
  have w974173 : ρ.natAbs ≤ w488775 ^ D.n := by
    have t := w833284 w488775 (by exact_mod_cast w322710) fun μ hμ => (w246998 w590547 hyc (w773264 μ hμ)).trans_eq (by rw [w652742]; push_cast; ring)
    have : (ρ.natAbs : ℝ) ≤ (w488775 : ℝ) ^ D.n := by rw [Nat.cast_natAbs]; push_cast; exact t
    exact_mod_cast this
  refine ⟨(q.eval 0 * q.eval (z₀ : ℤ) * ρ).natAbs, Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero w190203 hqz) w401770), ?_, ?_⟩
  · rw [Int.natAbs_mul, Int.natAbs_mul]
    have w583709 : 2 ≤ B + 2 := by omega
    have h1 : (q.eval 0).natAbs ≤ (B + 2) ^ c := by
      have := hqc 0
      rw [coeff_zero_eq_eval_zero] at this
      exact Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact_mod_cast this)
    have h2 : (q.eval (z₀ : ℤ)).natAbs ≤ C1 := Int.ofNat_le.1 (by rw [Int.natCast_natAbs]; exact hQz)
    have w821773 : C1 ≤ (B + 2) ^ e1 := by
      rw [w351613, he1, pow_add, pow_add, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (w257202 _ _) le_rfl) (Nat.pow_le_pow_left (w257202 _ _) _)
    have w259668 : w488775 ≤ (B + 2) ^ e2 := by
      calc w488775 = (c + 1) * (2 * C1) * (B + 1) ^ c := w652742
        _ ≤ (B + 2) ^ (c + 1) * ((B + 2) ^ 1 * (B + 2) ^ e1) * (B + 2) ^ c :=
          Nat.mul_le_mul (Nat.mul_le_mul (w257202 _ _) (Nat.mul_le_mul (by rw [pow_one]; exact w583709) w821773)) (Nat.pow_le_pow_left (by omega) _)
        _ = (B + 2) ^ e2 := by rw [w441559, pow_add, pow_add, pow_add]; ring
    calc _ ≤ (B + 2) ^ c * (B + 2) ^ e1 * ((B + 2) ^ e2) ^ D.n :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans w821773)) (w974173.trans (Nat.pow_le_pow_left w259668 _))
      _ = _ := by rw [pow_add, pow_add, pow_mul]
  · intro l _ N hl hN w238911
    have hp : l.Prime := Fact.out
    have hz : ∀ z : ℤ, (z : ZMod l) = 0 ↔ (l : ℤ) ∣ z := fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z l
    have hl' : ¬ (l : ℤ) ∣ q.eval 0 * q.eval (z₀ : ℤ) * ρ := fun h => hl (Int.natCast_dvd.1 h)
    have w991969 : ((q.eval 0 : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((hz _).1 h) _) _)
    have w360162 : ((q.eval (z₀ : ℤ) : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((hz _).1 h) _) _)
    have w546357 : ((ρ : ℤ) : ZMod l) ≠ 0 := fun h => hl' (dvd_mul_of_dvd_right ((hz _).1 h) _)
    have w321784 : ¬ l ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).1 (Nat.coprime_comm.1 w238911)
    have fN : (N : ZMod l) ≠ 0 := fun h => w321784 ((ZMod.natCast_eq_zero_iff N l).1 h)
    obtain ⟨w, hw⟩ : ∃ w : ℤ, ((q.eval 0 * N * w : ℤ) : ZMod l) = ((z₀ : ℤ) : ZMod l) := by
      refine ⟨((((z₀ : ℤ) : ZMod l) * (((q.eval 0 : ℤ) : ZMod l) * (N : ZMod l))⁻¹ : ZMod l).val : ℤ), ?_⟩
      simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      field_simp
    set φ := Int.castRingHom (ZMod l)
    have hφt : φ (q.eval 0 * N * w) = φ (z₀ : ℤ) := hw
    have hqt : φ (q.eval (q.eval 0 * N * w)) = φ (q.eval (z₀ : ℤ)) := by rw [← eval₂_hom, hφt, eval₂_hom]
    have w250335 : φ (q.eval (q.eval 0 * N * w)) ≠ 0 := hqt ▸ w360162
    have w193604 : q.eval (q.eval 0 * N * w) ≠ 0 := fun h => w250335 (by rw [h, map_zero])
    obtain ⟨w219224, w058584⟩ := sub_dvd_eval_sub (q.eval 0 * N * w) 0 q
    have w396826 : q.eval (q.eval 0 * N * w) = q.eval 0 * (1 + N * w * w219224) := by linear_combination w058584
    have hu0 : (1 + N * w * w219224 : ℤ) ≠ 0 := fun h => w193604 (by rw [w396826, h, mul_zero])
    have ht' : aeval ((q.eval 0 * N * w : ℤ) : ℚ) q ≠ 0 := by rw [w020206]; exact Int.cast_ne_zero.2 w193604
    have n' := (Rat.cast_ne_zero (α := ℂ)).2 ht'
    have w450000 : aeval (0 : ℂ) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) = 1 := by
      rw [(w809962 P q _ 0).1, u.zero (.inl rfl), ← (w809962 P q _ 0).2, inv_mul_cancel₀ n']
    obtain ⟨Is, inv, fix⟩ := v939934 hx H hA w450000 fun μ m ν m' w667311 => by
      have := congrArg (eval ((((q.eval 0 * N * w : ℤ) : ℚ)) : ℂ)) (u.mul μ m ν m' w667311)
      rw [eval_mul, eval_mul, ← (w809962 P q _ 0).2] at this
      rw [(w809962 P q _ _).1, (w809962 P q _ _).1, (w809962 P q _ _).1, mul_mul_mul_comm, ← this]
      field_simp
    set s := aeval (ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ))
    have w513829 : ∀ (A' : w427199 D.n ℤ) (sg : ℂ → ℂ), (∀ μ v, w751243 *ᵥ v = μ • v → A'.map ι *ᵥ v = sg μ • v) →
        (∀ μ ∈ w467740 w751243, -μ ∈ w467740 w751243 → sg μ ∈ w467740 w751243) → ∀ i j, (aeval (A'.map C) P i j).coeff 0 = if i = j then q.eval 0 else 0 := by
      intro A' sg w791086 w376330 i j
      have := Matrix.map_injective (Int.castRingHom ℂ).injective_int (w647299 (M := (((aeval (A'.map C) P).map (·.coeff 0))).map ι)
        (M' := (q.coeff 0 • (1 : w427199 D.n ℤ)).map ι) fun μ m m' v k => (w511571 P 0 (w791086 μ v k)).trans (by
          rw [← RingHom.mapMatrix_apply, map_zsmul, RingHom.map_one, smul_mulVec, one_mulVec, (u.w324956 _ (w376330 μ m m')).1,
            Int.cast_smul_eq_zsmul]))
      have t := congrFun (congrFun this i) j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at t
      rw [t, coeff_zero_eq_eval_zero]; split_ifs <;> simp
    have w979360 := w513829 w849624 id (fun μ v k => k) fun μ m _ => m
    have G2 := w513829 (-w849624) Neg.neg (fun μ v k => by rw [Matrix.map_neg _ (map_neg ι), neg_mulVec, k, neg_smul]) fun μ _ m' => m'
    obtain ⟨H1, w119855⟩ := w277931 _ _ w979360 N w q _ w396826 hu0 w190203
    obtain ⟨H2, w775326⟩ := w277931 _ _ G2 N w q _ w396826 hu0 w190203
    have hs : s = ((1 + N * w * w219224 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • w277309 H1) := by
      rw [← w119855, ← w020206, ← w672347, ← w087246]
    have hs' : aeval (-ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) =
        ((1 + N * w * w219224 : ℤ) : ℚ)⁻¹ • (1 + ((N * w : ℤ) : ℚ) • w277309 H2) := by
      rw [← w775326, ← w020206, ← w672347, w087246, w277309, w277309, Matrix.map_neg _ Int.cast_neg]
    have hs0 : s = (aeval ((q.eval 0 * N * w : ℤ) : ℚ) q)⁻¹ • (aeval (w849624.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) := by
      show aeval (ad D.L ℚ (w684624 a)) _ = _
      rw [w087246]; exact w672347 P q _ w849624
    generalize hu : (1 + N * w * w219224 : ℤ) = u at hs hs' w396826 hu0
    obtain ⟨ε, w316566, hε2⟩ : ∃ ε : ℤ, ((u.natAbs : ℤ)) = ε * u ∧ ε * ε = 1 := by
      rcases Int.natAbs_eq u with h | h
      · exact ⟨1, by linarith, by norm_num⟩
      · exact ⟨-1, by linarith, by norm_num⟩
    have w354415 : ((u.natAbs : ℕ) : ℚ) = ε * u := by
      rw [show ((u.natAbs : ℕ) : ℚ) = ((u.natAbs : ℤ) : ℚ) from (Int.cast_natCast _).symm, w316566, Int.cast_mul]
    have w145165 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.2 hu0
    have hsi : s⁻¹ = aeval (-ad D.L ℚ (w684624 a)) (w156992 P q ((q.eval 0 * N * w : ℤ) : ℚ)) := Matrix.inv_eq_right_inv inv
    refine ⟨s, u.natAbs, (ε * w) • (H1 - w219224 • 1), Is.2.2, fun b hb => fix b ((hT.ker b).1.1 hb), ?_,
      ⟨Int.natAbs_pos.2 hu0, (isUnit_det_of_right_inverse inv).ne_zero, ε • (1 + (N * w) • H1), ε • (1 + (N * w) • H2), ?_, ?_⟩,
      ?_, ?_⟩
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 fun h => w250335 ?_)
        rw [w396826, map_mul, show φ u = 0 from (hz u).2 (Int.natCast_dvd.2 h), mul_zero]
      · show Nat.gcd u.natAbs N = 1
        have h1 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ u := Int.natCast_dvd.2 (Nat.gcd_dvd_left _ _)
        have h2 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ (N : ℤ) := Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
        have h3 : ((Nat.gcd u.natAbs N : ℕ) : ℤ) ∣ 1 := by
          have := dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 w) w219224)
          rwa [show u - ↑N * w * w219224 = 1 by rw [← hu]; ring] at this
        exact Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by simpa using h3))
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, w354415]
      split_ifs <;> push_cast <;> field_simp
    · rw [hsi, hs']
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul, w354415]
      split_ifs <;> push_cast <;> field_simp
    · rw [hs]
      refine Matrix.ext fun i j => ?_
      simp only [w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul, w354415]
      have hu' : (u : ℚ) = 1 + N * w * w219224 := by rw [← hu]; push_cast; ring
      split_ifs <;> push_cast <;> field_simp <;> rw [hu'] <;> ring
    · intro w139685 _
      set w752523 := aeval w849624 (P.map (evalRingHom (z₀ : ℤ)) - C (q.eval (z₀ : ℤ)))
      set w182391 := aeval w849624 (P.map (evalRingHom (q.eval 0 * N * w)) - C (q.eval (q.eval 0 * N * w)))
      set w299855 : w427199 D.n ℚ := 1 - (ρ : ℚ)⁻¹ • w277309 (V * w752523)
      have w450716 : (ρ : ℚ) ≠ 0 := Int.cast_ne_zero.2 w401770
      have w677812 : ∀ A X : w427199 D.n ℤ, w277309 A * w277309 X = w277309 (A * X) := fun A X => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
      have w261986 : w277309 w849624 * w299855 = 0 := by
        have e : w299855 = (ρ : ℚ)⁻¹ • w277309 (ρ • 1 - V * w752523) := Matrix.ext fun i j => by
          simp only [w299855, w277309, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs <;> push_cast <;> field_simp
        rw [e, Matrix.mul_smul, w677812, w571516]
        ext i j; simp [w277309]
      have hcol : ∀ j, ad D.L ℚ (w684624 a) *ᵥ (fun k => w299855 k j) = 0 := fun j => funext fun i => by
        have := congrFun (congrFun w261986 i) j
        rw [w087246]; simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hsP : s * w299855 = w299855 := Matrix.ext fun i j => by
        have := congrFun (fix _ (hcol j)) i
        simpa [Matrix.mul_apply, mulVec, dotProduct] using this
      have hmem : (E.v734540 w299855 : w427199 D.n ℚ_[l]) *ᵥ w139685 ∈ w076561 l 𝔱 := by
        have e : (E.v734540 w299855 : w427199 D.n ℚ_[l]) *ᵥ w139685 = ∑ j, w139685 j • w209888.w827376 (fun k => w299855 k j) := funext fun i => by
          simp [mulVec, dotProduct, E.v734540, w209888.w827376, Finset.sum_apply, mul_comm]
        rw [e]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, (hT.ker _).1.2 (hcol j), rfl⟩)
      have w272961 : w277309 w182391 = (aeval (w849624.map C) P).map (aeval ((q.eval 0 * N * w : ℤ) : ℚ)) -
          ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • 1 := by
        have w791086 := w179757 (evalRingHom (q.eval 0 * N * w)) (w849624.map C) P
        rw [show (w849624.map C).map (evalRingHom (q.eval 0 * N * w)) = w849624 from Matrix.ext fun i j => by simp] at w791086
        ext i j
        simp only [w182391, map_sub, aeval_C, ← w791086, Algebra.algebraMap_eq_smul_one, w277309, Matrix.map_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, w020206, smul_eq_mul, coe_evalRingHom]
        push_cast; split_ifs <;> simp
      have w641307 : ((q.eval (q.eval 0 * N * w) : ℤ) : ℚ) • (s - 1) = w277309 w182391 := by
        rw [w272961, hs0, w020206, smul_sub, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 w193604), one_smul]
      have hS := w355488 (l := l) w641307
      rw [w624871] at hS
      have w158248 : ((ρ : ℤ) : ℚ) • (1 - w299855) = w277309 (V * w752523) := by
        simp only [w299855, sub_sub_cancel, smul_smul, mul_inv_cancel₀ w450716, one_smul]
      have hP := w355488 (l := l) w158248
      rw [w624871] at hP
      have hK : V * w182391 * (V * w752523) = (ρ • 1 + V * (w182391 - w752523)) * (V * w752523) := by
        calc V * w182391 * (V * w752523) = V * w752523 * (V * w752523) + V * (w182391 - w752523) * (V * w752523) := by noncomm_ring
          _ = _ := by rw [w432643, add_mul, smul_mul, one_mul]
      have w435328 : w182391.map φ = w752523.map φ := by
        simp only [w182391, w752523]
        rw [w179757, w179757, w790081, w790081, hφt]
      have w691230 : φ.mapMatrix (ρ • 1 + V * (w182391 - w752523)) = φ ρ • (1 : w427199 D.n (ZMod l)) := by
        rw [map_add, map_mul, map_sub, RingHom.mapMatrix_apply φ w182391, RingHom.mapMatrix_apply φ w752523, w435328, sub_self, mul_zero, add_zero]
        ext i j
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      have w557112 : ¬ (l : ℤ) ∣ (ρ • 1 + V * (w182391 - w752523)).det := fun hd => by
        have e := (hz _).2 hd
        rw [← eq_intCast φ, RingHom.map_det, w691230, det_smul, det_one, mul_one, Fintype.card_fin] at e
        exact pow_ne_zero _ w546357 e
      have hSP : (E.v734540 s : w427199 D.n ℚ_[l]) * E.v734540 w299855 = E.v734540 w299855 :=
        (Matrix.map_mul (f := Rat.castHom ℚ_[l])).symm.trans (congrArg (·.map (Rat.castHom ℚ_[l])) hsP)
      refine ⟨E.v734540 w299855 *ᵥ w139685, ⟨Submodule.mem_top, hmem⟩, ?_⟩
      rw [pow_zero, one_mul]
      exact w536662 _ _ _ V w182391 (V * w752523) _ ρ w193604 w401770 hS hP hK w557112 hSP w139685
end

end w581521.w248003
