import P.M89961
import P.M22378

noncomputable section
namespace w439130.w660845
open Polynomial w357961.w560388.w846893
open D (w101995 w991243 w184290 w933866 w074208 w647319 w267009 w642895)

namespace w271448

section w665400
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w320936 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) (i : ℕ) :
    w647319 K (w944057 p K a N G i) = (w439441 p K a N G m0 0).coeff i := by
  have h : w647319 K (w944057 p K a N G i) = (WittVector.map (w647319 K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) (w857822 a N G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (w647319 K).toRingHom ∘ w991243 p K = w317477 p w184290 K ∘ w642895 :=
    funext fun j => D.w607803 j
  rw [h, MvPolynomial.eval₂_comp_left, D.w141649, hu, w439441, ← MvPolynomial.eval₂_rename]
  rfl

theorem w845140 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K) :
    (w439441 p K a N G m0 1).coeff 0 = MvPolynomial.C (w933866 m0) -
      (MvPolynomial.X (w074208 3 0) * MvPolynomial.X (w074208 0 0) + MvPolynomial.X (w074208 4 0) * MvPolynomial.X (w074208 2 0)) := by
  have hc : ∀ x : WittVector p (v129527 K w184290), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : w687699 a N G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [w439441, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

theorem w614239 (a N : ℕ) (G : (WittVector p K)[X][X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (w687699 a N G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (w267009 ζ) (w944057 p K a N G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (w267009 ζ))).comp (WittVector.map (MvPolynomial.C : K →+* w101995 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (w267009 ζ) (w944057 p K a N G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (w267009 ζ)) (w991243 p K j)) (w857822 a N G)).coeff i := by
    rw [w944057, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ w642895) (w857822 a N G) = 0 := by
    rw [← MvPolynomial.eval_rename]
    exact hζ
  have w694113 := D.w557090 2 (w857822 a N G)
    (fun j => WittVector.map (MvPolynomial.eval (w267009 ζ)) (w991243 p K j)) (ζ ∘ w642895) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [D.w991243, w267009]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, w694113, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end w665400

theorem w399108 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ) (w : Fin 3 × Fin 2 → ℕ) (c : ℝ)
    (hω : ∀ v : Fin 3 × Fin 2, ω (w642895 v.1) * w269440 p (w074208 (w642895 v.1) v.2) ≤ (w v : ℝ) / c)
    {e : ℕ} {P : w101995 K} (hP : P.IsWeightedHomogeneous w e) :
    w647319 K P ∈ w271546 p w184290 K ω ((e : ℝ) / c) := by
  rw [w271546, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => w074208 (w642895 v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, v957260, D.w509001, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem w859229 (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (hN : (N : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a N (w642895 v.1) * w269440 p (w074208 (w642895 v.1) v.2) = (w499190 (w831172 a N) p v : ℝ) / (p * (2 * N)) := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, w831172, w499190, w642895, w074208, w269440] <;> (try field_simp) <;> (try ring_nf) <;> (try simp)

theorem w443778 (a N p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (hN : 1 ≤ N) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (w642895 v.1) * w269440 p (w074208 (w642895 v.1) v.2) ≤ (w499190 (w831172 a N) p v : ℝ) / p := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < p := lt_of_le_of_ne (Nat.cast_nonneg p) (Ne.symm hp)
  have h0 : ∀ l, w269440 p (w074208 l 0) = 1 / p := fun l => by
    simp only [w269440, w074208, D.w184290, Fin.val_zero, zero_add, pow_one]; field_simp
  have h1 : ∀ l, w269440 p (w074208 l 1) = 1 := fun l => by
    simp only [w269440, w074208, D.w184290, Fin.val_one]; field_simp
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [w831172, w499190, w642895, h0, h1] <;>
    first | done | (rw [div_le_div_iff_of_pos_right hpos]; nlinarith) | nlinarith |
      (rw [le_div_iff₀ hpos]; nlinarith) | (rw [w516492 hpos]; nlinarith) |
      (field_simp; nlinarith)

end w271448

open w271448 in
theorem w137354 : w271448 := by
  intro p _ K _ a N G m0 ζ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  refine ⟨fun i _ => w320936 a N G m0 i, w845140 a N G m0, D.w878043 ζ,
    fun h i hi => w614239 a N G m0 ζ h i hi, fun ha hN e P hP => ⟨?_, ?_⟩, D.w514689⟩
  · have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact w399108 _ _ _ (fun      v => (w859229 a N p hp hN' v).le) hP
  · exact w399108 _ _ _ (w443778 a N p hp ha hN) hP

end w439130.w660845
