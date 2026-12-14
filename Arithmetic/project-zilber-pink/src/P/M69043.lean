import P.M98294

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix Metric Polynomial w581521.L
open w581521.w692049 (w277309 w962158)
open w581521.w926680 (w871141)
variable {D : w063846} {V : w508236 D.n} {y : w295602 D.n ℝ}

def w321856 {n : ℕ} (G : w427199 n ℤ[X]) (q : ℤ[X]) (s : ℂ) : w427199 n ℂ := (aeval s q)⁻¹ • G.map (aeval s)
variable (V y) in
def w392597 (N : ℝ) (M : w427199 D.n ℂ) : Prop := ∃ (α : w427199 D.n ℚ) (N' : ℕ), (N' : ℝ) ≤ N ∧ w833697 D N' α ∧ w871141 α = M ∧ ∀ x, x - y ∈ w398963 V → w343542 α *ᵥ x - y ∈ w398963 V
section
variable {a : w295602 D.n ℤ} {Y μ : ℕ} {G : w427199 D.n ℤ[X]} {q : ℤ[X]} {T : ℝ} (h : w656009 D a Y G q μ) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem w197635 {m : ℕ} (l : Fin m) : w889322 (4 * T)⁻¹ (2 * T) (fun z : Fin m → ℂ => w321856 G q (z l)) 1
    fun w => (w l * μ) • ad D.L ℂ fun i => (a i : ℂ) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  have hG := fun i j => h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have lo := fun (z : Fin m → ℂ) (hz : z ∈ ball (0 : Fin m → ℂ) (4 * T)⁻¹) =>
    w378319 hq hT h.sz.2.1 ((norm_le_pi_norm z l).trans_lt (mem_ball_zero_iff.1 hz))
  have e : ∀ s i j, w321856 G q s i j = (aeval s q)⁻¹ * aeval s (G i j) := fun _ _ _ => rfl
  have q0 : (q.coeff 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 ((coeff_zero_eq_eval_zero q).trans_ne h.sz.2.1)
  have o : ∀ i j, (((1 : w427199 D.n ℤ) i j : ℤ) : ℂ) = (1 : w427199 D.n ℂ) i j := fun i j => by simp [one_apply]
  have w271445 : ∀ i j, ((G i j).coeff 0 : ℂ) = q.coeff 0 * (1 : w427199 D.n ℂ) i j := fun i j => by
    rw [← o, ← Int.cast_mul]; exact congrArg _ (congrFun₂ h.w324956.1 i j)
  have w630743 : ∀ i j, ((G i j).coeff 1 : ℂ) = q.coeff 1 * (1 : w427199 D.n ℂ) i j + μ * q.coeff 0 * (ad D.L ℤ a i j : ℂ) := fun i j => by
    rw [← o]; exact_mod_cast (congrFun₂ h.w324956.2 i j : (G i j).coeff 1 = q.coeff 1 * (1 : w427199 D.n ℤ) i j + μ * q.coeff 0 * ad D.L ℤ a i j)
  have w744651 : 0 ≤ T := (sq_nonneg _).trans hT
  refine ⟨fun i j z hz => ?_, ⟨by positivity, fun z hz i j => ?_⟩, Matrix.ext fun i j => ?_, fun w i j => ?_⟩
  · have d : DifferentiableAt ℂ (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (z l) :=
      (((q.hasDerivAt_aeval (z l)).fun_inv (norm_pos_iff.1 (one_half_pos.trans_le (lo z hz).2))).fun_mul
        ((G i j).hasDerivAt_aeval (z l))).differentiableAt
    exact (DifferentiableAt.comp (f := fun z : Fin m → ℂ => z l) z d (differentiableAt_pi.1 differentiableAt_id l)).differentiableWithinAt
  · rw [e, norm_mul, norm_inv]
    exact mul_le_mul ((inv_anti₀ one_half_pos (lo z hz).2).trans_eq (by norm_num)) (w195577 (hG i j) hT (lo z hz).1) (norm_nonneg _) zero_le_two
  · rw [e, Pi.zero_apply, v604374, v604374, w271445, inv_mul_cancel_left₀ q0]
  have d : HasDerivAt (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (μ * (ad D.L ℤ a i j : ℂ)) 0 :=
    (((v799560 q).fun_inv ((v604374 q).trans_ne q0)).fun_mul (v799560 (G i j))).congr_deriv (by
      simp only [v604374, w271445, w630743]
      field_simp
      ring)
  refine (d.comp_of_eq 0 (hasDerivAt_mul_const (w l)) (zero_mul _).symm).congr_deriv ?_
  rw [w964983.Y.w902578]
  show _ = w l * μ * (ad D.L ℤ a i j : ℂ)
  ring
theorem w762266 (o : D.w496948 V y) (ha : w684624 a ∈ V) (ν : ℕ) {Q : ℕ} (w828684 : 0 < Q) (hz : ‖(ν : ℂ) / Q‖ < (4 * T)⁻¹) :
    w392597 V y ((Q ^ Y * T) ^ 2) (w321856 G q (ν / Q)) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  obtain ⟨w617143, lo⟩ := w378319 hq hT h.sz.2.1 hz
  have up := w195577 hq hT w617143
  have c : (ν : ℂ) / Q = (((ν : ℚ) / Q : ℚ) : ℂ) := by simp
  rw [c, ← w667911] at lo up
  have n0 : aeval ((ν : ℚ) / Q) q ≠ 0 := fun z => by rw [z, Rat.cast_zero, norm_zero] at lo; exact lo.not_gt one_half_pos
  obtain ⟨iso, ad, fx⟩ := h.aut _ n0
  obtain ⟨k, hk⟩ := w860943 hq.1 ν w828684
  choose A hA using fun i j => w860943 (h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)).1 ν w828684
  have w450000 : k ≠ 0 := Int.cast_ne_zero.1 (hk.trans_ne (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 w828684.ne')) n0))
  refine ⟨_, k.natAbs ^ 2, ?_, ⟨iso.2.2, ?_, pow_pos (Int.natAbs_pos.2 w450000) 2, of fun i j => k * A i j, Matrix.ext fun i j => ?_⟩,
    Matrix.ext fun i j => ?_, fun x hx => v959090 o ha ad fx hx⟩
  · rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← Rat.cast_intCast, hk, Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow,
      Rat.cast_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left up (by positivity)
  · refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2 ?_))).ne_zero
    exact (Fintype.card_fin _).trans (iso.1.symm.trans (rank_eq_finrank_span_cols _))
  · show ((k * A i j : ℤ) : ℚ) = ((k.natAbs ^ 2 : ℕ) : ℚ) * ((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j))
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_mul, hA, hk]
    field_simp
  · show (((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j) : ℚ) : ℂ) = _
    rw [Rat.cast_mul, Rat.cast_inv, w667911, w667911, ← c]
    rfl
end
theorem w265711 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {δ K : ℝ} {F A : ι → E → w427199 D.n ℂ} (h : ∀ l, w889322 δ K (F l) 1 (A l))
    (s : Finset ι) : ∃ H, w889322 δ ((D.n * K) ^ s.card) H 1 (fun w => ∑ l ∈ s, A l w) ∧
      ∀ z N, (∀ l, w392597 V y N (F l z)) → w392597 V y (N ^ s.card) (H z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, .const (by simp) fun i j => by rw [one_apply]; split_ifs <;> simp, fun _ _ _ => ⟨1, 1, by simp,
      ⟨⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y hy => ?_⟩, det_one.trans_ne one_ne_zero, one_pos, 1, ?_⟩,
        Matrix.map_one _ Rat.cast_zero Rat.cast_one, fun x hx => by rwa [w261683, one_mulVec]⟩⟩
    · show w343542 1 *ᵥ y ∈ D.X
      rwa [w261683, one_mulVec]
    · rw [Nat.cast_one, one_smul]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  | insert l s n ih =>
    obtain ⟨H, a, b⟩ := ih
    refine ⟨fun z => F l z * H z, ?_, fun z N r => ?_⟩
    · simpa only [mul_one, one_mul, Finset.sum_insert n, Finset.card_insert_of_notMem n, pow_succ'] using (h l).mul a
    obtain ⟨α, N₁, a1, a2, a3, w560602⟩ := r l
    obtain ⟨β, N₂, w747348, w583709, w462446, w810668⟩ := b z N r
    refine ⟨α * β, N₁ * N₂, ?_, a2.mul w583709, by rw [w709852, a3, w462446], fun x hx => by rw [w932100, ← mulVec_mulVec]; exact w560602 _ (w810668 x hx)⟩
    rw [Finset.card_insert_of_notMem n, pow_succ', Nat.cast_mul]
    exact mul_le_mul a1 w747348 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans a1)

end w581521.w209888.w417231
