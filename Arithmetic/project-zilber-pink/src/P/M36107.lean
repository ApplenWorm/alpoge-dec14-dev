import P.M98147
import P.M95991

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 800000
noncomputable section
namespace w399838.w276988.w854751
open w581521 w581521.L w581521.N.w931005 Matrix K Complex Filter Topology
open w810138 (w163463)
variable {D : w063846} {R m : ℕ} {y : w295602 D.n ℝ} {G : Fin m → w427199 D.n ℤ}
variable (s : w224615 D R)
include s
theorem v960740 {r : ℕ} (l : r ≤ R) (h : v071449 D r (R, y)) : ∃ a : D.w498032, w779472 (A 60 R) a ∧ y ∈ a.set := by
  obtain ⟨m, G, ⟨-, w, w504903, ⟨G₀, w586492⟩, g⟩, x, σ, t, a, b, c, d⟩ := h
  obtain ⟨π, p1, p2, w042049⟩ := w466165 s w504903 ⟨fun i j => (w586492.1 i j).trans (Nat.cast_le.2 l), w586492.2⟩
  obtain ⟨x₀, m0, -, E, T⟩ := w504903
  have w669257 : (0 : ℝ) < R := Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = R * (D.n + 1) := ⟨_, rfl⟩
  have w828684 : 0 < Q := hQ ▸ by positivity
  choose p γ w087246 w105579 using fun j => w623496 (Q • σ j)
  obtain ⟨N, hN⟩ : ∃ N : Fin m × Fin D.n × Bool → w295602 D.n ℤ, N = fun k => G k.1 *ᵥ p k.1 k.2 := ⟨_, rfl⟩
  have n1 : ∀ k, w729349 (w684624 (N k)) = w163463 (G k.1) *ᵥ fun i => (p k.1 k.2 i : ℝ) := fun k => funext fun i => by
    simp [hN, w729349, w684624, w163463, mulVec, dotProduct]
  have w570428 : ∀ k, w729349 (w684624 (N k)) ∈ w581521.N.A.ev w 2 := fun k => let ⟨_, u, v⟩ := g k.1; u ((v.2 _).2 ⟨_, (n1 k).symm⟩)
  obtain ⟨m', e, t', li, t0, z⟩ := w834409 (fun k => w729349 (w684624 (N k))) _ (⇑(Fintype.equivFin _).symm)
    ((fun k => t k.1 * Q⁻¹ * γ k.1 k.2) ∘ (Fintype.equivFin _).symm) fun j => mul_nonneg (mul_nonneg (b _).1 (inv_pos.2 w828684).le) (w087246 _ _).1
  have w113447 : ∀ u : Fin m' → ℝ, (∀ j, 0 ≤ u j) → w161820 D R (∑ j, u j • w729349 (w684624 (N (e j)))) := fun u u0 => by
    classical
    refine (congrArg (w161820 D R) ?_).mp (d (fun k => (∑ j, if e j = k then u j else 0) * Q) (fun k => Q⁻¹ • fun i => (p k.1 k.2 i : ℝ)) fun k =>
      ⟨mul_nonneg (Finset.sum_nonneg fun j _ => ite_nonneg (u0 j) le_rfl) w828684.le, fun i => ?_⟩)
    · simp only [mulVec_smul, n1, smul_smul, mul_inv_cancel_right₀ w828684.ne', Finset.sum_smul]
      rw [Finset.sum_comm]
      simp
    · show |(R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i)| ≤ 1
      rw [show (R : ℝ) * (Q⁻¹ * p k.1 k.2 i - σ k.1 i) = (p k.1 k.2 i - Q * σ k.1 i) / (D.n + 1) by rw [hQ]; field_simp, abs_div,
        abs_of_pos (a := (D.n + 1 : ℝ)) (by positivity)]
      exact div_le_one_of_le₀ ((w087246 k.1 k.2).2 i) (by positivity)
  have cp : IsCompact (w865836 D R) ∧ w865836 D R ⊆ D.X := ⟨(isCompact_closedBall (0 : w295602 D.n ℝ) R).of_isClosed_subset
    ((w062206 D.mem).2.inter (isClosed_le continuous_norm continuous_const)) fun _ k => mem_closedBall_zero_iff.2 k.2, fun _ => And.left⟩
  have w074350 := fun j => w570428 (e j)
  refine ⟨⟨m', fun j => N (e j), _, cp, Fintype.linearIndependent_iff.2 fun u k j => Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 li
    (fun j => u j) (funext fun i => by simpa [w729349, w684624] using congrArg (Int.cast : ℤ → ℝ) (congrFun k i)) j), w493466 w530703 m0 T w074350,
    pos' w530703 m0 T w074350 w113447 w581521.N.w303720.w638194, w612395 w530703 m0 T w074350 w113447 w337615 w581521.N.w303720.w569409 cp⟩, ⟨fun j i => ?_, ⟨R, w693945.v381367 le_rfl, rfl⟩,
      π, p1, fun j => p2 _ (w074350 j), w042049⟩, t', t0, x, a, ?_⟩
  · have : w387423 (w975141 s.1) D 0 := ⟨s⟩
    have k : ∀ j i, |p (e j).1 (e j).2 i| ≤ ((R * (D.n + 1) * R + (D.n + 1) : ℕ) : ℤ) := fun j i => Int.cast_le (R := ℝ).1 (by
      have := (abs_sub_abs_le_abs_sub _ _).trans ((w087246 (e j).1 (e j).2).2 i)
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos w828684] at this
      push_cast
      rw [← hQ]
      linarith [mul_le_mul_of_nonneg_left (show _ ≤ (R : ℝ) from (b (e j).1).2 i) w828684.le])
    refine le_trans ?_ (Nat.cast_le.2 (o097893 (w975141 s.1) (D.n * (R * (R * (D.n + 1) * R + (D.n + 1)))) 60))
    obtain ⟨_, -, v, -⟩ := g (e j).1
    show |N (e j) i| ≤ _
    rw [hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun u _ => (abs_mul _ _).trans_le
      (mul_le_mul ((v i u).trans (Nat.cast_le.2 l)) (k j u) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by
        rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul]))
  · show D.w062698 (∑ j, (I * t' j) • fun i => (N (e j) i : ℂ)) x y
    rw [w174531 fun j => N (e j)]
    refine (congrArg (fun Y => D.w062698 (I • v337716 Y) x y) (z.symm.trans ((Equiv.sum_comp (Fintype.equivFin _).symm
      fun k : Fin m × Fin D.n × Bool => (t k.1 * Q⁻¹ * γ k.1 k.2) • w729349 (w684624 (N k))).trans ?_))).mpr c
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← inv_smul_smul₀ w828684.ne' (σ j), w105579 j]
    simp only [n1, mulVec_smul, mulVec_sum, Finset.smul_sum, mul_smul]
omit s
theorem w187064 {F : ℕ → ℕ} (g : w265480 F) : w033859 (w733626 F) := fun D R b s l y ⟨P, p, r⟩ => by
  have := v783589.w175094.w975141 s.1
  have : w387423 (w975141 s.1) D 0 := ⟨s⟩
  have : ∀ i j, w219439 (w975141 s.1) (P.1 i j).natAbs 0 := fun i j => .v146156 (p i j).1
  have : w219439 (w975141 s.1) (A 120 (A 47 R)) 167 := ⟨w693945.w400815.le⟩
  have := (w673381.v376620 (s := w975141 s.1) (w091435 (w899648 s (w693945.v381367 (j := 47) le_rfl)))).comp
  have c0 : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) s.1))
  have hc : K.w779472 ℝ (w975141 s.1) (1 / R : ℝ) 9 := ⟨K.v015092 (w975141 s.1) 9⟩
  generalize (1 / R : ℝ) = c at r c0 hc
  have d : w580425 (A 170 R) fun ρ : ℝ => ∀ y, D.v035323 P c y → v071449 D (A 47 R) (ρ, y) := by
    unfold w063846.v035323 w810138.w654877 Matrix.IsSymm
    exact w946645 (w975141 s.1) 170
  exact (v960740 (w899648 s (w693945.v381367 le_rfl)) (w693945.w743159 (by decide)) (w765904 (w693945.w641148 s.1) d (v738330 s p c0) (b := A 171 R) w693945.w400815.le le_rfl y r)).imp
    fun a k => ⟨w026055 k.1 (w693945.w400815.le.trans ((w283641 g R (i := 0) (k := 26)).trans (w298627 g l))), k.2⟩

end w399838.w276988.w854751
