import P.M52665

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w117227
open Matrix MvPolynomial Filter Topology w581521.H
open w810138.F (w340002 v343061)
open w228282 (w978083)
open w228282.w642562 (w958879 w909225)
open Module (finrank)
variable (h0 : w228282.w642562.v019152) {k : w870640} [NumberField k]
theorem w539130 (k : w870640) [NumberField k] : 0 ≤ w909225 k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
include h0
theorem w605458 {κ : Type} [Fintype κ] {w : κ → k} (n : w ≠ 0) : w958879 (fun i => (w i : ℂ)) * finrank ℚ k = Height.logHeight w := by
  have d : (finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [((h0.1 κ fun i => (w i : ℂ)).1 (Height.logHeight w / finrank ℚ k)
    ⟨k, ‹_›, w, 1, one_ne_zero, n, fun i => (one_mul _).symm, (div_mul_cancel₀ _ d).symm⟩).1, div_mul_cancel₀ _ d]
theorem w161048 {κ : Type} [Fintype κ] {w : κ → k} {c : κ} (e : w c = 1) (b : κ) :
    Height.logHeight₁ (w b) / finrank ℚ k ≤ w958879 fun i => (w i : ℂ) := by
  have d : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  rw [div_le_iff₀ d, w605458 h0 (fun z => one_ne_zero (e.symm.trans (congrFun z c))), Height.logHeight₁_eq_logHeight, ← e]
  exact le_of_eq_of_le (congrArg _ (funext fun i => by fin_cases i <;> rfl)) (Height.logHeight_comp_le ![b, c] w)
theorem v790030 (w207706 : w230523.w931733) {D : w063846} {C : D.v410370} {y : w295602 D.n ℝ} (h : C.w231743 k y) {c₁ : Fin (C.r 3)} (n : C.θ 3 y c₁ ≠ 0) {η : ℝ}
    (w512593 : 0 ≤ η) (b : w958879 (v343061 (C.θ 3) c₁ y) * finrank ℚ k ≤ η) : C.v489348 k y η := by
  obtain ⟨w, hw⟩ : ∃ w : Fin (C.r 3) → k, v343061 (C.θ 3) c₁ y = fun i => (w i : ℂ) := ⟨fun i => ⟨_, h.2.2.2 i c₁⟩, rfl⟩
  have w579066 : w ≠ 0 := fun z => div_ne_zero n n ((congrFun hw c₁).trans (by rw [z]; rfl))
  obtain ⟨s, s0, hs⟩ := w207706 k _ w w579066
  rw [hw, w605458 h0 w579066] at b
  refine ⟨w512593, s / C.θ 3 y c₁, div_ne_zero (fun z => s0 (Subtype.ext z)) n, fun i => ?_⟩
  have e : s / C.θ 3 y c₁ * C.θ 3 y i = algebraMap k ℂ (s * w i) := by
    rw [map_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact congrArg _ (congrFun hw i)
  rw [e]
  exact ⟨(s * w i).2, map_isIntegral_int _ (hs i).1, fun σ => ((hs i).2 (σ.toRingHom.comp (algebraMap k ℂ))).trans (Real.exp_le_exp.2 b)⟩

end w581521.Z.w117227
