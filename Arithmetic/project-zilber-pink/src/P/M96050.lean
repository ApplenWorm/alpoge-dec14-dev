import P.M47199
import P.M38144

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial w581521.L
open Lie (w059037 v298013)
open NormedSpace (exp)
open w581521.w964983.G Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P P' : Matrix ι ι ℂ}
def v463679 (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => v918804 (update (fun _ => 1) l x), fun x y => by ext; simp only [w375566, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [w375566, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg v918804 (update_eq_self l _)).trans w567117) fun x y => .symm ((w553196 _ _).trans (congrArg v918804 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem w510786 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (v463679 l x) (v463679 l' y) :=
  (w553196 _ _).trans (.trans (congrArg v918804 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (w553196 _ _).symm)
theorem w781551 (x y : Matrix ι ι ℂ) : w387857 κ (x * y - y * x) = w387857 κ x * w387857 κ y - w387857 κ y * w387857 κ x := by
  change ∑ l, v463679 l _ = (∑ l, v463679 l x) * (∑ l, v463679 l y) - (∑ l, v463679 l y) * ∑ l, v463679 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, v463679 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (w510786 h.symm x y),
    map_sub, map_mul, map_mul]
theorem w344475 (x : Matrix ι ι ℂ) : exp (w387857 κ x) = w687699 κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, v463679 l x) = v918804 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false]; exact w567117.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => w510786 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (v463679 l x) = v463679 l (exp x) from (NormedSpace.map_exp (v463679 (ι := ι) l) (v463679 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (w553196 _ _).trans (congrArg v918804 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg v918804 (funext fun l => if_pos (Finset.mem_univ l)))
theorem w160188 (a : κ → ι → ℂ) : (v918804 fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [v918804, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
theorem w968760 (a : ι → ℂ) : w687699 κ (P * diagonal a * P') = w687699 κ P * diagonal (fun I => ∏ l, a (I l)) * w687699 κ P' := by
  rw [w557286, w557286, ← w160188 fun _ => a]; rfl
variable (u : P' * P = 1)
include u
theorem w351387 : w687699 κ P' * w687699 κ P = 1 := by rw [← w557286, u, w567117]
theorem w918024 (a : ι → ℂ) : w387857 κ (P * diagonal a * P') = w687699 κ P * diagonal (fun I => ∑ l, a (I l)) * w687699 κ P' := by
  rw [← mul_one (w387857 κ _), ← w351387 (mul_eq_one_comm.1 u), ← mul_assoc, ← w236454 (x := diagonal a) (by rw [mul_assoc, u, mul_one])]
  congr 2
  refine (Finset.sum_congr rfl fun l _ => (congrArg v918804 (funext fun j => ?_)).trans (w160188 (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℂ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
end

variable {D : w063846} {x : w295602 D.n ℂ}
theorem w437150 (a : w792351 D.L x) : ((v132842 (ad D.L ℂ x)).rank : ℂ) = 2⁻¹ * (ad D.L ℂ x ^ 2).trace := by
  have u := (w084195 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (w825663 D.L ℂ)⁻¹).trace) (w003932 (L := D.L) x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, neg_mul, trace_neg, trace_transpose, trace_mul_cycle (w825663 D.L ℂ), nonsing_inv_mul _ u,
    one_mul, self_eq_neg] at this
  rw [← w667834 (w078241 a), v132842, trace_smul, trace_add, this, add_zero, smul_eq_mul]

theorem rep : w007165 := fun D μ a => by
  obtain ⟨G₀, S₀, f1, f2⟩ := v236714 (w078241 a)
  generalize hk : (v132842 (ad D.L ℂ μ)).rank = k at G₀ S₀ f1 f2
  obtain ⟨d, B, B', w747348, w583709, w462446⟩ := v072991 (Submodule.span ℂ {w | ∃ x, ∃ G : Matrix (Fin k) (Fin D.n) ℂ, w773707 (w059037 D.L ℂ) μ x ∧
    G * ad D.L ℂ x = G ∧ w = w399324 G})
  have st : ∀ g ∈ w300119 D.L, B * w687699 (Fin k) g * B' * B = B * w687699 (Fin k) g := fun g m => ext_iff_vecMul.2 fun w => by
    obtain ⟨-, ⟨g', m', e⟩, -⟩ := w857745 m
    rw [Matrix.mul_assoc, ← vecMul_vecMul w, ← vecMul_vecMul w]
    refine w462446 _ ((Submodule.mem_comap (f := (w687699 (Fin k) g).vecMulLinear)).1 (Submodule.span_le.2 ?_ (w583709 w)))
    rintro _ ⟨x, G, c, f, rfl⟩
    exact Submodule.subset_span ⟨_, G * g, c.trans ((w857745 m').2.2 x (w403913 c a).1), by
      rw [(w857745 m').1.w819044 (mul_eq_one_comm.1 e), ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, e, Matrix.mul_one, f],
      w844873 G g⟩
  have sd : ∀ y, B * w387857 (Fin k) (ad D.L ℂ y) * B' * B = B * w387857 (Fin k) (ad D.L ℂ y) := fun y => by
    have := w604291 (G := B) (A := w387857 (Fin k) (ad D.L ℂ y)) (B := B' * B - 1) fun t => by
      rw [← map_smul, w344475, ← w758509, Matrix.mul_sub, ← Matrix.mul_assoc, st _ (w564968 _), Matrix.mul_one, sub_self]
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
  have cn : ∀ {M : w427199 d ℂ} {M' : Matrix (Fin k → Fin D.n) (Fin k → Fin D.n) ℂ}, M * B = B * M' → M = B * M' * B' :=
    fun e => by rw [← e, Matrix.mul_assoc, w747348, mul_one]
  obtain ⟨R, r⟩ : ∃ R : w427199 d (w245920.w704041 D.n ℂ), ∀ g, R.map (w382967 · g) = B * w687699 (Fin k) g * B' :=
    ⟨B.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)) * w687699 (Fin k) (of fun i j => .X (i, j) : w427199 D.n (w245920.w704041 D.n ℂ)) *
      B'.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)), fun g => by
      refine (Matrix.map_mul (f := MvPolynomial.eval _)).trans ?_
      rw [Matrix.map_mul, w433610]
      congr 3 <;> ext <;> simp⟩
  obtain ⟨w214359, r'⟩ : ∃ w214359 : w295602 D.n ℂ →ₗ[ℂ] w427199 d ℂ, ∀ y, w214359 y = B * w387857 (Fin k) (ad D.L ℂ y) * B' :=
    ⟨⟨⟨fun y => B * w387857 (Fin k) (ad D.L ℂ y) * B', fun y z => by rw [w512220, map_add, Matrix.mul_add, Matrix.add_mul]⟩, fun c y => by
      simp only [w758509, map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl⟩, fun _ => rfl⟩
  refine ⟨k, d, R, w214359, fun g m h => ?_, fun y z => ?_, fun y => ?_, fun P P' b c q h u m e w => ?_, spec.2 ?_, fun y c t s => ?_⟩
  · simp only [r, ← Matrix.mul_assoc, st g m, w557286]
  · simp only [r', ← Matrix.mul_assoc, sd, w059037, w343292, w781551, Matrix.mul_sub, Matrix.sub_mul]
  · rw [r, r', cn (w993479 (sd y)), w344475]
  · rw [r, r', cn (w163230 (st _ m) q), e, w968760, w192080 (w351387 u), w918024 u, funext w]
  · have g : G₀ * v132842 (ad D.L ℂ μ) = G₀ := by rw [← f2, ← Matrix.mul_assoc, f1, Matrix.one_mul]
    have e : G₀ * ad D.L ℂ μ = (1 : w427199 k ℂ) * G₀ := by rw [Matrix.one_mul, ← g, Matrix.mul_assoc, w335788 a]
    have m := w462446 (w399324 G₀) (Submodule.subset_span ⟨μ, G₀, .refl, e.trans G₀.one_mul, rfl⟩)
    refine ⟨w399324 G₀ ᵥ* B', fun z => ?_, ?_⟩
    · have := w726725 G₀ (fun _ => S₀) id
      rw [← m, ← vecMul_vecMul, z, zero_vecMul,    zero_vecMul, f1] at this
      exact zero_ne_one (this.trans det_one)
    rw [r', ← vecMul_vecMul, ← vecMul_vecMul,      vecMul_vecMul _ B', m, w029297 e, smul_vecMul, trace_one, Fintype.card_fin]
  obtain ⟨w, w579066, w247127⟩ := spec.1 s
  obtain ⟨P, P', v, u, e, v1⟩ := w894521 c
  obtain ⟨I, i⟩ := ne_iff.1 (show w ᵥ* B ᵥ* w687699 (Fin k) P ≠ 0 from fun z => w579066 (by
    rw [← vecMul_one w, ← w747348, ← Matrix.mul_one B, ← w351387 (mul_eq_one_comm.1 u), ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, z,
      zero_vecMul, zero_vecMul]))
  have w456038 := congrFun (congrArg (· ᵥ* B ᵥ* w687699 (Fin k) P) w247127) I
  have w450000 : ∀ (z f : _ → ℂ), (z ᵥ* (w687699 (Fin k) P * diagonal f * w687699 (Fin k) P') ᵥ* w687699 (Fin k) P) I = (z ᵥ* w687699 (Fin k) P) I * f I := fun z f => by
    rw [vecMul_vecMul, mul_assoc, w351387 u, mul_one, ← vecMul_vecMul, vecMul_diagonal]
  beta_reduce at w456038
  rw [vecMul_vecMul w, r', sd, e, w918024 u, ← vecMul_vecMul w, w450000, smul_vecMul, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_comm,
    mul_left_inj' i] at w456038
  have w475049 := (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun l => v (I l)) (g := fun _ => 1) fun l _ => by have := v1 (I l); omega).1
    (Int.cast_injective (α := ℂ) (by simpa using w456038))
  obtain ⟨_, ⟨x, G, c', f, rfl⟩, z⟩ := Set.not_subset.1 (mt (Submodule.span_le (p := LinearMap.ker
    (w687699 (Fin k) (v132842 (ad D.L ℂ y))).vecMulLinear)).2 fun l => i (by
      have := w450000 (w ᵥ* B) fun J => ∏ l, ((2 : ℂ)⁻¹ • ((fun i => (v i : ℂ)) ^ 2 + fun i => (v i : ℂ))) (J l)
      rw [← w968760, show P * _ * P' = v132842 (ad D.L ℂ y) from (map_smul (v201174 u) _ _).trans (by rw [map_add, map_pow, e]; rfl),
        show _ ᵥ* _ ᵥ* _ = 0 from l (w583709 w), Finset.prod_eq_one fun l m => by norm_num [show v (I l) = 1 from w475049 l m],
        mul_one, zero_vecMul] at this
      exact this.symm))
  obtain ⟨J, j⟩ := ne_iff.1 (mt (w844873 G _).trans z)
  obtain ⟨S, s⟩ := v857391 (A := v132842 (ad D.L ℂ x)) (B := v132842 (ad D.L ℂ y)) (by
    have := w757415 (G.one_mul.trans f.symm)
    rw [v132842, one_pow, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, Matrix.one_mul] at this
    rw [Nat.cast_injective ((w437150 c).trans (t ▸ (w437150 a).symm)), hk, ← Fintype.card_fin k,
      ← rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 j.isUnit), this, Matrix.mul_assoc]
    generalize v132842 (ad D.L ℂ x) * v132842 (ad D.L ℂ y) = X
    rw [show (G * X).submatrix id J = G * (X * (1 : w427199 D.n ℂ).submatrix id J) from Matrix.ext fun _ _ => by
      simp [Matrix.mul_apply, one_apply]]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
  exact c'.trans (w224517 (w403913 c' a).1 c ((w403913 c' a).2.trans t.symm) s)

open MvPolynomial in
theorem v500975 : w447711 := fun D d R x x' l h => w390441 fun j => by
  let Y : w427199 d (MvPolynomial (Fin D.n) ℂ) := of fun a b => ∑ i, R (Pi.single i 1) a b • .X i
  have r : ∀ y a b, ∑ i, R (Pi.single i 1) a b * y i = R y a b := fun y a b => by
    rw [← congrArg (R · a b) (Finset.univ_sum_single y), map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_one (y i), ← smul_eq_mul (y i), Pi.single_smul', map_smul]; simp [mul_comm]
  have e : ∀ y, (MvPolynomial.eval y).mapMatrix Y = R y := fun y => Matrix.ext fun a b => by simp [Y, r]
  obtain ⟨τ, β, s, Q, i, f⟩ := v989340 ℚ (Y ^ j).trace
  have t : ∀ y, (R y ^ j).trace = ∑ b ∈ s, β b * MvPolynomial.aeval y (Q b) := fun y => by
    rw [← e, ← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, f]
    simp [MvPolynomial.aeval_def]
  rw [t, t]
  refine Finset.sum_congr rfl fun b m => congrArg _ (h _ fun a => MvPolynomial.ext _ _ fun ν => ?_)
  let v := (ad D.L ℚ a).map MvPolynomial.C *ᵥ (MvPolynomial.X : _ → MvPolynomial _ ℚ)
  let δ := ∑ i, (v i).map (algebraMap ℚ ℂ) • pderiv (R := ℂ) i
  have k : ∀ p, δ p = ∑ i, (v i).map (algebraMap ℚ ℂ) * pderiv i p := fun p =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := MvPolynomial _ ℂ) (M := MvPolynomial _ ℂ)) _ _) p).trans (Finset.sum_apply _ _ _)
  have := w444205 δ (Y := Y) (Z := (R fun i => a i).map MvPolynomial.C) (Matrix.ext fun p q => MvPolynomial.funext fun y => by
    refine .trans ?_ (congrFun₂ (show R (w059037 D.L ℂ (fun i => a i) y) = (MvPolynomial.eval y).mapMatrix _ by
      rw [l, map_sub, map_mul, map_mul, e]; congr 2 <;> ext <;> simp) p q)
    rw [← r, map_apply, show Y p q = _ from of_apply _ _ _, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, k, Fintype.sum_eq_single i fun _ h => by rw [pderiv_X_of_ne h.symm, mul_zero], pderiv_X_self, mul_one,
      MvPolynomial.smul_eval]
    exact congrArg _ (by simp [v, w059037, mulVec, dotProduct, ad, Matrix.sum_apply])) j
  rw [f, map_sum] at this
  refine linearIndependent_iff'.1 i s (fun b => (∑ i, pderiv i (Q b) * v i).coeff ν) (.trans (Finset.sum_congr rfl fun b _ => ?_)
    ((MvPolynomial.coeff_sum s _ ν).symm.trans (congrArg (·.coeff ν) this))) b m
  rw [Derivation.map_smul, k, MvPolynomial.coeff_smul, Algebra.smul_def, mul_comm, ← MvPolynomial.coeff_map, map_sum]
  exact congrArg (fun P : MvPolynomial _ ℂ => β b * P.coeff ν) (Finset.sum_congr rfl fun i _ => by rw [map_mul, pderiv_map, mul_comm])

end w581521.w975152.K
