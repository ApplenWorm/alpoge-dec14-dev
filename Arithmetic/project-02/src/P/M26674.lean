import P.M04187
import P.M16000

noncomputable section
namespace w439130.V.w121505
open NumberField Module w439130.V.v817492
open w351061 (ht)
open Fintype (card)
open scoped Pointwise

namespace w807110

variable {γ σ : Type} {s r : ℕ}

private theorem w581578 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.v739766 c t ϑ z f = ∑ k, z k * 𝒮.v739766 c t ϑ (Pi.single k 1) f := by
  classical
  simp only [w156643.v739766, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem w059715 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ z l = ∑ k, z k * 𝒮.w481404 c t ϑ (Pi.single k 1) l := by
  simp only [w156643.w481404, w581578 𝒮 c t ϑ z, Finset.sum_div, mul_sub, Finset.sum_sub_distrib, mul_div_assoc]

private theorem w875236 [Fintype γ] [DecidableEq γ] {S : Type} [Field S] (𝒮 : w156643 γ s (σ ⊕ Fin r))
    (c : γ → S) (t : Fin s → S) (ϑ : S) (u : γ → S) (v : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (Sum.elim u v) l = ∑ k, u k * 𝒮.w481404 c t ϑ (Pi.single (.inl k) 1) l +
      ∑ j, v j * 𝒮.w481404 c t ϑ (Pi.single (.inr j) 1) l := by
  rw [w059715, Fintype.sum_sum_type]
  rfl

private theorem w385536 (m : ℤ) {B : ℝ} (hB1 : 1 ≤ B) (hm : |(m : ℝ)| ≤ B) : ht (m : ℚ) ≤ Real.log B := by
  rw [ht, Module.finrank_self, Nat.cast_one, div_one, Height.logHeight₁_eq_log_mulHeight₁, Rat.mulHeight₁_eq_max]
  apply Real.log_le_log (by simp)
  rw [Rat.num_intCast, Rat.den_intCast]
  rcases le_total m.natAbs 1 with h | h
  · rw [max_eq_right h]; simpa using hB1
  · rw [max_eq_left h, Nat.cast_natAbs, Int.cast_abs]; exact hm

private theorem w105052 {N : ℕ} {b : ℝ} (hN : (1 : ℝ) ≤ N) (hb : 1 ≤ b) :
    Real.log (N * (Real.exp (N * b) * Real.exp b)) ≤ (2 * N + 1) * b := by
  rw [← Real.exp_add, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N by linarith)
  nlinarith

end w807110

open w807110 in
theorem w696992 : w807110 := by
  intro γ σ E _ _ _ _ _ s r N 𝒮 c z t₀ w741417 b hb hd hz w217862
  classical
  unfold w210773 at hz ⊢
  have w110546 : 1 ≤ finrank ℚ E := Module.finrank_pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w110546.trans hd
  have hR1 : 1 ≤ Real.exp b := Real.one_le_exp (by linarith)
  set Y : Set E := Set.range fun p : Fin (card σ) × γ => z p.1 p.2
  have hY : ∀ x ∈ Y, (∀ τ : E →+* ℂ, ‖τ x‖ ≤ Real.exp b) ∧ IsIntegral ℤ (((1 : ℕ) : E) * x) := by
    rintro x ⟨p, rfl⟩
    exact ⟨(hz p.1 p.2).2, by simpa using (hz p.1 p.2).1⟩
  set M : Submodule ℚ E := Submodule.span ℚ (insert 1 Y)
  obtain ⟨j, w080892, hj⟩ := w187995.w782496 M (Submodule.subset_span (Set.mem_insert _ _))
  have w525050 : j ≤ N := w080892.trans hd
  set F := M ^ j with w517647
  have w630093 : F * M ≤ F := by rw [w517647, ← pow_succ, hj]
  have w653367 : ∀ a ∈ F, ∀ b ∈ F, a * b ∈ F := fun a ha b hb =>
    w187995.w189020 w630093 j (Submodule.mul_mem_mul ha hb)
  have w716333 : (1 : E) ∈ F := by
    simpa using Submodule.pow_mem_pow M (Submodule.subset_span (Set.mem_insert 1 Y)) j
  have w191572 : ∀ i k, z i k ∈ F := fun i k => by
    have hmem : z i k ∈ Y := ⟨(i, k), rfl⟩
    simpa using w630093 (Submodule.mul_mem_mul w716333 (Submodule.subset_span (Set.mem_insert_of_mem _ hmem)))
  have hinv : ∀ x ∈ F, x⁻¹ ∈ F := fun x hx => by
    let A : Subalgebra ℚ E :=
      { carrier := F
        mul_mem' := fun ha hb => w653367 _ ha _ hb
        one_mem' := w716333
        add_mem' := F.add_mem
        zero_mem' := F.zero_mem
        algebraMap_mem' := fun a => by rw [Algebra.algebraMap_eq_smul_one]; exact F.smul_mem a w716333 }
    exact A.inv_mem_of_algebraic (x := ⟨x, hx⟩) (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨ι, _, ω, β, w034748, hrec⟩ := w187995.w722458 F _ (Submodule.span_pow _ j).symm hinv
  have hω : ∀ i, IsIntegral ℤ (ω i) ∧ ∀ τ : E →+* ℂ, ‖τ (ω i)‖ ≤ Real.exp (N * b) := by
    intro i
    obtain ⟨w860464, h2'⟩ := w187995.w972245 Y 1 hR1 hY j (ω i) (w034748 i)
    refine ⟨by simpa using h2', fun τ => (w860464 τ).trans ?_⟩
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast w525050) (by linarith))
  let φ : ℚ →+* E := algebraMap ℚ E
  let U : ι × Fin (card σ) → γ → E := fun p k => φ (Algebra.trace ℚ E (ω p.1 * z p.2 k))
  have w944070 : ∀ i, z i ∈ Submodule.span E (Set.range U) := by
    intro i
    have e : z i = ∑ l, β l • U (l, i) := by
      funext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
      conv_lhs => rw [hrec _ (w191572 i k)]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(l, i), rfl⟩)
  let A : Matrix γ σ E := Matrix.of fun k i => 𝒮.w481404 c t₀ w741417 (Pi.single (.inl k) 1) (.inl i)
  let T : Matrix (Fin s) σ E := Matrix.of fun j i => 𝒮.w481404 c t₀ w741417 (Pi.single (.inr j) 1) (.inl i)
  have w074880 : ∀ (u : γ → E) (v : Fin s → E) (i : σ),
      𝒮.w481404 c t₀ w741417 (Sum.elim u v) (.inl i) = Matrix.vecMul u A i + Matrix.vecMul v T i := by
    intro u v i
    rw [w875236]
    rfl
  obtain ⟨e, he⟩ := w187995.w196189 A T U z w944070 fun v => by
    obtain ⟨w491099, y', w573381⟩ := w217862 v
    exact ⟨w491099, y', funext fun i => by rw [w573381 i, w074880, Pi.add_apply]⟩
  let ω' : Fin (card σ) → E := fun p => (e p).elim 0 fun q => ω q.1
  let i' : Fin (card σ) → Fin (card σ) := fun p => (e p).elim p fun q => q.2
  have w494636 : ∀ p, (e p).elim 0 U = fun k => φ (Algebra.trace ℚ E (ω' p * z (i' p) k)) := by
    intro p
    simp only [U, ω', i']
    cases e p <;> funext k <;> simp
  have w399353 : ∀ p, IsIntegral ℤ (ω' p) ∧ ∀ τ : E →+* ℂ, ‖τ (ω' p)‖ ≤ Real.exp (N * b) := by
    intro p
    cases hp : e p with
    | none => simp [ω', hp, isIntegral_zero, (Real.exp_pos _).le]
    | some q => simpa [ω', hp] using hω q.1
  have hint : ∀ p k, ∃ m : ℤ, (m : ℚ) = Algebra.trace ℚ E (ω' p * z (i' p) k) := fun p k =>
    w187995.w320515 ((w399353 p).1.mul (hz _ k).1)
  choose z' hz' using hint
  refine ⟨ω', i', z', fun p => ⟨w399353 p, fun k => ⟨hz' p k, ?_⟩⟩, ?_⟩
  ·
    have w592256 : |((Algebra.trace ℚ E (ω' p * z (i' p) k) : ℚ) : ℝ)| ≤ N * (Real.exp (N * b) * Real.exp b) := by
      refine (w187995.w637302 _).trans ?_
      calc ∑ τ : E →ₐ[ℚ] ℂ, ‖τ (ω' p * z (i' p) k)‖ ≤ ∑ w354584 : E →ₐ[ℚ] ℂ, Real.exp (N * b) * Real.exp b :=
            Finset.sum_le_sum fun τ _ => by
              rw [map_mul, norm_mul]
              exact mul_le_mul ((w399353 p).2 (τ : E →+* ℂ)) ((hz _ k).2 (τ : E →+* ℂ)) (norm_nonneg _)
                (Real.exp_pos _).le
        _ = finrank ℚ E * (Real.exp (N * b) * Real.exp b) := by
          rw [Finset.sum_const, Finset.card_univ, AlgHom.card ℚ E ℂ, nsmul_eq_mul]
        _ ≤ N * (Real.exp (N * b) * Real.exp b) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
    have hB : |((z' p k : ℤ) : ℝ)| ≤ N * (Real.exp (N * b) * Real.exp b) := by
      have h := congrArg (fun x : ℚ => (x : ℝ)) (hz' p k)
      push_cast at h
      rw [h]
      exact w592256
    have hB1 : 1 ≤ (N : ℝ) * (Real.exp (N * b) * Real.exp b) :=
      one_le_mul_of_one_le_of_one_le hN1 (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hR1)
    exact (w385536 _ hB1 hB).trans (w105052 hN1 hb)
  ·
    intro v
    obtain ⟨w491099, y', w573381⟩ := he v
    refine ⟨w491099, y', fun i => ?_⟩
    have hsum : (∑ p, y' p • (e p).elim 0 U) = ∑ p, y' p • fun k => ((z' p k : ℤ) : E) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [w494636]
      congr 1
      funext k
      rw [← hz' p k]
      simp [φ]
    rw [w573381, w074880, ← hsum]
    rfl

end w439130.V.w121505
