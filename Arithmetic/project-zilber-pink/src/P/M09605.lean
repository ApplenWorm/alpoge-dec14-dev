import Mathlib
import P.M61274
import P.M87864
import P.M90807
import P.M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C.w042826

open Polynomial

noncomputable section

theorem w727080 : {x : ℂ | w974330 x}.Countable := by
  have hsub : {x : ℂ | w974330 x} ⊆ ⋃ v : ℤ × ℤ × ℤ,
      w796585 '' {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} := by
    rintro x ⟨τ, a, b, c, ha, hq, rfl⟩
    exact Set.mem_iUnion.2 ⟨(a, b, c), τ, ⟨ha, hq⟩, rfl⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun v => ?_)
  refine Set.Countable.image ?_ _
  by_cases ha : v.1 = 0
  · have : {τ : UpperHalfPlane | v.1 ≠ 0 ∧
        (v.1 : ℂ) * (τ : ℂ) ^ 2 + (v.2.1 : ℂ) * (τ : ℂ) + (v.2.2 : ℂ) = 0} = ∅ := by
      ext τ; simp [ha]
    rw [this]; exact Set.countable_empty
  · set P : Polynomial ℂ := C (v.1 : ℂ) * X ^ 2 + C (v.2.1 : ℂ) * X + C (v.2.2 : ℂ) with hP
    have w795580 : P.natDegree = 2 := by
      rw [hP]; compute_degree!
    have hP0 : P ≠ 0 := by
      intro h; rw [h] at w795580; simp at w795580
    have hfin : {z : ℂ | P.IsRoot z}.Finite := Polynomial.finite_setOfPred_isRoot hP0
    refine Set.Countable.mono (s₂ := (fun τ : UpperHalfPlane => (τ : ℂ)) ⁻¹' {z : ℂ | P.IsRoot z}) ?_ ?_
    · rintro τ ⟨-, hq⟩
      show P.IsRoot (τ : ℂ)
      simp [hP, Polynomial.IsRoot, hq]
    · exact (hfin.preimage UpperHalfPlane.coe_injective.injOn).countable

theorem w708063 (Φ : Polynomial (Polynomial ℂ)) (x : ℂ) :
    (Φ.eval X).eval x = evalEval x x Φ := by
  have h1 : (Φ.eval X).eval x = eval₂ (evalRingHom x) x Φ := by
    rw [← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_X]
  have h2 : evalEval x x Φ = eval₂ (evalRingHom x) x Φ := by
    rw [Polynomial.evalEval, ← coe_evalRingHom, ← eval₂_hom, coe_evalRingHom, eval_C]
  rw [h1, h2]

theorem w916455 (w984489 : w099071.J.w108132) (w697661 : w099071.J.w935334) : w662685 := by
  intro N hN
  obtain ⟨Φ, -, hΦ⟩ := w984489 N (by omega)
  set ψ : Polynomial ℂ := Φ.eval X
  have hψ : ∀ x, ψ.eval x = 0 ↔ w528275 N x x := fun x => by
    rw [w708063]; exact hΦ x x
  have w774950 : ψ ≠ 0 := by
    intro h0
    have huniv : (Set.univ : Set ℂ) ⊆ {x : ℂ | w974330 x} := fun x _ =>
      (w697661 x).2 ⟨N, hN, (hψ x).1 (by rw [h0]; simp)⟩
    have hc : (Set.univ : Set ℂ).Countable := Set.Countable.mono huniv w727080
    exact not_countable_complex hc
  refine (Polynomial.finite_setOfPred_isRoot w774950).subset fun x hx => ?_
  exact (hψ x).2 hx

theorem w802551 (hfin : w662685) (w821773 : v739701) (hst : w484418) : w928075 := by
  intro N hN x hx
  by_contra hq
  have w592256 : Transcendental ℚ x := fun h => hq (mem_algebraicClosure_iff.2 h)
  have hmem : ∀ m : ℤ, x + (m : ℂ) ∈ {z : ℂ | w528275 N z z} := by
    intro m
    obtain ⟨σ, hσ⟩ := w821773 ℚ x w592256 m
    have := hst N σ.toRingHom x hx
    simpa [hσ] using this
  have hinj : Function.Injective (fun m : ℤ => x + (m : ℂ)) := by
    intro a b h
    simpa using h
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin N hN)

theorem w485411 (hfin : w662685) (w820497 : w174256) : w139207 := by
  intro A B hA hU m
  obtain ⟨κ, hκ, w220781⟩ := w820497 B
  obtain ⟨c, hc, hF⟩ := w220781 A hA hU
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => hfin N hN.1).subset ?_
  rintro x ⟨w672386, hq, w795580⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, w729679, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) w672386
  rw [IntermediateField.adjoin.finrank hint] at w729679
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := w729679.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast w795580)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

end

end w099071.C.w042826

namespace w099071.C

theorem w504419 : w662685 := w042826.w916455 w099071.J.w697772 w099071.J.w128835

theorem w577831 (h : w484418) : w928075 := w042826.w802551 w504419 w468026 h

theorem w888729 (h : w099071.G.w847895) : w928075 := w577831 (w491874 h)

theorem w043901 : w521944 := fun w984489 w697661 w417284 w821773 =>
  ⟨w042826.w916455 w984489 w697661,
    w042826.w802551 (w042826.w916455 w984489 w697661) w821773 (w491874 w417284)⟩

theorem w306120 (h : w174256) : w139207 := w042826.w485411 w504419 h

theorem w582425 : w896279 := fun hfin w820497 => w042826.w485411 hfin w820497

end w099071.C
