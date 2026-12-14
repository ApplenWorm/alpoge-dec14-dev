import P.M67198

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module Polynomial

theorem w561361 (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : w637941 P)
    (hy : (f.map (Int.castRingHom (w637941 P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (w637941 P))).derivative.eval y ≠ 0) :
    ∃ b : v608917 P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : v608917 P), ((h.map (Int.castRingHom (v608917 P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (w637941 P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (v608917 P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (v608917 P)))
      (Int.castRingHom (w637941 P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (v608917 P)[X] := f.map (Int.castRingHom (v608917 P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := w637941 P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : v608917 P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : v608917 P)}) (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub

end w439130.w906888
