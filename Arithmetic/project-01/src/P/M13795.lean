import P.M32477
import P.M81041
import P.M48942
set_option autoImplicit false

namespace w675311.D
open MvPolynomial w341306
theorem v972529.low {p : ℕ} {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] (j : K →+* L) (τ : Fin p → K) {z : L} (h : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (j ∘ τ))) z) :
    ∃ Q : Polynomial (MvPolynomial (Fin p) ℚ), aeval τ Q.leadingCoeff ≠ 0 ∧ Q.eval₂ (j.comp (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom) z = 0 := by
  obtain ⟨q, q0, hq⟩ := IntermediateField.isAlgebraic_adjoin_iff.1 h
  have e := Algebra.adjoin_range_eq_range_aeval ℚ (j ∘ τ)
  have c : ∀ P : MvPolynomial (Fin p) ℚ, j (aeval τ P) = aeval (j ∘ τ) P := fun P => comp_aeval_apply τ j.toRatAlgHom P
  let π : MvPolynomial (Fin p) ℚ →+* Algebra.adjoin ℚ (Set.range (j ∘ τ)) := (j.comp (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom).codRestrict _ fun P => e.ge ⟨P, (c P).symm⟩
  obtain ⟨Q, rfl, d⟩ := Polynomial.exists_degree_eq_of_mem_lifts ((Polynomial.mem_lifts q).2 (Polynomial.map_surjective π (fun a => (e.le a.2).imp fun P r => Subtype.ext ((c P).trans r)) q))
  refine ⟨Q, fun n => Polynomial.leadingCoeff_ne_zero.2 q0 ?_, (Polynomial.eval₂_map π (algebraMap _ L) z).symm.trans hq⟩
  rw [Polynomial.leadingCoeff, ← Polynomial.natDegree_eq_of_degree_eq d, Polynomial.coeff_map]
  exact Subtype.ext ((congrArg j n).trans (map_zero j))
attribute [local irreducible] w141595 w547636 w770926 in
theorem w360659 : w591775 → w743779 := by
  intro o s n d p K _ _ x τ g u₀ w gen hw lo
  choose Q hQ using fun α => v972529.low _ τ (lo α)
  clear lo
  obtain ⟨u, u0, h⟩ := w979360.w573453 K (AlgebraicClosure K) (w141595 s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ w141595 s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun Ω _ _ _ v => ⟨(w979360.fin (w141595 s n d) fun α => ((Q α.1).map (aeval v : MvPolynomial (Fin p) ℚ →ₐ[ℚ] Ω).toRingHom).roots).toFinset, fun y hy n0 w573381 => ?_⟩⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, w377402, hP⟩ := h Ω y hy (left_ne_zero_of_mul n0)
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at w377402
  obtain ⟨G, z, hz⟩ := w997614.v224196 o.w547636 j (RingHom.id Ω) x y g A ψ w377402.2.1 w377402.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  rw [MvPolynomial.map_id] at hz
  refine ⟨G, (Set.Finite.mem_toFinset _).2 ⟨fun α => ?_, fun α a => by rw [(hz α).2.1, (hz α).2.2 a, map_zero]⟩⟩
  have k := w782715.v537254 j (RingHom.id Ω) ψ hw (right_ne_zero_of_mul n0) w377402.1 hP (z α.1) (hQ α.1).1 (w377402.2.2.2 α.1 α.2) (by
    rw [(hz α.1).1]
    exact (hQ α.1).2)
  obtain rfl : v = fun a => RingHom.id Ω (aeval y (w a) / aeval y u₀) := funext w573381
  rw [(hz α.1).2.1]
  exact w979360.w022064 k.1 k.2
end w675311.D
