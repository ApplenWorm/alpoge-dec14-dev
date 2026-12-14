import P.M90764
import P.M47885

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace w675311
theorem w997614.w077810 {s n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : w141595 s n d → A) : map f (w770926 x) = w770926 fun α => f (x α) := by
  simp only [w770926, map_sum, map_monomial]
theorem w997614.v224196 (w582664 : w800738) {s n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : w141595 s n d → K) (y : w141595 s n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (w066881 : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : (v973332 s n →₀ ℕ) → A), ∀ α, (z α : Ω) = (w547636 g.val (map j (w770926 x))).coeff α ∧ (w547636 G.val (map f (w770926 y))).coeff α = ψ (z α) ∧ (α ∉ w141595 s n d → z α = 0) := by
  obtain ⟨G, hG⟩ := w341306.w782715.w553964 A g m1 w066881
  choose m hm using h
  obtain ⟨v, w573381⟩ : ∃ v : w141595 s n d → A, ∀ α, v α = ⟨_, m α⟩ := ⟨_, fun _ => rfl⟩
  have a1 : map A.subtype (w770926 v) = map j (w770926 x) := by
    rw [w997614.w077810 A.subtype v, w997614.w077810 j x]
    exact congrArg w770926 (funext fun α => congrArg Subtype.val (w573381 α))
  have a2 : map ψ (w770926 v) = map f (w770926 y) := by
    rw [w997614.w077810 ψ v, w997614.w077810 f y]
    exact congrArg w770926 (funext fun α => (congrArg ψ (w573381 α)).trans (hm α))
  have e1 := ((w582664 s n A (w770926 v)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((w582664 s n A (w770926 v)).2.2.2.2.2.1 _ ψ).1 G.val
  have w033666 : (w547636 G.val (w770926 v)).support ⊆ w141595 s n d := ((w582664 s n A (w770926 v)).2.2.2.1 d ((w582664 s n A 0).2.2.2.2.1 d v).1).1 G.val
  obtain ⟨G', w694113⟩ : ∃ G' : GL (Fin n) L, G.val.map ψ = G'.val := ⟨Matrix.GeneralLinearGroup.map ψ G, rfl⟩
  rw [hG, a1] at e1
  rw [w694113, a2] at e2
  generalize w547636 G.val (w770926 v) = P at e1 e2 w033666
  refine ⟨G', fun α => P.coeff α, fun α => ?_⟩
  rw [← e1, ← e2]
  exact ⟨(coeff_map A.subtype P α).symm, coeff_map ψ P α, fun a => notMem_support_iff.1 fun q => a (w033666 q)⟩
attribute [local irreducible] w141595 w547636 w770926 in
theorem w450828 : w800738 → w341306.v234420 → w341306.w144199 → w341306.w251381 → w535222 := by
  intro w582664 sp sh sr s n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (w141595 s n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ w141595 s n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ w141595 s n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, w377402, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at w377402
  obtain ⟨G, z, hz⟩ := w997614.v224196 w582664 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) x y g A ψ w377402.2.1 w377402.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ w141595 s n d
  · have k := w341306.w782715.v537254 (algebraMap K (AlgebraicClosure K)) (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) w377402.1 hP (z α) (hQ α).1 (w377402.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact w341306.w782715.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (w341306.w782715.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact w341306.w782715.up w341306.w782715.v665726 (w341306.w782715.v122109 H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ w141595 s n d, c α))))
end w675311
