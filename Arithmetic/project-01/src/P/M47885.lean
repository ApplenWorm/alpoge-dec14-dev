import P.M82975
import P.M92924

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace w341306
theorem w782715.w077810 {n d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : w276638 n d → A) : map f (w596710 x) = w596710 fun α => f (x α) := by
  simp only [w596710, map_sum, map_monomial]
theorem w782715.hom {n d : ℕ} {A : Type} [CommRing A] (x : w276638 n d → A) : (w596710 x).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun α _ => isHomogeneous_monomial _ (w782715.v957260.1 α.2)
theorem w782715.v224196 (w582664 : w711768) {n d : ℕ} {K Ω F L : Type} [Field K] [Field Ω] [Field F] [Field L] (j : K →+* Ω) (f : F →+* L) (x : w276638 n d → K) (y : w276638 n d → F) (g : GL (Fin n) Ω)
    (A : Subring Ω) (ψ : A →+* L) (m1 : ∀ a b, g.val a b ∈ A) (w066881 : ∀ a b, (g⁻¹).val a b ∈ A) (h : ∀ α, ∃ m : j (x α) ∈ A, ψ ⟨_, m⟩ = f (y α)) :
    ∃ (G : GL (Fin n) L) (z : v860484 n → A), ∀ α, (z α : Ω) = (subst g.val (map j (w596710 x))).coeff α ∧ (subst G.val (map f (w596710 y))).coeff α = ψ (z α) ∧ (α ∉ w276638 n d → z α = 0) := by
  obtain ⟨G, hG⟩ := w782715.w553964 A g m1 w066881
  choose m hm using h
  have e1 := ((w582664 n A (w596710 fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ A.subtype).1 G.val
  have e2 := ((w582664 n A (w596710 fun α => ⟨_, m α⟩)).2.2.2.2.2.1 _ ψ).1 G.val
  rw [hG, w782715.w077810] at e1
  rw [w782715.w077810, funext hm] at e2
  have w694113 : (Matrix.GeneralLinearGroup.map ψ G).val = G.val.map ψ := rfl
  refine ⟨Matrix.GeneralLinearGroup.map ψ G, fun α => (subst G.val (w596710 fun α => (⟨_, m α⟩ : A))).coeff α, fun α => ⟨?_, ?_, fun a => ?_⟩⟩
  · rw [w782715.w077810]
    exact (coeff_map A.subtype _ α).symm.trans (congrArg (·.coeff α) e1)
  · rw [w694113, w782715.w077810, ← e2, coeff_map]
  · exact ((w582664 n A _).2.2.1 G.val d (w782715.hom _)).coeff_eq_zero (mt w782715.v957260.2 a)
theorem w782715.up {L : Type} [Field L] {H H' : ℝ} {x : L} (h : v074912 H x) (l : H ≤ H') : v074912 H' x :=
  ⟨h.1.imp fun _ b => ⟨b.1, b.2.1.trans l, b.2.2⟩, fun ι => (h.2 ι).trans l⟩
theorem w782715.v665726 {L : Type} [Field L] : v074912 (1 : ℕ) (0 : L) :=
  ⟨⟨1, one_pos, le_rfl, by rw [mul_zero]; exact isIntegral_zero⟩, fun ι => by rw [map_zero, norm_zero]; exact Nat.cast_nonneg _⟩
theorem w450828 : w711768 → v234420 → w144199 → w251381 → w535222 := by
  intro w582664 sp sh sr n d p K _ _ x τ g Q u₀ w gen hw hQ
  obtain ⟨u, r₀, u0, h⟩ := sp K (AlgebraicClosure K) (w276638 n d) (Fin p ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ w276638 n d) x
    (Sum.elim (fun a => algebraMap K _ (τ a)) (Sum.elim (fun q => g.val q.1 q.2) (Sum.elim (fun q => (g⁻¹).val q.1 q.2) fun α => algebraMap K _ (aeval τ (Q α).leadingCoeff)⁻¹))) gen
  generalize algebraMap K (AlgebraicClosure K) = j at hQ h
  refine ⟨u, u0, fun r => ?_⟩
  choose c hc using fun α => sr p (r * r₀) (Q α)
  refine ⟨r * r₀ + 1 + ∑ α ∈ w276638 n d, c α, fun F _ _ y H hr H1 hy n0 sz => ?_⟩
  rw [map_mul] at n0
  obtain ⟨L, _, _, _, A, ψ, fr, w377402, hP⟩ := h F y hy (left_ne_zero_of_mul n0)
  have fL : finrank ℚ L ≤ r * r₀ := by
    rw [← finrank_mul_finrank ℚ F L, hr]
    exact Nat.mul_le_mul_left _ fr
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Prod.forall, Subtype.forall] at w377402
  obtain ⟨G, z, hz⟩ := w782715.v224196 w582664 j (algebraMap F L) x y g A ψ w377402.2.1 w377402.2.2.1 fun α => by
    have := hP (X α)
    rwa [aeval_X, aeval_X] at this
  refine ⟨L, inferInstance, inferInstance, inferInstance, G, fL.trans ((Nat.le_succ _).trans (Nat.le_add_right _ _)), fun α => ?_⟩
  rw [(hz α).2.1]
  by_cases a : α ∈ w276638 n d
  · have k := w782715.v537254 j (algebraMap F L) ψ hw (right_ne_zero_of_mul n0) w377402.1 hP (z α) (hQ α).1 (w377402.2.2.2 α a) (by
      rw [(hz α).1]
      exact (hQ α).2)
    exact w782715.up (hc α L (fun i => algebraMap F L (aeval y (w i) / aeval y u₀)) (ψ (z α)) H fL H1 (fun i => ((sh F _).2.2 L H).1.2 (sz i)) k.1 k.2)
      (w782715.mono H1 ((Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) a).trans (Nat.le_add_left _ (r * r₀ + 1))))
  · rw [(hz α).2.2 a, map_zero]
    exact w782715.up w782715.v665726 (w782715.v122109 H1 ((Nat.le_add_left 1 (r * r₀)).trans (Nat.le_add_right _ (∑ α ∈ w276638 n d, c α))))
end w341306
