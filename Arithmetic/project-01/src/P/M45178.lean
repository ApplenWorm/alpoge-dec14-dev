import P.M32477
import P.M88632
import P.M76942

set_option autoImplicit false
open MvPolynomial w675311.D.w239012

namespace w675311.D

theorem w828951 : w591775 → w115979 → w410865 := by
  classical
  intro _ w041592 μ ι K _ _ _ s a ψ Γ T ac fg Y w682678 R h
  obtain ⟨U, s1, s2, w624511⟩ := w341306.w784715.v738330 (Φ := fun P u => ∃ c : Finset Y, ∀ S, w638721 a ψ Γ T S → (∀ y ∈ S, w682678 y) → (∀ y ∈ S, ∀ Q ∈ P, aeval y Q = 0) →
    ∀ y ∈ S, aeval y u ≠ 0 → ∃ z ∈ c, R y z) fun E _ _ x t => by
      rcases h E x t with ⟨u, u0, k⟩ | ⟨p, τ, w384715, k⟩
      · exact ⟨u, u0, ∅, fun S _ pr sl y m n => (k y (sl y m) n (pr y m)).elim⟩
      obtain ⟨u₁, u₀, w, a0, a1, w379032⟩ := w041592 μ ι K s a ψ Γ T ac fg E p x τ t w384715
      obtain ⟨u, u0, k⟩ := k u₀ w a1
      choose c hc using k
      refine ⟨u * (u₁ * u₀), by rw [map_mul]; exact mul_ne_zero u0 a0, w379032.toFinset.biUnion c, fun S o pr sl y m n => ?_⟩
      rw [map_mul, mul_ne_zero_iff] at n
      obtain ⟨z, b, r⟩ := hc (fun i => aeval y (w i) / aeval y u₀) y (sl y m)
        (by rw [map_mul] at n ⊢; exact mul_ne_zero n.1 (right_ne_zero_of_mul n.2)) (pr y m) fun _ => rfl
      exact ⟨z, Finset.mem_biUnion.2 ⟨_, w379032.mem_toFinset.2 ⟨S, o, sl, y, m, n.2, fun _ => rfl⟩, b⟩, r⟩
  choose! c hc using s2
  refine ⟨s1.toFinset.biUnion c, fun S o pr => ?_⟩
  obtain ⟨y, m, -⟩ := o.2 ⊤ fun t _ => ValuationSubring.mem_top t
  obtain ⟨L, _, k, w919495⟩ : ∃ (L : Type) (_ : Field L) (k : MvPolynomial μ K →+* L), Function.Injective k :=
    ⟨FractionRing (MvPolynomial μ K), inferInstance, algebraMap _ _, IsFractionRing.injective _ _⟩
  have := ((k.comp C).charZero_iff (k.comp C).injective).1 inferInstance
  have e : ∀ Q : MvPolynomial ι ℚ, aeval (fun i => k (G a y (X i))) Q = k (G a y Q) := fun Q => DFunLike.congr_fun
    (ringHom_ext' (f := (aeval fun i => k (G a y (X i)) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom) (g := k.comp (G a y)) (RingHom.ext_rat _ _)
      fun i => aeval_X (R := ℚ) (fun i => k (G a y (X i))) i) Q
  obtain ⟨q, w246276, w087246, w105579⟩ := w624511 L fun i => k (G a y (X i))
  simp only [e, ne_eq, map_eq_zero_iff k w919495] at w087246 w105579
  obtain ⟨γ, g, n⟩ := not_forall₂.1 (mt (v279909 ac.dense) w105579)
  obtain ⟨z, b, r⟩ := hc q w246276 S o pr (fun y' m' Q u => ((o.1 y m).2 y' m').elim fun δ d =>
    (congrArg (aeval · Q) d).trans ((ev a y δ Q).symm.trans ((congrArg _ (w087246 Q u)).trans (map_zero _)))) _ ((o.1 y m).1 γ g) ((ev a y _ _).symm.trans_ne n)
  exact ⟨_, (o.1 y m).1 γ g, z, Finset.mem_biUnion.2 ⟨q, s1.mem_toFinset.2 w246276, b⟩, r⟩

end w675311.D
