import P.M16605

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial w387988.w430892

noncomputable section

namespace w140342

variable {K : w186652} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : w167906 K}
  {T : w424533 ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X)}
  (hψ : w818322 T ψ) {j : Fin (r + 1)} (hj : T.w449565 j)

def v996365 : K →+* Γ(G.X.left, w854628 hψ j) :=
  (Spec.preimage ((w030869 hj hψ).fromSpec ≫ G.X.hom)).hom

theorem w441637 :
    (w030869 hj hψ).fromSpec ≫ G.X.hom = w756521 (v996365 hψ hj) :=
  (Spec.map_preimage _).symm

theorem w306091 {R : Type} [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left)
    (hP : P ≫ G.X.hom = w756521 e) (h : ⊤ ≤ P ⁻¹ᵁ w854628 hψ j) : (w583739 h).comp (v996365 hψ hj) = e := by
  rw [← w529058 (w030869 hj hψ) h, Category.assoc, w441637] at hP
  simp only [w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hP
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hP)

theorem w127794 : ∃ x : Fin (r + 1) → Γ(G.X.left, w854628 hψ j),
    letI := (v996365 hψ hj).toAlgebra
    T.w588642 (w452128 (ψ := ψ) (w030869 hj hψ).fromSpec (w441637 hψ hj)) j x := by
  letI := (v996365 hψ hj).toAlgebra
  refine (w993935 hψ _ j).1 ?_
  rw [w473900, (w030869 hj hψ).fromSpec_preimage_self]

def v455516 : Fin (r + 1) → Γ(G.X.left, w854628 hψ j) := (w127794 hψ hj).choose

theorem w614925 : v455516 hψ hj j = 1 :=
  letI := (v996365 hψ hj).toAlgebra
  (T.w400288 (w127794 hψ hj).choose_spec).1

theorem w202148 {R : Type} [CommRing R] [Algebra K R] (P : T.w300491 R)
    (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ w854628 hψ j) :
    T.w588642 P j fun i => v080867 (ψ R P).toMul.left _ (v455516 hψ hj i) := by
  letI := (v996365 hψ hj).toAlgebra
  have e₁ := w529058 (w030869 hj hψ) h
  have hc := w306091 hψ hj (algebraMap K R) _ (Over.w (ψ R P).toMul) h
  let eK : Γ(G.X.left, w854628 hψ j) →ₐ[K] R := { w583739 h with commutes' := fun a => congrArg (· a) hc }
  have ht : T.map eK (w452128 (ψ := ψ) _ (w441637 hψ hj)) = P :=
    w271200 (ψ := ψ) (by rw [hψ, w473900]; exact e₁)
  have := T.w787525 eK (w127794 hψ hj).choose_spec
  rw [ht] at this
  convert this using 2 with i
  exact w141810 h _

theorem w637919 {R : Type} [CommRing R] [Algebra K R] (x : Fin (r + 1) → R) (h₁ : x j = 1)
    (h : ∀ i, aeval x (ρ i) = 0) (q : MvPolynomial (Fin (r + 1)) K) :
    w700387 x h₁ h (Ideal.Quotient.mk _ q) = aeval x q :=
  Ideal.Quotient.lift_mk _ _ _

theorem w512436 (s : Γ(G.X.left, w854628 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, s = p.eval₂ (v996365 hψ hj) (v455516 hψ hj) := by
  letI := (v996365 hψ hj).toAlgebra
  have hU := w030869 hj hψ
  have hat := (w127794 hψ hj).choose_spec
  have e₁ := w273281 hj hψ hat
  rw [w473900] at e₁
  have e₂ := w529058 hU (w498098 hj hψ)
  rw [← e₂, ← Category.assoc] at e₁
  have e₃ := (cancel_mono hU.fromSpec).1 (e₁.symm.trans (Category.id_comp _).symm)
  simp only [w756521, ← Spec.map_comp] at e₃
  rw [← Spec.map_id] at e₃
  have e₄ := congrArg CommRingCat.Hom.hom (Spec.map_injective e₃)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (w583739 (w498098 hj hψ) s)
  refine ⟨p, ?_⟩
  refine (RingHom.congr_fun e₄ s).symm.trans ?_
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  rw [← hp, AlgHom.coe_toRingHom, w637919]
  rfl

theorem w784286 (s : Γ(G.X.left, w854628 hψ j)) :
    ∃ p : MvPolynomial (Fin (r + 1)) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : Spec (.of R) ⟶ G.X.left),
      P ≫ G.X.hom = w756521 e → ∀ h : ⊤ ≤ P ⁻¹ᵁ w854628 hψ j,
        v080867 P _ s = p.eval₂ e fun i => v080867 P _ (v455516 hψ hj i) := by
  obtain ⟨p, rfl⟩ := w512436 hψ hj s
  refine ⟨p, fun R _ e P hP h => ?_⟩
  rw [w141810 h, eval₂_comp_left, w306091 hψ hj e P hP h]
  congr 1
  funext i
  exact (w141810 h _).symm

include hj in
theorem w058964 {i : Fin (r + 1)} (hi : T.w449565 i) {R : Type} [CommRing R] [Algebra K R]
    (P : T.w300491 R) (h : ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ w854628 hψ j) :
    ⊤ ≤ (ψ R P).toMul.left ⁻¹ᵁ w854628 hψ i ↔ IsUnit (v080867 (ψ R P).toMul.left _ (v455516 hψ hj i)) := by
  have w573381 := w202148 hψ hj P h
  rw [w993935]
  constructor
  · rintro ⟨y, hy⟩
    have e := congrFun (T.w928753 w573381 hy) j
    rw [(T.w400288 w573381).1, Pi.smul_apply, smul_eq_mul] at e
    exact IsUnit.of_mul_eq_one _ e.symm
  · rintro ⟨u, hu⟩
    refine ⟨_, T.smul hi w573381 (u := ↑u⁻¹) ?_⟩
    rw [← hu, Units.inv_mul]

end w140342

end

end w630365.w167906
