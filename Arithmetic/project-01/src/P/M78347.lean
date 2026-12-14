import P.M17225

namespace w123946

open CategoryTheory AlgebraicGeometry Limits MvPolynomial w217432 v790910 MonoidalCategory CartesianMonoidalCategory

theorem w983646 {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] {X S : C} {G : Type}
    [AddCommGroup G] (θ : (S ⟶ X) ≃ G) (s : X ⊗ X ⟶ X) (z : 𝟙_ C ⟶ X)
    (hs : ∀ P Q, θ (lift P Q ≫ s) = θ P - θ Q) (hz : θ (toUnit S ≫ z) = 0)
    (e₁ : ∀ f g : X ⟶ X, (∀ P : S ⟶ X, P ≫ f = P ≫ g) → f = g)
    (e₃ : ∀ f g : (X ⊗ X) ⊗ X ⟶ X, (∀ P : S ⟶ (X ⊗ X) ⊗ X, P ≫ f = P ≫ g) → f = g) :
    ∃ g : GrpObj X, ∀ P Q, θ (lift P Q ≫ g.mul) = θ P + θ Q := by
  obtain ⟨n, hn⟩ : ∃ n : X ⟶ X, ∀ P, θ (P ≫ n) = -θ P := ⟨lift (toUnit X ≫ z) (𝟙 X) ≫ s, fun P => by
    rw [comp_lift_assoc, hs, Category.comp_id, comp_toUnit_assoc, hz, zero_sub]⟩
  obtain ⟨m, hm⟩ : ∃ m : X ⊗ X ⟶ X, ∀ P Q, θ (lift P Q ≫ m) = θ P + θ Q :=
    ⟨lift (fst X X) (snd X X ≫ n) ≫ s, fun P Q => by
      rw [comp_lift_assoc, hs, lift_fst, lift_snd_assoc, hn, sub_neg_eq_add]⟩
  have hm' : ∀ P : S ⟶ X ⊗ X, θ (P ≫ m) = θ (P ≫ fst X X) + θ (P ≫ snd X X) := fun P => by
    rw [← hm, lift_comp_fst_snd]
  refine ⟨{ one := z, mul := m, inv := n, one_mul := ?_, mul_one := ?_, mul_assoc := ?_,
            left_inv := ?_, right_inv := ?_ }, hm⟩
  · rw [← Iso.inv_comp_eq_id]
    refine e₁ _ _ fun P => θ.injective ?_
    simp only [← Category.assoc, hm']
    simp [hz]
  · rw [← Iso.inv_comp_eq_id]
    refine e₁ _ _ fun P => θ.injective ?_
    simp only [← Category.assoc, hm']
    simp [hz]
  · refine e₃ _ _ fun P => θ.injective ?_
    simp only [← Category.assoc, hm']
    simp only [Category.assoc, whiskerRight_fst, whiskerRight_snd, whiskerLeft_fst, whiskerLeft_snd]
    simp only [← Category.assoc, hm']
    simp [add_assoc]
  · refine e₁ _ _ fun P => θ.injective ?_
    rw [comp_lift_assoc, hm, hn, Category.comp_id, comp_toUnit_assoc, hz, neg_add_cancel]
  · refine e₁ _ _ fun P => θ.injective ?_
    rw [comp_lift_assoc, hm, hn, Category.comp_id, comp_toUnit_assoc, hz, add_neg_cancel]

variable {K : Type} [Field K]

theorem w028008 (T X : Over (Spec (.of K))) [IsIntegral T.left] [LocallyOfFiniteType T.hom]
    [IsProper X.hom] [GeometricallyIntegral X.hom] :
    IsIntegral (T ⊗ X).left ∧ LocallyOfFiniteType (T ⊗ X).hom := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.hom
  exact ⟨inferInstanceAs (IsIntegral (pullback T.hom X.hom)),
    inferInstanceAs (LocallyOfFiniteType (pullback.fst T.hom X.hom ≫ T.hom))⟩

section
variable {R : Type} [CommRing R] {Y Y' : Scheme.{0}} {V : Y.Opens} {P : Spec (.of R) ⟶ Y}

theorem w548566 (h : ⊤ ≤ P ⁻¹ᵁ V) : ∃ f : Γ(Y, V) →+* R, ∀ s, ev P V s = f s :=
  ⟨(P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom, fun _ => dif_pos h⟩

theorem w486381 (h : ⊤ ≤ P ⁻¹ᵁ V) (f : Y ⟶ Y') {U : Y'.Opens} (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y', U)) :
    ⊤ ≤ (P ≫ f) ⁻¹ᵁ U ∧ ev P V (f.appLE U V k s) = ev (P ≫ f) U s := by
  have h' : ⊤ ≤ (P ≫ f) ⁻¹ᵁ U := fun x _ => k (h (Set.mem_univ x))
  refine ⟨h', ?_⟩
  rw [ev, ev, dif_pos h, dif_pos h', ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem w340417 {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    ev (w756521 e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [ev, dif_pos (show ⊤ ≤ w756521 e ⁻¹ᵁ ⊤ from le_rfl)]
  refine (congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))).trans ?_
  simp

theorem w045385 (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(Y, V)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (ev P V s) := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k => by_contra fun u => ?_, fun u q _ m =>
    q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ m u)⟩
  obtain ⟨m, hm, ha⟩ := exists_max_ideal_of_mem_nonunits u
  exact k (x := ⟨m, hm.isPrime⟩) trivial ha

end

theorem w014841 {A Ω J : Type} [CommRing A] [CommRing Ω] {ι : J → Type} (e : A →+* Ω)
    {p : MvPolynomial (Σ j, ι j) A} {d : J →₀ ℕ}
    (h : IsWeightedHomogeneous (fun s : Σ j, ι j => Finsupp.single s.1 1) p d) (c : J → Ω)
    (x : (Σ j, ι j) → Ω) :
    eval₂ e (fun s => c s.1 * x s) p = (d.prod fun j n => c j ^ n) * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← h (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum,
    ← Finsupp.prod_finsetSum_index (by simp) (by simp [pow_add])]
  simp only [mul_pow, Finset.prod_mul_distrib, Finsupp.smul_single, smul_eq_mul, mul_one, pow_zero,
    Finsupp.prod_single_index]
  ring

end w123946
