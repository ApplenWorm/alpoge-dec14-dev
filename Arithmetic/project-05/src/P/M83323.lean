import P.M74193

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial w387988.w430892

noncomputable section

namespace w140342

variable {K : w186652} {r : ℕ} {κ : Type} (ρ : κ → MvPolynomial (Fin (r + 1)) K) (o : Fin (r + 1))

abbrev w837537 : Type := MvPolynomial (Fin (r + 1)) K ⧸ Ideal.span (insert (X o - 1) (Set.range ρ))

def w749691 (i : Fin (r + 1)) : w837537 ρ o := Ideal.Quotient.mk _ (X i)

variable {ρ o}

theorem w778652 (p : MvPolynomial (Fin (r + 1)) K) :
    aeval (w749691 ρ o) p = Ideal.Quotient.mk _ p := by
  have : aeval (w749691 ρ o) = Ideal.Quotient.mkₐ K (Ideal.span (insert (X o - 1) (Set.range ρ))) :=
    MvPolynomial.algHom_ext fun i => by simp [w749691]
  rw [this, Ideal.Quotient.mkₐ_eq_mk]

theorem w928497 : w749691 ρ o o = 1 := by
  rw [w749691, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk _), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

theorem w022279 (i : κ) : aeval (w749691 ρ o) (ρ i) = 0 := by
  rw [w778652, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

variable {R : Type} [CommRing R] [Algebra K R]

def w700387 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) : w837537 ρ o →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ (aeval x) fun p hp => by
    refine Submodule.span_induction (fun q hq => ?_) (map_zero _) (fun a b _ _ ha hb => by
      rw [map_add, ha, hb, add_zero]) (fun a b _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
    rcases hq with rfl | ⟨i, rfl⟩
    · simp [h₁]
    · exact h i

theorem w383651 (x : Fin (r + 1) → R) (h₁ : x o = 1) (h : ∀ i, aeval x (ρ i) = 0) (i : Fin (r + 1)) :
    w700387 x h₁ h (w749691 ρ o i) = x i :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X x i)

theorem w896644 {f g : w837537 ρ o →ₐ[K] R} (h : ∀ i, f (w749691 ρ o i) = g (w749691 ρ o i)) :
    f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

variable {G : w167906 K} (T : w424533 ρ)
  (ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X))

def w818322 : Prop :=
  ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.w300491 R),
    (ψ S (T.map f P)).toMul.left = w756521 (f : R →+* S) ≫ (ψ R P).toMul.left

variable {T} (ho : T.w449565 o)

def w075884 : T.w300491 (w837537 ρ o) :=
  (T.w360555 ho w928497 w022279).choose

theorem w285970 : T.w588642 (w075884 ho) o (w749691 ρ o) :=
  (T.w360555 ho w928497 w022279).choose_spec

def w757807 : Spec (.of (w837537 ρ o)) ⟶ G.X.left :=
  (ψ _ (w075884 ho)).toMul.left

theorem w219001 : w757807 ψ ho ≫ G.X.hom = w756521 (algebraMap K (w837537 ρ o)) :=
  Over.w (ψ _ (w075884 ho)).toMul

variable {ψ}

theorem w271200 {P Q : T.w300491 R} (h : (ψ R P).toMul.left = (ψ R Q).toMul.left) : P = Q :=
  (ψ R).injective (Additive.toMul.injective (Over.OverMorphism.ext h))

theorem w273281 (hψ : w818322 T ψ) {P : T.w300491 R} {x} (h : T.w588642 P o x) :
    (ψ R P).toMul.left = w756521 (w700387 x (T.w400288 h).1 (T.w400288 h).2 : w837537 ρ o →+* R) ≫ w757807 ψ ho := by
  have e : T.map (w700387 x (T.w400288 h).1 (T.w400288 h).2) (w075884 ho) = P := by
    refine T.ext (T.w787525 _ (w285970 ho)) ?_
    convert h using 1
    exact funext fun i => w383651 _ _ _ i
  have := hψ _ R (w700387 x (T.w400288 h).1 (T.w400288 h).2) (w075884 ho)
  rw [e] at this
  exact this

theorem w447204 (hψ : w818322 T ψ) {R : CommRingCat} (g₁ g₂ : Spec R ⟶ Spec (.of (w837537 ρ o)))
    (h : g₁ ≫ w757807 ψ ho = g₂ ≫ w757807 ψ ho) : g₁ = g₂ := by
  rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂]
  set φ₁ := (Spec.preimage g₁).hom
  set φ₂ := (Spec.preimage g₂).hom
  letI : Algebra K R := (φ₁.comp (algebraMap K (w837537 ρ o))).toAlgebra
  have hc : φ₂.comp (algebraMap K (w837537 ρ o)) = φ₁.comp (algebraMap K (w837537 ρ o)) := by
    have := congrArg (· ≫ G.X.hom) h
    simp only [Category.assoc, w219001] at this
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂, w756521, ← Spec.map_comp, ← Spec.map_comp] at this
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective this)).symm
  let f₁ : w837537 ρ o →ₐ[K] R := { φ₁ with commutes' := fun _ => rfl }
  let f₂ : w837537 ρ o →ₐ[K] R := { φ₂ with commutes' := fun a => congrArg (· a) hc }
  have e : T.map f₁ (w075884 ho) = T.map f₂ (w075884 ho) := by
    refine w271200 (ψ := ψ) ?_
    rw [hψ, hψ]
    have h' := h
    rw [← Spec.map_preimage g₁, ← Spec.map_preimage g₂] at h'
    exact h'
  have a₁ := T.w787525 f₁ (w285970 ho)
  have a₂ := T.w787525 f₂ (w285970 ho)
  rw [e] at a₁
  have hx := T.w928753 a₁ a₂
  simp only [w928497, map_one, one_smul] at hx
  have : f₁ = f₂ := w896644 fun i => congrFun hx i
  congr 1
  ext1
  exact congrArg AlgHom.toRingHom this

end w140342

end

end w630365.w167906
