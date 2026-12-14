import P.M98642
import P.M91419

namespace w595962

open w242173.K w123946 Matrix

variable {g : ℕ}

private def v208223 (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] w811617 (Fin g) := LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem w310203 (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    w443008 Ω (v382633 (v208223 g x)) = w382696 Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem w938068 (x y) : w419095 (v208223 g x) (v208223 g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [v208223, w419095, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem w839224 {x} : v208223 g x ∈ w829584 _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [w829584, v208223, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem w294356 {Ω N : Matrix (Fin g) (Fin g) ℂ} (w976298 : w421579 Ω) {p : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)}
    (linear : ∀ a, w443008 Ω (v382633 (p a)) = N *ᵥ w443008 Ω (v382633 a)) (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ w829584 _, d • p l ∈ w829584 _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ) (φ : w811617 (Fin h) →ₗ[ℚ] w811617 (Fin g))
      (ψ : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin h)), w421579 W ∧ (∀ a, w443008 Ω (v382633 (φ a)) = M *ᵥ w443008 W (v382633 a)) ∧
      (∀ a b, w419095 (φ a) (φ b) = w419095 a b) ∧ (∀ a, φ (ψ a) = p a) ∧ (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ w829584 _ → a ∈ w829584 _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, v208223 g (E *ᵥ x) = p (v208223 g x) :=
    ⟨LinearMap.toMatrix' ((v208223 g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (w839224 (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (w839224.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have w732858 : E * E = E := ext_iff_mulVec.2 fun x => (v208223 g).injective (by rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ := w147610 (Rat.castHom ℂ)
    (N := N) (e := e) w976298 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he, Matrix.smul_mul,
        Matrix.mul_smul, w732858, Nat.cast_smul_eq_nsmul])) (by
      have : w382696 Ω * E.map ((↑) : ℚ → ℂ) = N * w382696 Ω := by
        ext a b
        have := linear (v208223 g (Pi.single b 1))
        rw [← hE, w310203, w310203, cast, mulVec_mulVec, mulVec_mulVec, show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E := smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, v208223 g ∘ₗ Φ.mulVecLin ∘ₗ (v208223 h).symm,
    v208223 h ∘ₗ Ψ.mulVecLin ∘ₗ (v208223 g).symm, hW, (v208223 h).surjective.forall.2 fun x => ?_,
    (v208223 h).surjective.forall₂.2 fun x y => ?_, (v208223 g).surjective.forall.2 fun x => by simp [range, hE],
    fun a => by simp [inv], (v208223 h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((v208223 h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, w310203,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, w938068]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (w839224 (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact w839224.2 (int x n hn)

theorem w520211 {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B] (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (w050415 : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using w050415
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem w677468 : w436017 := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ w829584 (Fin g)) : (c * k) • p l ∈ w829584 _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    w294356 X.w499241 hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : w811617 (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := w520211 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.w050415 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.v576004 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha => int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩, (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (w308471 fun m hm => (w334296 (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, w545593, hp.adjoint, keep, w436927]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end w595962
