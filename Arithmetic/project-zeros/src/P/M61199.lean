module

public import P.M64843

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

namespace w422971

variable {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ G V}

def w905217 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) : G ⧸ H → V :=
  Quotient.lift (s := QuotientGroup.leftRel H) (fun g => τ g w) (by
    intro a b hab
    have hab' : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.mp hab
    have hfix : τ (a⁻¹ * b) w = w :=
      (Representation.mem_invariants (τ.comp H.subtype) w).1 hw ⟨_, hab'⟩
    calc τ a w = τ a (τ (a⁻¹ * b) w) := by rw [hfix]
      _ = τ b w := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left])

theorem w984704 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) (a : G) :
    w905217 w hw (a : G ⧸ H) = τ a w :=
  rfl

theorem w550522 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) (g : G) (q : G ⧸ H) :
    w905217 w hw (g • q) = τ g (w905217 w hw q) := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MulAction.Quotient.smul_coe, smul_eq_mul, w984704, w984704, map_mul,
    Module.End.mul_apply]

def v973109 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) :
    MonoidAlgebra ℂ (G ⧸ H) →ₗ[ℂ] V :=
  Finsupp.linearCombination ℂ (w905217 w hw) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

theorem w789800 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) (q : G ⧸ H) (c : ℂ) :
    v973109 w hw (MonoidAlgebra.single q c) = c • w905217 w hw q := by
  simp [v973109, MonoidAlgebra.coeff_single]

theorem w041837 (f : MonoidAlgebra ℂ (G ⧸ H) →ₗ[ℂ] V)
    (hf : f ∈ ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants) (g : G)
    (x : MonoidAlgebra ℂ (G ⧸ H)) :
    f (Representation.ofMulAction ℂ G (G ⧸ H) g x) = τ g (f x) := by
  have h1 : Representation.ofMulAction ℂ G (G ⧸ H) g⁻¹
      (Representation.ofMulAction ℂ G (G ⧸ H) g x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have h2 := LinearMap.congr_fun ((Representation.mem_invariants _ f).1 hf g)
    (Representation.ofMulAction ℂ G (G ⧸ H) g x)
  rw [Representation.linHom_apply] at h2
  simp only [LinearMap.comp_apply, h1] at h2
  exact h2.symm

theorem w518013 (w : V) (hw : w ∈ Representation.invariants (τ.comp H.subtype)) :
    v973109 w hw ∈ ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants := by
  rw [Representation.mem_invariants]
  intro g
  apply MonoidAlgebra.lhom_ext'
  intro q
  apply LinearMap.ext
  intro c
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, Representation.linHom_apply,
    Representation.ofMulAction_single, w789800, map_smul]
  rw [← w550522, smul_inv_smul]

variable (H τ) in
def v831783 : ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants ≃ₗ[ℂ]
    Representation.invariants (τ.comp H.subtype) where
  toFun f := ⟨f.1 (MonoidAlgebra.single ((1 : G) : G ⧸ H) 1), by
    rw [Representation.mem_invariants]
    intro h
    have hh : ((h : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := QuotientGroup.eq.2 (by simp)
    show τ (h : G) (f.1 _) = _
    rw [← w041837 f.1 f.2, Representation.ofMulAction_single, MulAction.Quotient.smul_coe,
      smul_eq_mul, mul_one, hh]⟩
  map_add' f g := by
    apply Subtype.ext
    simp
  map_smul' c f := by
    apply Subtype.ext
    simp
  invFun w := ⟨v973109 w.1 w.2, w518013 w.1 w.2⟩
  left_inv f := by
    apply Subtype.ext
    dsimp only
    apply MonoidAlgebra.lhom_ext'
    intro q
    apply LinearMap.ext
    intro c
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply, w789800, w984704]
    rw [← w041837 f.1 f.2, Representation.ofMulAction_single, MulAction.Quotient.smul_coe,
      smul_eq_mul, mul_one, ← map_smul, MonoidAlgebra.smul_single', mul_one]
  right_inv w := by
    apply Subtype.ext
    dsimp only
    rw [w789800, w984704, map_one, Module.End.one_apply, one_smul]

end w422971

theorem w460524 (H : Subgroup G) {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ G V) :
    Module.finrank ℂ ((Representation.ofMulAction ℂ G (G ⧸ H)).linHom τ).invariants =
      Module.finrank ℂ (Representation.invariants (τ.comp H.subtype)) :=
  (w422971.v831783 H τ).finrank_eq

end

end w920300.w842245
