import P.M91512
import P.M37309
set_option autoImplicit false

namespace w675311.F
open MvPolynomial w341306 w675311.w403748

theorem w260831 : w345249 → v381901 → v518328 → v150027 → w818322 := by
  intro o cn tr w382937 N n d K _ _ S I w942729 cut go v w573381
  suffices h : ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∃ g, w335229.v374654 n ((move g I).comap (map O.subtype))) → w856574 n O I from
    h _ inferInstance (go v w573381)
  rintro O w269440 ⟨g₀, s₀⟩
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible O
  have e : I = v609327 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext cut
  have a : ∀ g, w755449 n (move g I) ∧ v609327 (move g I) = move g I ∧ Hom (move g I) := fun g => ⟨((o.w727006 N n K I).2 w942729).1 g,
    (o.move N K I g).2.2.2.1.trans (congrArg _ ((congrArg v609327 e).trans ((o.sat N K _).2.1.trans e.symm))), w895061.w399197 o.subst o.move (W.w492572.hom cut) g⟩
  obtain ⟨a1, a2, a3⟩ := a g₀
  have p₀ := cn N n K O π _ w269440 ir a1 a2 a3 s₀ _ (IsLocalRing.residue O)
  obtain ⟨g, w379032, sp⟩ := w382937 N n K O π _ w269440 ir a1 a2 a3 s₀ (by rw [← w895061.v040221 ir.maximalIdeal_eq]; exact Ideal.comap_isPrime _ _)
  have s₁ := tr N n K O π _ w269440 ir a1 a2 a3 s₀ g w379032
  rw [(o.move N K I g₀).2.2.1] at sp s₁
  obtain ⟨w747348, w583709, w462446⟩ := a (g₀ * g)
  refine ⟨g₀ * g, fun k _ φ => ⟨_, cn N n K O π _ w269440 ir w747348 w583709 w462446 s₁ k φ, fun _ => Iff.rfl, fun f hf h1 => ?_⟩, s₁⟩
  by_cases z : φ π = 0
  · exact w895061.v957874 ir.maximalIdeal_eq _ o.field sp φ z f hf h1
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun x h => by_contra fun x0 => by
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible x0 ir
    rw [map_mul, map_pow] at h
    exact mul_ne_zero (u.isUnit.map φ).ne_zero (pow_ne_zero m z) h
  have q : φ = (IsFractionRing.lift inj : K →+* k).comp O.subtype := RingHom.ext fun x => (IsFractionRing.lift_algebraMap inj x).symm
  generalize (IsFractionRing.lift inj : K →+* k) = ψ at q
  rw [q, ← W.w492572.v817012, (o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1] at hf
  obtain ⟨P, -, h2, h3⟩ := w747348.integral k ψ
  exact h3 f ((h2 f).2 hf) h1

end w675311.F
