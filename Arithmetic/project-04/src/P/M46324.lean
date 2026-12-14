import P.M57778
import P.M84149
import P.M86264

set_option autoImplicit false
noncomputable section
namespace w803620.w852492
open IntermediateField GT Set
open w848704 (w687479)

theorem v452872 (q : Type) {Ω R : Type} [Field q] [Field Ω] [Field R] [Algebra q Ω] [Algebra Ω R] (f : v021549 Ω R) (w281695 : v775441 Ω R) :
    ∃ (Ω₀ : IntermediateField q Ω) (R₀ : IntermediateField Ω₀ R), v810589 Ω R₀.val ∧ v021549 q Ω₀ ∧ v021549 Ω₀ R₀ ∧ v775441 Ω₀ R₀ := by
  let _ : Algebra q R := ((algebraMap Ω R).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω R := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, G, fs, w605166, -, top, tr⟩ := w695254.v467982 f finite_empty
  obtain ⟨R₁, f₁, hs, hG⟩ : ∃ R₁ : IntermediateField q R, R₁.FG ∧ (∀ x ∈ s, algebraMap Ω R x ∈ R₁) ∧ ∀ a ∈ G, a ∈ R₁ :=
    ⟨adjoin q (algebraMap Ω R '' s ∪ G), fg_adjoin_of_finite ((fs.image _).union w605166), fun x m => subset_adjoin _ _ (.inl ⟨x, m, rfl⟩), fun a m => subset_adjoin _ _ (.inr m)⟩
  obtain ⟨Ω₀, h₀⟩ : ∃ Ω₀ : IntermediateField q Ω, ∀ x, x ∈ Ω₀ ↔ algebraMap Ω R x ∈ R₁ := ⟨R₁.comap (IsScalarTower.toAlgHom q Ω R), fun _ => Iff.rfl⟩
  refine ⟨Ω₀, adjoin Ω₀ G, ⟨top_unique (top.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin _ _ m⟩, rfl⟩)), tr Ω₀ fun x m => ⟨⟨x, (h₀ x).2 (hs x m)⟩, rfl⟩⟩,
    ?_, w695254.w726947 w605166, fun a al => ?_⟩
  · have l : Ω₀.map (IsScalarTower.toAlgHom q Ω R) ≤ R₁ := by
      rintro _ ⟨x, m, rfl⟩
      exact (h₀ x).1 m
    have := essFiniteType_iff.2 (GT.w283778.w642101 l f₁)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_surjective (Ω₀.equivMap (IsScalarTower.toAlgHom q Ω R)).symm.toAlgHom (AlgEquiv.surjective _))
  · obtain ⟨x, hx⟩ := mem_bot.1 (w281695 a ((al.algebraMap (A := R)).tower_top Ω))
    have m : (a : R) ∈ R₁ := w471619 (RingHom.id R) R₁.toSubfield (fun c => (h₀ c.1).1 c.2) hG a.2
    exact mem_bot.2 ⟨⟨x, (h₀ x).2 (hx.symm ▸ m)⟩, Subtype.ext hx⟩

theorem gen (w676138 : w846000) (sub : w456900) (down : w825979) (w401430 : w357598) (pow : w896348) (cmp : w720146) (w670872 : w994896) (w548667 : w873850) (q : Type) {k Ω R : Type} [Field q] [Field k] [Field Ω] [Field R] [CharZero q]
    [Algebra q w687479] [Algebra.IsAlgebraic q w687479] [Algebra q k] [Algebra k Ω] [Algebra Ω R] (w281695 : v775441 Ω R) (g : w909576 Ω R) :
    ∃ n₀, ∀ n ≥ n₀, w225957 k Ω R (Fin n) fun L _ _ _ _ _ => ∃ W : IntermediateField k L, w909576 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  let _ : Algebra q Ω := ((algebraMap k Ω).comp (algebraMap q k)).toAlgebra
  obtain ⟨Ω₀, R₀, fr, f, f₀, w725080⟩ := v452872 q g.1 w281695
  have e (x : q) : algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x) := (IsScalarTower.algebraMap_apply q Ω₀ Ω x).symm
  exact fin (q := q) (k := k) (Ω₀ := Ω₀) (R₀ := R₀) w676138 sub down w401430 pow w670872 w548667 cmp e R₀.val fr f f₀ w725080 w281695 g

theorem w227174 : w803620.w553124 := by
  intro w676138 sub down w401430 pow cmp w670872 w548667 k Ω R _ _ _ _ _ _ _ _ w281695 g
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  exact gen (k := k) w676138 sub down w401430 pow cmp w670872 w548667 ℚ w281695 g
end w803620.w852492
