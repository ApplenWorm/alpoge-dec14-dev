module
public import P.M78258

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

theorem w624160 : w858923 := by
  intro k _ r ι ρ hρ ω G E _ _ _ Γ hΓ
  classical
  obtain ⟨S, hS⟩ := hΓ
  let T : Set E := ⋃ P ∈ (S : Set (G.v294081 E)), Set.range fun w283160 : Fin (r + 1) × Fin (r + 1) =>
    (P : ω.v294081 E).1.rep w283160.2 / (P : ω.v294081 E).1.rep w283160.1
  have hT : T.Finite := Set.Finite.biUnion S.finite_toSet fun _ _ => Set.finite_range _
  haveI : Finite T := hT.to_subtype
  let F := IntermediateField.adjoin k T
  have hrange : Γ ≤ (G.map hρ F.val).range := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    have hrep : (P : ω.v294081 E).1.rep ≠ 0 := (w473788.v294081.w627354 (P : ω.v294081 E)).v915263
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hrep
    replace hb : (P : ω.v294081 E).1.rep b ≠ 0 := hb
    have hx := (w473788.v294081.w627354 (P : ω.v294081 E)).smul (inv_ne_zero hb)
    refine (G.v467320 hρ F.val (b := b) hx (by simp [hb])).2 fun l => ⟨⟨_, IntermediateField.subset_adjoin k T
      (Set.mem_biUnion hP ⟨(b, l), rfl⟩)⟩, ?_⟩
    simp [div_eq_inv_mul]
  refine ⟨F, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral, fun γ hγ x b hx hb l => ?_⟩
  obtain ⟨y, hy⟩ := (G.v467320 hρ F.val hx hb).1 (hrange hγ) l
  rw [← hy]
  exact y.2

end w387988.w430892
