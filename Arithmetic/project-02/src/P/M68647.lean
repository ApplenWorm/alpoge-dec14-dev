import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w814397 : w326648 := by
  intro hC hA L K _ _ _ cur φ hφ
  obtain ⟨x, hx, -⟩ := cur.w059386
  obtain ⟨D, hD⟩ := hC.w348956 L K x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨a1, -, a2⟩ := hA L K ⟨x, D, hD⟩
  have : Finite (Subgroup.zpowers φ) := hφ.finite_zpowers
  let F : IntermediateField L K := FixedPoints.intermediateField (Subgroup.zpowers φ)
  have : IsGaloisGroup (Subgroup.zpowers φ) F K :=
    ⟨inferInstance, ⟨fun g a y => (smul_mul' g a.1 y).trans (congrArg (· * g • y) (a.2 g))⟩,
      ⟨fun y hy => ⟨⟨y, hy⟩, rfl⟩⟩⟩
  have := IsGaloisGroup.isGalois (Subgroup.zpowers φ) F K
  have rk := (Nat.card_zpowers φ).symm.trans (IsGaloisGroup.card_eq_finrank (Subgroup.zpowers φ) F K)
  obtain ⟨_, _⟩ := hC.w603287 L K F fun h => by
    rw [h, IntermediateField.finrank_bot'] at rk
    have := Module.finite_of_finrank_pos (rk ▸ hφ.orderOf_pos)
    exact hx (Algebra.IsAlgebraic.isAlgebraic x)
  let _ : MulAction (K ≃ₐ[L] K) (w877358 L K) :=
    { smul := v089970, one_smul := fun P => (a1 P).1, mul_smul := fun g g' => (a2 g g').1 }
  have w444202 : ∀ P : w877358 L K, P.w444202 F * w443008 φ P = orderOf φ := fun P => by
    have h1 := (MulAction.stabilizer (Subgroup.zpowers φ) P).card_mul_index
    have : Fintype (MulAction.orbit (Subgroup.zpowers φ) P) := (Set.finite_range _).fintype
    rw [MulAction.index_stabilizer, Nat.card_zpowers, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Set.Elem _),
      ← MulAction.minimalPeriod_eq_card] at h1
    rw [← h1, ← (hC.inertia L F K P _ (P.w768506 hC.w477299)).1]
    congr 1
    refine (Nat.card_congr ((IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers φ) F K).toEquiv.subtypeEquiv
      fun g => ?_)).symm
    refine Eq.congr_left (w877358.w876567 (SetLike.ext fun a => ?_))
    obtain ⟨a, rfl⟩ := g.1.surjective a
    change g.1.symm _ ∈ P.R ↔ (IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers φ) F K g).symm
      (IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers φ) F K g a) ∈ P.R
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  obtain ⟨S, s1, s2⟩ := hC.w145569 L F K
  have pos := fun P => ((a2 φ φ).2.2.2.2.2.1 hφ P).1
  refine ⟨w236986 L F, S.filter fun P => w443008 φ P ≠ orderOf φ, fun P => ?_, ?_⟩
  · refine mem_filter.trans (and_iff_right_of_imp fun h => by_contra fun h' => h ?_)
    rw [← w444202 P, s1 P h', one_mul]
  · rw [s2, ← rk, sum_filter_of_ne]
    · exact congrArg _ (sum_congr rfl fun P _ => by rw [← w444202 P, Nat.mul_div_cancel _ (pos P)])
    · exact fun P _ h e => h (by rw [e, Nat.div_self hφ.orderOf_pos]; rfl)

end w439130.w902588.w526801
