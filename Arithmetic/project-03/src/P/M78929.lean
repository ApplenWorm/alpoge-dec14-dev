module
public import P.M84431

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

section
variable {K W G : Type} [Field K] [AddCommGroup W] [Module K W] [Group G]

def w301741 (σ : G →* (K ≃+* K)) (S : Finset K) : Subgroup G where
  carrier := {g | ∀ a ∈ S, σ g a = a}
  mul_mem' {g h} x y a ha := by rw [map_mul, RingAut.mul_apply, y a ha, x a ha]
  one_mem' a _ := by rw [map_one]; rfl
  inv_mem' {g} x a ha := (σ g).injective (by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, x a ha]; rfl)

theorem w649750 (σ : G →* (K ≃+* K)) (S : Finset K) {x y : G ⧸ w301741 σ S}
    (h : ∀ a ∈ S, σ x.out a = σ y.out a) : x = y := by
  rw [← x.out_eq, ← y.out_eq]
  exact QuotientGroup.eq.2 fun a ha => by
    rw [map_mul, RingAut.mul_apply, ← h a ha, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl

theorem w070675 (σ : G →* (K ≃+* K)) (hσ : ∀ a, (Set.range fun g => σ g a).Finite) (S : Finset K) :
    Finite (G ⧸ w301741 σ S) :=
  have := fun a => (hσ a).to_subtype
  .of_injective (fun x (a : S) => (⟨σ x.out a, _, rfl⟩ : Set.range fun g => σ g a))
    fun _ _ e => w649750 σ S fun a ha => congrArg Subtype.val (congrFun e ⟨a, ha⟩)

theorem w691511 (σ : G →* (K ≃+* K)) (ρ : G →* Module.End ℤ W)
    (hρ : ∀ g a w, ρ g (a • w) = σ g a • ρ g w) (hσ : ∀ a, (Set.range fun g => σ g a).Finite)
    (hs : ∀ w, ∃ S : Finset K, ∀ g, (∀ a ∈ S, σ g a = a) → ρ g w = w)
    (L : Submodule K W) (hL : ∀ g, ∀ w ∈ L, ρ g w ∈ L) :
    L = Submodule.span K {w | w ∈ L ∧ ∀ g, ρ g w = w} := by
  refine le_antisymm (fun w hw => by_contra fun c => ?_) (Submodule.span_le.2 fun _ h => h.1)
  obtain ⟨l, l₁, l₂⟩ := Submodule.exists_dual_map_eq_bot_of_notMem c inferInstance
  obtain ⟨S, hS⟩ := hs w
  have := w070675 σ hσ S
  have := Fintype.ofFinite (G ⧸ w301741 σ S)
  let M : Submonoid K := ⨅ g ∈ w301741 σ S, (σ g : K →* K).eqLocusM (MonoidHom.id K)
  have mM : ∀ a, a ∈ M ↔ ∀ g ∈ w301741 σ S, σ g a = a := fun a => by simp [M, Submonoid.mem_iInf]
  have := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom M K).comp
    (fun x : G ⧸ w301741 σ S => (σ x.out : K →* K).comp M.subtype) fun x y e => w649750 σ S fun a ha =>
      DFunLike.congr_fun e ⟨a, (mM a).2 fun g hg => hg a ha⟩) (fun x => l (ρ x.out w))
    (funext fun a => ?_) (1 : G)
  · obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (w301741 σ S) 1
    rw [hn, one_mul, hS _ n.2] at this
    exact l₁ this
  have k : l (∑ x : G ⧸ w301741 σ S, ρ x.out (a.1 • w)) = 0 :=
    l₂.le ⟨_, Submodule.subset_span ⟨sum_mem fun x _ => hL _ _ (L.smul_mem _ hw), fun g => by
      rw [map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun x => ?_
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul (w301741 σ S) (g * x.out)
      rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, smul_eq_mul, hn, map_mul, map_mul,
        Module.End.mul_apply, Module.End.mul_apply, hρ n, hS _ n.2, (mM _).1 a.2 _ n.2]⟩, rfl⟩
  simpa [hρ, mul_comm] using k

end

variable {K F G : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [w523590 K F] [Group G]
  {ρ : G →* v838904 K F K F}
end w563048.V

end
