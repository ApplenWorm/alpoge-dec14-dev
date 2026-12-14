module
public import P.M84330

@[expose] public section

noncomputable section
namespace w387988.w430892.w192698.w686111
open NumberField MvPolynomial w473788 Pointwise
variable (S : w192698) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem w543022 (c : S.G.v294081 S.E) : S.const S.E c = c := by
  have := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (v294081.w627354 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact v294081.v753664.ext this (v294081.w627354 c)

private theorem v562507 (f : K →ₐ[S.E] L) (c : S.G.v294081 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold w192698.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.v708928, e]

private theorem v776495 (P : S.G.v294081 K) : S.G.map S.homogeneous ((AlgHom.id S.E K).restrictScalars S.k) P = P :=
  v294081.v753664.ext (S.G.w508735 S.homogeneous _ (v294081.w627354 P)) (v294081.w627354 P)

theorem w149171 (P : S.G.v294081 K) (b : S.G.v294081 S.E) : S.w213036 (P + S.const K b) = b +ᵥ S.w213036 P := by
  ext p
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · intro hp
    have := w382609.w130611 S hp (-b)
    have e1 : P + S.const K b + S.const K (-b) = P := by rw [map_neg, add_neg_cancel_right]
    have e2 : p + S.const S.E (-b) = -b + p := by rw [w543022, add_comm]
    rw [e1, e2] at this
    exact this
  · intro hp
    have := w382609.w130611 S hp b
    have e : -b + p + S.const S.E b = p := by rw [w543022]; abel
    rw [e] at this
    exact this

private theorem w830900 (F : IntermediateField S.E K) {n : Type} (v : n → K) (w573381 : ∀ s, v s ∈ F)
    (p : MvPolynomial n S.k) : aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (w573381 i)

private theorem w261096 {Q : S.G.v294081 K} {x ξ : Fin (S.r + 1) → K} (hx : Q.v753664 x)
    (c : S.G.v294081 S.E) {b : Fin (S.r + 1)} (hξ : (Q - S.const K c).v753664 ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) ≤ IntermediateField.adjoin S.E (Set.range x) := by
  let F := IntermediateField.adjoin S.E (Set.range x)
  have hc := S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (v294081.w627354 c)
  obtain ⟨j, l, hjl⟩ := S.G.complete K Q (S.const K c) _ _ hx hc
  let w := fun m => aeval (Sum.elim x fun l => (IsScalarTower.toAlgHom S.k S.E K) (c.1.rep l)) (S.G.law j m)
  have hw : (Q - S.const K c).v753664 w := S.G.sound K Q (S.const K c) _ _ hx hc j l hjl
  have w631577 : ∀ m, w m ∈ F := fun m => w830900 S F _ (by
    rintro (s | s)
    · exact IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    · simpa using F.algebraMap_mem (c.1.rep s)) _
  obtain ⟨u, -, w957550⟩ := hw.w317189 hξ
  have hu : u = (w b)⁻¹ := by
    have := congrFun w957550 b
    simp only [hb, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, rfl⟩
  rw [w957550, Pi.smul_apply, smul_eq_mul, hu]
  exact mul_mem (inv_mem (w631577 b)) (w631577 m)

theorem w594019 (P : S.G.v294081 K) (b : S.G.v294081 S.E) :
    b ∈ S.w885065 P ↔ ∀ p ∈ S.w213036 P, p + b ∈ S.w213036 P := by
  change b +ᵥ S.w213036 P = S.w213036 P ↔ _
  constructor
  · intro hb p hp
    rw [← hb, add_comm]
    exact Set.vadd_mem_vadd_set hp
  · intro h
    have hsub : b +ᵥ S.w213036 P ⊆ S.w213036 P := by
      rintro _ ⟨p, hp, rfl⟩
      change b + p ∈ S.w213036 P
      rw [add_comm]
      exact h p hp
    have h1 : P.w440010 S.E (P + S.const K b) := by
      rw [← w382609.w223748]
      intro q e hq w307406
      refine (w382609.w223748 S (P + S.const K b) (P + S.const K b)).2 (fun q e hq h0 => h0) q e hq
        fun p hp => w307406 p (hsub ?_)
      rwa [← w149171]
    obtain ⟨w277002, ξ, x, w704338, hpx, w554500, hxc, -⟩ := h1.w196662 S.homogeneous
    have hle := w261096 S hpx b (by rw [add_sub_cancel_right]; exact w704338) w554500.2.1
    have h2 : (P + S.const K b).w440010 S.E P := h1.w025440 w704338 hpx w554500.2.1 hxc.2.1
      (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle))
    refine Set.Subset.antisymm hsub fun p hp => ?_
    rw [← w149171]
    exact h2.trans hp

theorem v129616.w428862 {P : S.G.v294081 K} (h : S.v129616 P) :
    ∃ τ : Multiplicative (S.w885065 P) →* (K ≃ₐ[S.E] K), ∀ b : S.w885065 P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  have w217862 : ∀ b : S.w885065 P, P.w440010 S.E (P + S.const K b) ∧ (P + S.const K b).w440010 S.E P := by
    intro b
    have hl : S.w213036 (P + S.const K b) = S.w213036 P := by
      rw [w149171]
      exact AddAction.mem_stabilizer_iff.1 b.2
    refine ⟨?_, ?_⟩
    · rw [← w382609.w223748, ← hl, w382609.w223748]
      exact fun q e hq h0 => h0
    · rw [← w382609.w223748, hl, w382609.w223748]
      exact fun q e hq h0 => h0
  choose F hF using fun b => w382609.v129616.w026673 S h (w217862 b).1 (w217862 b).2
  have hcomp : ∀ b c, (F b).comp (F c) = F (b + c) := fun b c => w382609.v129616.v970391 S h (by
    have e : ((F b).comp (F c)).restrictScalars S.k = ((F b).restrictScalars S.k).comp ((F c).restrictScalars S.k) :=
      rfl
    rw [e, ← S.G.v708928, hF c, map_add, hF b, v562507, hF (b + c), AddSubgroup.coe_add, map_add, add_assoc])
  have w579418 : F 0 = AlgHom.id S.E K := w382609.v129616.v970391 S h (by
    rw [hF 0, v776495, AddSubgroup.coe_zero, map_zero, add_zero])
  let e : S.w885065 P → (K ≃ₐ[S.E] K) := fun b => AlgEquiv.ofAlgHom (F b) (F (-b))
    (by rw [hcomp, add_neg_cancel, w579418]) (by rw [hcomp, neg_add_cancel, w579418])
  refine ⟨{ toFun := fun b => e b.toAdd, map_one' := ?_, map_mul' := ?_ }, fun b => hF b⟩
  · ext x
    show F 0 x = x
    rw [w579418]
    rfl
  · intro b c
    ext x
    show F (b.toAdd + c.toAdd) x = F b.toAdd (F c.toAdd x)
    rw [← hcomp]
    rfl

end w387988.w430892.w192698.w686111
