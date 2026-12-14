module
public import P.M37235
public import P.M04533
public import P.M24059

@[expose] public section

noncomputable section
namespace w387988.w430892.w334195
open w473788

theorem w665504 {S : w192698} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] {W : S.G.v294081 L}
    {b b' : Fin (S.r + 1)} {y y' : Fin (S.r + 1) → L} (hy : W.v753664 y) (hy' : W.v753664 y') (hb : S.ω.w402805 b y)
    (hb' : S.ω.w402805 b' y') :
    IntermediateField.adjoin S.E (Set.range y) = IntermediateField.adjoin S.E (Set.range y') := by
  have key : ∀ {c : Fin (S.r + 1)} {z z' : Fin (S.r + 1) → L}, W.v753664 z → W.v753664 z' → S.ω.w402805 c z →
      IntermediateField.adjoin S.E (Set.range z) ≤ IntermediateField.adjoin S.E (Set.range z') := by
    intro c z z' hz hz' hc
    obtain ⟨u, -, hzu⟩ := hz'.w317189 hz
    have hu : u = (z' c)⁻¹ := by
      have := congrFun hzu c
      simp only [hc.2.1, Pi.smul_apply, smul_eq_mul] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨l, rfl⟩
    rw [hzu, Pi.smul_apply, smul_eq_mul, hu]
    exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩))
      (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)
  exact le_antisymm (key hy hy' hb) (key hy' hy hb')

theorem w040708 {S : w192698} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] (δ : S.G.v294081 L) {H : AddSubgroup (S.G.v294081 S.E)} (h : S.w213036 δ = H) :
    v140306 H := by
  have w005232 : ∀ p : S.G.v294081 S.E, S.w785189 (H : Set (S.G.v294081 S.E)) p → p ∈ H := by
    intro p hp
    rw [← h] at hp
    have hp' : p ∈ S.w213036 δ := (w192698.w382609.w223748 S δ p).1 hp
    rwa [h] at hp'
  obtain ⟨b, y, hb, hy⟩ := v294081.w940428 S.homogeneous δ
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1
    ((w736352.w687823 S.E y).trans_lt Cardinal.natCast_lt_aleph0)
  have hδ : S.w785189 (H : Set (S.G.v294081 S.E)) δ := by
    rw [← h]
    exact (w192698.w382609.w223748 S δ δ).2 fun _ _ _ h0 => h0
  refine w366495.w148037 S H w005232 (d := d) ?_ hδ hy hb hd.ge H h
  intro L' _ _ _ _ W hW b' y' hy' hb'
  rw [← h, w192698.w382609.w223748] at hW
  obtain ⟨c, ξ, x, hξ, hx, w554500, hxc, hrel⟩ := hW.w196662 S.homogeneous
  rw [← hd, w665504 hy' hx hb' hxc, w665504 hy hξ hb w554500]
  exact w578328.w687843 ξ x hrel

end w387988.w430892.w334195
