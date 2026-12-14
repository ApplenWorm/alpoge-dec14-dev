module
public import P.M71027

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F k' E k'' G : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F] [Field k']
  [IsAlgClosed k'] [Field E] [Algebra k' E] [w523590 k' E] [Field k''] [IsAlgClosed k''] [Field G]
  [Algebra k'' G] [w523590 k'' G]

omit [IsAlgClosed k] [w523590 k F] in
theorem w871756 (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L] (t : F) :
    FiniteDimensional k⟮t⟯ L ↔ FiniteDimensional k⟮algebraMap F L t⟯ L := by
  have h : k⟮t⟯.map (IsScalarTower.toAlgHom k F L) = k⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e := ((k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).trans (equivOfEq h)).toRingEquiv
  refine ⟨fun _ => Module.Finite.of_equiv_equiv e (RingEquiv.refl L) (RingHom.ext fun _ => rfl),
    fun _ => Module.Finite.of_equiv_equiv e.symm (RingEquiv.refl L) (RingHom.ext fun x => ?_)⟩
  obtain ⟨x, rfl⟩ := e.surjective x
  simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
  rfl

theorem v838904.v939934 {m : v838904 k F k' E} (h : m.v957260 = 1) : m.v961944 ∧ Function.Bijective m.v163401 ∧
    w236986 k F = w236986 k' E ∧ (∀ Q, m.pull (v749107 (m.v163401 Q)) = v749107 Q) ∧
    ∀ D, v750528 (m.pull D) = v750528 D := by
  classical
  have w368920 : m.v961944 := fun Q => by
    have s := m.w239548 (m.v163401 Q)
    have f := m.w467770 (m.v163401 Q)
    rw [h, show (∑ᶠ (Q') (_ : m.v163401 Q' = m.v163401 Q), m.e Q') = ∑ Q' ∈ f.toFinset, m.e Q' from
      finsum_mem_eq_finite_toFinset_sum _ f] at s
    have := Finset.single_le_sum (f := m.e) (s := f.toFinset) (fun i _ => (m.w126749 i).le)
      (show Q ∈ f.toFinset by simp)
    have := m.w126749 Q
    omega
  have inj : Function.Injective m.v163401 := fun Q Q' e => by
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 ((w368920.card (m.v163401 Q')).trans h)
    exact (Set.mem_singleton_iff.1 (ha.le e)).trans (Set.mem_singleton_iff.1 (ha.le rfl)).symm
  have w020667 := m.w425789.1 h
  have hh : ∀ D, v750528 (m.pull D) = v750528 D := fun D => by
    let j : w169090 D →+ w169090 (m.pull D) :=
      { toFun := fun f => ⟨m.φ f, (m.w463895 D f).2 f.2⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun a b => Subtype.ext (map_add _ _ _) }
    have w723868 : Function.Bijective j := ⟨fun a b e => Subtype.ext (m.φ.injective (congrArg Subtype.val e)),
      fun g => (w020667 g).elim fun f hf => ⟨⟨f, (m.w463895 D f).1 (hf ▸ g.2)⟩, Subtype.ext hf⟩⟩
    exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv m.σ (AddEquiv.ofBijective j w723868) m.σ.bijective
      fun r f => Subtype.ext (by
        change m.φ (r • f.1) = m.σ r • m.φ f.1
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, m.comm])).symm
  refine ⟨w368920, ⟨inj, m.w195690⟩, ?_, fun Q => Finsupp.ext fun Q' => ?_, hh⟩
  · obtain ⟨N, hN⟩ := w394388 (k := k') (F := E)
    refine (w541206.eq ⟨N, fun D hD => ?_⟩).symm
    have e : (m.pull D).degree = D.degree := by rw [m.w283569, h, Nat.cast_one, one_mul]
    rw [← hh, ← e]
    exact hN _ (e ▸ hD)
  · rw [m.w875580, w368920 Q', one_mul, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr inj.eq_iff rfl rfl

theorem v838904.w730389 {m n : v838904 k F k' E} (hσ : m.σ = n.σ) (h : {Q | m.v163401 Q = n.v163401 Q}.Infinite) :
    m = n := by
  refine v838904.ext (RingHom.ext fun f => ?_) hσ
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  by_contra c
  refine h ((((v926655 (k := k') ((map_ne_zero m.φ).2 hf)).union
    (v926655 (k := k') ((map_ne_zero n.φ).2 hf))).union
    (v926655 (k := k') (sub_ne_zero.2 c))).subset fun Q hQ => ?_)
  by_contra q
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at q
  have a := Q.w350113 q.1.1.le
  have b := Q.w350113 q.1.2.le
  rw [m.w201548, hσ, show m.v163401 Q = n.v163401 Q from hQ, ← n.w201548] at a
  have := Q.1.map_sub_lt a b
  rw [sub_sub_sub_cancel_right, q.2] at this
  exact this.false

theorem w523590.v121055 (L : IntermediateField k F) (hL : L ≠ ⊥) : w523590 k L := by
  obtain ⟨t, t1, t2⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hL)
  have tr : Transcendental k t := w148549.2 fun e => t2 (IntermediateField.mem_bot.2 e)
  have := (w871756 (k := k) F (⟨t, t1⟩ : L)).2 (w275895 tr)
  exact ⟨⟨t, t1⟩, (transcendental_algebraMap_iff (algebraMap L F).injective).1 tr,
    Module.Finite.of_injective (IsScalarTower.toAlgHom _ L F).toLinearMap (algebraMap L F).injective⟩

omit [IsAlgClosed k] in
theorem w523590.ext (L : Type) [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [FiniteDimensional F L] : w523590 k L := by
  obtain ⟨t, t1, t2⟩ := w523590.ex (k := k) (F := F)
  exact ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 t1,
    (w871756 L t).1 (Module.Finite.trans F L)⟩

end w563048.V

end
