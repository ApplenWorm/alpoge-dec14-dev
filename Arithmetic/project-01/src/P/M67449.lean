import Mathlib

namespace w341306.w764516
open Module
variable {K : Type} [Field K] [NumberField K]
theorem fin (A : AddSubgroup K) {m : ℕ} (m0 : 0 < m) : Finite (A ⧸ (nsmulAddMonoidHom (α := A) m).range) := by
  by_contra! h
  have : NeZero m := ⟨m0.ne'⟩
  choose x e using fun i : Fin (m ^ finrank ℚ K + 1) => QuotientAddGroup.mk_surjective (Infinite.natEmbedding (A ⧸ (nsmulAddMonoidHom (α := A) m).range) i)
  let Λ := Submodule.span ℤ (Set.range x)
  have : Module.Finite ℤ Λ := .span_of_finite ℤ (Set.finite_range x)
  let b := finBasis ℤ Λ
  have r : finrank ℤ Λ ≤ finrank ℚ K := by
    simpa using ((LinearIndependent.iff_fractionRing ℤ ℚ).1 (b.linearIndependent.map' (A.subtype.toIntLinearMap ∘ₗ Λ.subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)))).fintype_card_le_finrank
  obtain ⟨i, j, n, u⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i l => (b.equivFun ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ l : ZMod m))
    (by simpa using Nat.pow_le_pow_right m0 r)
  choose z w using fun l => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun u l)
  refine n (Fin.ext ((Infinite.natEmbedding _).injective ((e i).symm.trans (Eq.trans (QuotientAddGroup.eq.2 ⟨(b.equivFun.symm z).1, ?_⟩) (e j)))))
  have : m • b.equivFun.symm z = ⟨x j, Submodule.subset_span ⟨j, rfl⟩⟩ - ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩ := b.equivFun.injective (by
    rw [map_nsmul, map_sub, b.equivFun.apply_symm_apply]
    exact funext fun l => (nsmul_eq_mul _ _).trans (w l).symm)
  exact (congrArg Subtype.val this).trans (sub_eq_neg_add _ _)
theorem v044035 {n t : ℕ} {O : Type} [CommRing O] [Algebra O K] (R : Subalgebra O K) (t0 : 0 < t) : ∃ T : Finset (GL (Fin n) K), ∀ g : GL (Fin n) K,
    (∀ i j, (t : K) * g.val i j ∈ R ∧ (t : K) * (g⁻¹).val i j ∈ R) → ∃ g₀ ∈ T, ∃ u : GL (Fin n) R, g.val = g₀.val * u.val.map (algebraMap _ K) := by
  let A := R.toSubring.toAddSubgroup
  have := fin A (Nat.mul_pos t0 t0)
  let c : {g : GL (Fin n) K // ∀ i j, (t : K) * g.val i j ∈ R ∧ (t : K) * (g⁻¹).val i j ∈ R} → Fin n → Fin n → A ⧸ (nsmulAddMonoidHom (α := A) (t * t)).range :=
    fun g i j => QuotientAddGroup.mk ⟨_, (g.2 i j).1⟩
  have k : ∀ g g', c g = c g' → ∃ u : Matrix (Fin n) (Fin n) R, (algebraMap R K).mapMatrix u = (g.1⁻¹ * g'.1).val := fun g g' e => by
    choose z w using fun i j => QuotientAddGroup.eq.1 (congrFun (congrFun e i) j)
    have v : g'.1.val = g.1.val + (t : K) • Matrix.of fun i j => (z i j : K) := Matrix.ext fun i j => mul_left_cancel₀ (Nat.cast_ne_zero.2 t0.ne' : (t : K) ≠ 0) (by
      have : (t * t) • (z i j : K) = -(t * g.1.val i j) + t * g'.1.val i j := congrArg Subtype.val (w i j)
      simp only [nsmul_eq_mul, Nat.cast_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at this ⊢
      linear_combination -this)
    refine ⟨1 + (Matrix.of fun i j => ⟨_, (g.2 i j).2⟩) * Matrix.of fun i j => ⟨_, (z i j).2⟩, ?_⟩
    rw [map_add, map_one, map_mul, Units.val_mul, v, mul_add, Units.inv_mul, mul_smul_comm, ← smul_mul_assoc]
    rfl
  refine ⟨(Set.finite_range fun q => (Set.rangeSplitting c q).1).toFinset, fun g h => ⟨_, (Set.Finite.mem_toFinset _).2 ⟨⟨_, ⟨g, h⟩, rfl⟩, rfl⟩, ?_⟩⟩
  have e := Set.apply_rangeSplitting c ⟨_, ⟨g, h⟩, rfl⟩
  obtain ⟨u, p⟩ := k _ _ e
  obtain ⟨u', p'⟩ := k _ _ e.symm
  have i : Function.Injective (algebraMap R K).mapMatrix := Matrix.map_injective (m := Fin n) (n := Fin n) Subtype.val_injective
  refine ⟨⟨u, u', i ?_, i ?_⟩, ?_⟩
  · rw [map_mul, map_one, p, p', ← Units.val_mul]; simp
  · rw [map_mul, map_one, p, p', ← Units.val_mul]; simp
  · exact (Units.mul_inv_cancel_left _ _).symm.trans (congrArg _ p.symm)
end w341306.w764516
