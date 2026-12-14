import Mathlib
set_option autoImplicit false

namespace w341306.w203788
open Polynomial Filter
theorem v798554 {L : Type} [Field L] {a : ℕ → L} (i : a.Injective) :
    ∃ (Ω : Type) (_ : Field Ω) (π : (ℕ → L) →+* Ω) (O : ValuationSubring Ω), (∀ c, π.comp (Pi.constRingHom ℕ L) c ∈ O) ∧ π a ∉ O := by
  obtain ⟨π, z⟩ : ∃ π : (ℕ → L) →+* Germ (hyperfilter ℕ : Filter ℕ) L, ∀ x, π x = 0 → ∀ᶠ m in hyperfilter ℕ, x m = 0 := ⟨Germ.coeRingHom _, fun x h => Germ.coe_eq.1 h⟩
  refine ⟨_, inferInstance, π, by_contra fun h => ?_⟩
  have m := (iInf_valuationSubring_superset (s := (π.comp (Pi.constRingHom ℕ L)).range)).le (Subring.mem_iInf.2 fun V => by_contra fun n => h ⟨V.1, fun c => V.2 (RingHom.mem_range_self _ c), n⟩)
  rw [Subring.closure_eq] at m
  obtain ⟨p, w097175, e⟩ := m
  obtain ⟨q, rfl⟩ := map_surjective _ (π.comp (Pi.constRingHom ℕ L)).rangeRestrict_surjective p
  have q0 : q ≠ 0 := fun o => w097175.ne_zero (by rw [o, Polynomial.map_zero])
  rw [eval₂_map] at e
  refine ((q.finite_setOf_isRoot q0).preimage i.injOn).notMem_hyperfilter ((z _ ((hom_eval₂ q _ π a).trans e)).mono fun m u => ?_)
  exact (hom_eval₂ q (Pi.constRingHom ℕ L) (Pi.evalRingHom (fun _ => L) m) a).symm.trans u
theorem fin {L : Type} [Field L] {n : ℕ} {S : Set (GL (Fin n) L)} (h : ∀ (Γ : GL (Fin n) (ℕ → L)) i j, (∀ m, ∃ g ∈ S, Γ.val.map (Pi.evalRingHom (fun _ => L) m) = g.val) →
    ¬ (Γ.val i j).Injective) : S.Finite := by
  refine .of_finite_image (f := Units.val) ((Set.Finite.pi' fun i => Set.Finite.pi' (t := fun j => (fun g : GL (Fin n) L => g.val i j) '' S) fun j => by_contra fun o => ?_).subset ?_)
    Units.val_injective.injOn
  · choose g m e using fun t => (Set.Infinite.natEmbedding _ o t).2
    have u : ∀ x y : ℕ → GL (Fin n) L, (∀ t, x t * y t = 1) → (Matrix.of fun i j t => (x t).val i j) * (Matrix.of fun i j t => (y t).val i j) = 1 := fun x y w => by
      ext i j t
      have : (x t * y t).val i j = (1 : GL (Fin n) L).val i j := by rw [w t]
      rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply] at this
      simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply] using this
    exact h ⟨_, _, u g (fun t => (g t)⁻¹) fun _ => mul_inv_cancel _, u (fun t => (g t)⁻¹) g fun _ => inv_mul_cancel _⟩ i j (fun t => ⟨g t, m t, rfl⟩)
      fun s t q => (Set.Infinite.natEmbedding _ o).injective (Subtype.ext ((e s).symm.trans (q.trans (e t))))
  · rintro _ ⟨g, m, rfl⟩ i j
    exact ⟨g, m, rfl⟩
end w341306.w203788
