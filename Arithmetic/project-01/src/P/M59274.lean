import P.M69038

set_option autoImplicit false
noncomputable section
namespace w803620.w232366
open IntermediateField Set GT
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem w091139 [Algebra k Ω] [Algebra k R] (h : w703009 k Ω) {S : Finset R} (ψ : Algebra.adjoin k (S : Set R) →ₐ[k] Ω) : Nonempty (Algebra.adjoin k (S : Set R) →ₐ[k] k) := by
  obtain ⟨T, e⟩ := ((Subalgebra.fg_top _).2 (Subalgebra.fg_adjoin_finset (R := k) S)).map ψ
  exact (h T).map fun χ => χ.comp (ψ.codRestrict _ fun x => e.ge ⟨x, trivial, rfl⟩)
theorem w580838 [Algebra k Ω] [Algebra k R] (j : R →ₐ[k] Ω) (h : w703009 k Ω) : w703009 k R := fun _ => w091139 h (j.comp (Subalgebra.val _))
theorem w692416 [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (a : w703009 k Ω) (b : w703009 Ω R) : w703009 k R := fun S => by
  obtain ⟨φ⟩ := b S
  have m : ∀ x : Algebra.adjoin k (S : Set R), algebraMap _ R x ∈ Algebra.adjoin Ω (S : Set R) := fun x =>
    (Algebra.adjoin_le Algebra.subset_adjoin : Algebra.adjoin k (S : Set R) ≤ (Algebra.adjoin Ω (S : Set R)).restrictScalars k) x.2
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set R) →+* Algebra.adjoin Ω (S : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(algebraMap _ R).codRestrict _ m, fun c => Subtype.ext (IsScalarTower.algebraMap_apply k Ω R c)⟩
  exact w091139 a ⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩
theorem w154924 [Algebra Ω R] (h : w703009 Ω R) : v775441 Ω R := fun a al => by
  obtain ⟨φ⟩ := h {a}
  obtain ⟨b, e⟩ : ∃ b : Algebra.adjoin Ω (({a} : Finset R) : Set R), (Subalgebra.val _) b = a := ⟨⟨a, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_singleton_self a))⟩, rfl⟩
  have z : Polynomial.aeval b (minpoly Ω a) = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply (Subalgebra.val _) b _).symm.trans ((congrArg (Polynomial.aeval · (minpoly Ω a)) e).trans (minpoly.aeval Ω a)))
  have r : (minpoly Ω a).IsRoot (φ b) := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval, Polynomial.aeval_algHom_apply, z, map_zero]
  exact mem_bot.2 (minpoly.mem_range_of_degree_eq_one Ω a (Polynomial.degree_eq_one_of_irreducible_of_root (minpoly.irreducible al.isIntegral) r))

theorem v784864 (pow : w896348) (w548667 : w664009) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (w283160 : ∀ (W : Type) [Field W] [Algebra k W], w909576 k W → w703009 k W → Algebra.IsAlgebraic k W) (a : w703009 k Ω) (b : w703009 Ω R) (g : w909576 Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := w548667 k Ω R (w154924 b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, w327204, al⟩ := h (n + 1) n.le_succ L ι p
  have w := w283160 W w327204 (w580838 W.val (w692416 a ((pow.2 Ω R g.1 (w154924 b) L _ ι p).2.2.1 b)))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem w024099 (pow : w803620.w896348) (w548667 : w803620.w664009) (w283160 : w803620.w384032) : w803620.w392738 := by
  intro Ω R _ _ _ _ _ a b
  refine ⟨w154924 b, fun C g => eq_bot_iff.2 fun x m => w154924 b x (((v784864 pow w548667 (fun W _ i => ?_) a (w580838 C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact w283160 W
end w803620.w232366
