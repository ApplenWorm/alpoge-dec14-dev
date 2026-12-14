import P.M86899
import P.M59274
import P.M27013
import P.M11368

set_option autoImplicit false
noncomputable section
namespace w258468.w232366.w693258
open IntermediateField Set GT w803620
open w803620.w232366 (w580838 w154924)
variable {k Ω R : Type} [Field k] [Field Ω] [Field R]

theorem hom {W : Type} [Field W] [Algebra k W] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] (j : W →ₐ[k] R) (b : w703009 Ω R) (S : Finset W) :
    Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω) := by
  classical
  obtain ⟨T, t⟩ : ∃ T : Finset R, ∀ s ∈ S, j s ∈ T := ⟨S.image j, fun _ => Finset.mem_image_of_mem j⟩
  obtain ⟨φ⟩ := b T
  have l : Algebra.adjoin k (S : Set W) ≤ ((Algebra.adjoin Ω (T : Set R)).restrictScalars k).comap j := Algebra.adjoin_le fun s h => Algebra.subset_adjoin (R := Ω) (s := (T : Set R)) (t s h)
  obtain ⟨f, e⟩ : ∃ f : Algebra.adjoin k (S : Set W) →+* Algebra.adjoin Ω (T : Set R), ∀ c, f (algebraMap k _ c) = algebraMap Ω _ (algebraMap k Ω c) :=
    ⟨(j.toRingHom.comp (algebraMap _ W)).codRestrict _ fun x => l x.2, fun c => Subtype.ext ((j.commutes c).trans (IsScalarTower.algebraMap_apply k Ω R c))⟩
  exact ⟨⟨φ.toRingHom.comp f, fun c => (congrArg φ (e c)).trans (φ.commutes _)⟩⟩

theorem v784864 (pow : w896348) (w548667 : w664009) [CharZero k] [CharZero Ω] [Algebra k Ω] [Algebra Ω R]
    (w283160 : ∀ (W : Type) [Field W] [Algebra k W], w909576 k W → (∀ S : Finset W, Nonempty (Algebra.adjoin k (S : Set W) →ₐ[k] Ω)) → Algebra.IsAlgebraic k W)
    (b : w703009 Ω R) (g : w909576 Ω R) : Algebra.IsAlgebraic Ω R := by
  let _ : Algebra k R := ((algebraMap Ω R).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω R := .of_algebraMap_eq' rfl
  obtain ⟨n, h⟩ := w548667 k Ω R (w154924 b) g
  obtain ⟨L, _, _, ι, p⟩ := pow.1 Ω R g.1 (Fin (n + 1))
  let _ : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨W, w327204, al⟩ := h (n + 1) n.le_succ L ι p
  have w := w283160 W w327204 (hom W.val ((pow.2 Ω R g.1 (w154924 b) L _ ι p).2.2.1 b))
  have := isAlgebraic_adjoin (K := Ω) (S := (W : Set L)) fun x m => (((w.1 ⟨x, m⟩).algHom W.val).tower_top Ω).isIntegral
  have := Algebra.IsAlgebraic.trans Ω (adjoin Ω (W : Set L)) L
  exact .of_injective (ι 0) (ι 0).injective

theorem w024099 (w573453 : w258468.w865545) (lc : w258468.w205746) (pow : w896348) (w548667 : w664009) [CharZero Ω] [Algebra Ω R] {E : ℕ → ℕ} (a : w258468.w805659 Ω E) (b : w703009 Ω R) :
    v775441 Ω R ∧ ∀ C : IntermediateField Ω R, w909576 Ω C → C = ⊥ := by
  refine ⟨w154924 b, fun C g => eq_bot_iff.2 fun x m => w154924 b x (((v784864 (k := ℚ) pow w548667 (fun W _ i => ?_) (w580838 C.val b) g).1 ⟨x, m⟩).algHom C.val)⟩
  have := charZero_of_injective_algebraMap (algebraMap ℚ W).injective
  obtain rfl := Subsingleton.elim i DivisionRing.toRatAlgebra
  exact fun g h => lc E W g (w573453 E W Ω h a)

theorem _root_.w258468.w232366.w751425 (w573453 : w258468.w865545) (lc : w258468.w205746) (pow : w803620.w896348) (sub : w803620.w456900) (w670872 : w803620.w994896) (w548667 : w803620.w664009) : w258468.w881521 := by
  intro E Ω F L _ _ _ _ _ _ _ _ ac pt U hU ν _ ξ top h W gt
  obtain ⟨K, M, _, _, _, _, _, _, j, C, φ, fg, pc, hl, hφ⟩ := w648632.v044035 U hU ξ top h
  obtain ⟨j', h1, h2⟩ := w465195.w057779 j hl C
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨φ'⟩ : Nonempty (L →ₐ[F] adjoin F (j '' C)) := ⟨φ.codRestrict (adjoin F (j '' C)).toSubalgebra hφ⟩
  have s := w024099 w573453 lc pow w548667 pt pc
  have t : adjoin F (range (W.equivMap φ' : W →ₐ[F] W.map φ')) = ⊤ :=
    top_le_iff.1 fun a _ => subset_adjoin F _ ((W.equivMap φ').surjective a)
  have g' : w909576 F (W.map φ') := sub F F (W.map φ') W _ gt (w465195.w077518 _ t gt.1) (w465195.w735673 _ t)
  obtain ⟨C', g, le⟩ := w670872 Ω F _ C j' ac (w465195.w511741 C fg) s.1 ⟨h1, h2⟩ _ g'
  rw [s.2 C' g] at le
  have b : adjoin F (j' '' (⊥ : IntermediateField Ω C)) ≤ ⊥ := adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, rfl⟩ := mem_bot.1 ha
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply Ω F]
    exact IntermediateField.algebraMap_mem _ _)
  refine le_bot_iff.1 fun w hw => ?_
  obtain ⟨c, e⟩ := mem_bot.1 (b (le ⟨w, hw, rfl⟩))
  exact mem_bot.2 ⟨c, φ'.injective ((φ'.commutes c).trans e)⟩

end w258468.w232366.w693258
