import P.M91164
import P.M24192

set_option autoImplicit false
noncomputable section
namespace w228282.w018871
open w810138 Matrix w228282.w753698 w228282.LT.w605654 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g₁ r₁ g r : ℕ}

theorem w032830 (A A' : v460876 (g₁ + r₁) ℚ) (B B' : v460876 (g + r) ℚ) : ⁅w496204 A B, w496204 A' B'⁆ = w496204 ⁅A, A'⁆ ⁅B, B'⁆ := by
  rw [Ring.lie_def, w600590, w600590, w097241]; rfl
theorem w969021 (h4 : w781981) {s : w300491 (g₁ + r₁)} {T : w300491 (g + r)} (h : w228578 s T ∈ w982834 _ _)
    (P : v460876 (g₁ + r₁) ℚ → v460876 (g + r) ℚ → Prop) (p0 : P 0 0)
    (pa : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B') ∧ P ⁅A, A'⁆ ⁅B, B'⁆)
    (w603763 : ∀ (c : ℚ) A B, P A B → P (c • A) (c • B)) (w605533 : ∀ f : ℂ →ₗ[ℚ] ℚ, P ((w779923 s).map f) ((w779923 T).map f)) :
    ∀ Z ∈ v804134 (w228578 s T), ∃ A B, P A B ∧ Z = w496204 A B := by
  let 𝔥 : Lie ((g₁ + g) + (r₁ + r)) :=
    { carrier := {Z | ∃ A B, P A B ∧ Z = w496204 A B}
      zero_mem' := ⟨0, 0, p0, w649876.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).1, w682522 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, B, a, rfl⟩
        exact ⟨_, _, w603763 c _ _ a, w410701 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, B, a, rfl⟩ ⟨A', B', b, rfl⟩
        exact ⟨_, _, (pa _ _ _ _ a b).2, w032830 ..⟩ }
  have k : v804134 (w228578 s T) ≤ 𝔥 := sInf_le (w101330.2 fun f => ⟨_, _, w605533 f, by
    rw [w787954 h4 s T h, w360105 _ f.map_zero]⟩)
  exact fun Z w512847 => k w512847

theorem w059855 (s : w300491 (g₁ + r₁)) (T : w300491 (g + r)) (A : v460876 (g₁ + r₁) ℂ) (B : v460876 (g + r) ℂ) :
    ev (w228578 s T) (w496204 A B) = w228578 (ev s A) (ev T B) := by
  have h : -w228578 s T = w228578 (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [w544487, add_neg_cancel, add_neg_cancel, w286410, fromBlocks_zero]; rfl)
  simp only [w362701, h, w034272, w522822, w544487]
theorem w762152 {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (U : Submodule ℂ X) (π : X →ₗ[ℂ] V) (ι : W →ₗ[ℂ] X) (hι : Function.Injective ι)
    (K : Submodule ℂ W) (h : U ⊓ LinearMap.ker π = K.map ι) : finrank ℂ U = finrank ℂ (U.map π) + finrank ℂ K := by
  rw [← LinearMap.finrank_range_add_finrank_ker (π.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    (Submodule.equivMapOfInjective ι hι K).finrank_eq, ← h, ← Submodule.finrank_map_subtype_eq U,
    Submodule.map_comap_subtype]
def v381367 (g₁ r₁ g r : ℕ) : w300491 (g₁ + r₁) × w300491 (g + r) →ₗ[ℂ] w300491 ((g₁ + g) + (r₁ + r)) where
  toFun p := w228578 p.1 p.2
  map_add' p q := (w544487 ..).symm
  map_smul' c p := by
    show reindex _ _ _ = reindex _ _ (c • fromBlocks p.1 0 0 p.2)
    rw [fromBlocks_smul, smul_zero, smul_zero]; rfl
def v527400 (g₁ r₁ g r : ℕ) : w300491 ((g₁ + g) + (r₁ + r)) →ₗ[ℂ] w300491 (g₁ + r₁) where
  toFun X := X.submatrix (fun i => w573246 g₁ r₁ g r (.inl i)) fun i => w573246 g₁ r₁ g r (.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem w747830 (a : w300491 (g₁ + r₁)) (b : w300491 (g + r)) : v527400 g₁ r₁ g r (w228578 a b) = a := by
  ext i j
  show w228578 a b (w573246 g₁ r₁ g r (.inl i)) (w573246 g₁ r₁ g r (.inl j)) = a i j
  simp [w228578]

theorem w877959 (l : w326116) : w625614 := by
  intro g₁ r₁ g r s hs T hT
  have h := (w505129 s T).2 ⟨hs, hT⟩
  have ad := ((l.w556812 _ _).2.2 _ h).1
  obtain ⟨𝔨, w456038, w475049, w303567⟩ := w865689 l.w751528 _ s T ad
  refine ⟨𝔨, w456038, w475049, ?_⟩
  have a := w969021 l.w751528 h (fun A _ => A ∈ v804134 s) (zero_mem _)
    (fun _ _ _ _ a b => ⟨add_mem a b, LieSubalgebra.lie_mem _ a b⟩) (fun c _ _ a => LieSubalgebra.smul_mem _ c a)
    (w101330.1 ((l.w556812 _ _).2.2 _ hs).1.2.2)
  have e : ∀ A B, ev (w228578 s T) (toC (w496204 A B)) = w228578 (ev s (toC A)) (ev T (toC B)) :=
    fun A B => w320275 A B ▸ w059855 s T _ _
  let 𝔥 : Lie (g₁ + r₁) :=
    { carrier := {A | ∃ B, w496204 A B ∈ v804134 (w228578 s T)}
      zero_mem' := ⟨0, by rw [w649876]; exact zero_mem _⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← w682522]; exact add_mem a b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, by rw [← w410701]; exact LieSubalgebra.smul_mem _ c a⟩
      lie_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [← w032830]; exact LieSubalgebra.lie_mem _ a b⟩ }
  have b : v804134 s ≤ 𝔥 := sInf_le (w101330.2 fun f => ⟨(w779923 T).map f, by
    rw [← w360105 _ f.map_zero, ← w787954 l.w751528 s T h]; exact w101330.1 ad.2.2 f⟩)
  have c : (w481299 (v804134 (w228578 s T)) (w228578 s T)).map (v527400 g₁ r₁ g r) = w481299 (v804134 s) s := by
    rw [w481299, Submodule.map_span, w481299]
    refine congrArg _ (Set.Subset.antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨Z, w512847, rfl⟩, rfl⟩
      obtain ⟨A, B, a1, rfl⟩ := a Z w512847
      exact ⟨A, a1, ((congrArg _ (e A B)).trans (w747830 _ _)).symm⟩
    · rintro _ ⟨A, hA, rfl⟩
      obtain ⟨B, hB⟩ := b hA
      exact ⟨_, ⟨_, hB, rfl⟩, (congrArg _ (e A B)).trans (w747830 _ _)⟩
  have d : w481299 (v804134 (w228578 s T)) (w228578 s T) ≤ LinearMap.range (v381367 g₁ r₁ g r) := Submodule.span_le.2 (by
    rintro _ ⟨Z, w512847, rfl⟩
    obtain ⟨A, B, -, rfl⟩ := a Z w512847
    exact ⟨(_, _), (e A B).symm⟩)
  have := w762152 (w481299 (v804134 (w228578 s T)) (w228578 s T)) (v527400 g₁ r₁ g r) (v381367 g₁ r₁ g r ∘ₗ LinearMap.inr ℂ _ _)
    (fun x y h => (fromBlocks_inj.1 ((reindex _ _).injective h)).2.2.2) (w481299 𝔨 T) (le_antisymm (fun X ⟨x1, w838305⟩ => by
      obtain ⟨⟨u, v⟩, rfl⟩ := d x1
      obtain rfl : u = 0 := (w747830 u v).symm.trans w838305
      exact ⟨v, (w303567 v).2 x1, rfl⟩) (by
      rintro _ ⟨v, w573381, rfl⟩
      exact ⟨(w303567 v).1 w573381, w747830 0 v⟩))
  rw [c] at this
  exact this

end w228282.w018871
