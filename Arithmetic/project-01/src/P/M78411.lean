module
public import P.M07974
public import P.M16519
public import P.M03213

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 w439130.v587466 Fintype
open scoped Nat

variable {g M : ℕ}

private def w465463 (g M : ℕ) : Subalgebra ℚ (w034115 g) where
  carrier := {F | algebraMap (w034115 g) (w951984 g) F ∈ w868461 g M}
  mul_mem' {a b} ha hb := by
    change algebraMap (w034115 g) (w951984 g) (a * b) ∈ w868461 g M
    rw [map_mul]
    exact mul_mem ha hb
  add_mem' {a b} ha hb := by
    change algebraMap (w034115 g) (w951984 g) (a + b) ∈ w868461 g M
    rw [map_add]
    exact add_mem ha hb
  algebraMap_mem' q := by
    change algebraMap (w034115 g) (w951984 g) (algebraMap ℚ (w034115 g) q) ∈ w868461 g M
    rw [← IsScalarTower.algebraMap_apply, eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q

private theorem w752727 {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n] (L : Subfield K)
    (A : Matrix n n K) (hA : ∀ i j, A i j ∈ L) : A.det ∈ L := by
  set B : Matrix n n L := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have h : A = L.subtype.mapMatrix B := by
    ext i j
    rfl
  rw [h, ← RingHom.map_det]
  exact B.det.2

theorem w331399 (h : w131898 g M) :
    (w407475 g M : Set (w951984 g)) ⊆ w868461 g M := by
  obtain ⟨-, -, -, -, w592256, -, -, w062432, -⟩ := h
  obtain ⟨⟨f₀, hf₀⟩, -⟩ := w426699 w062432
  obtain ⟨D, -, w971667, hchain⟩ := w025950 w592256 hf₀
  have hgen : ∀ o : Option (w935068 g M ⊕ Frame g M ⊕ (Fin g → w935068 g M)), algebraMap (w034115 g) (w951984 g)
      (o.elim (algebraMap ℂ (w034115 g) (w794249 M))
        (Sum.elim (w252331 M) (Sum.elim (w725268 M) (w829896 M)))) ∈ w868461 g M :=
    fun o => Subfield.subset_closure ⟨o, rfl⟩
  have hle : w666587 g M ≤ w465463 g M := by
    refine sInf_le ⟨hgen none, fun c => hgen (some (.inl c)), fun E => hgen (some (.inr (.inr E))), ?_⟩
    intro F hF f i
    set F' : w594081 g → w034115 g := Function.update (fun s => w252331 M (f s)) i F
    have hF' : ∀ s, algebraMap (w034115 g) (w951984 g) (F' s) ∈ w868461 g M := by
      intro s
      by_cases hs : s = i
      · subst hs
        simp only [F', Function.update_self]
        exact hF
      · simpa [F', Function.update_of_ne hs] using hgen (some (.inl (f s)))
    show algebraMap (w034115 g) (w951984 g) (w637918 F') ∈ w868461 g M
    rw [← w772568]
    have w841431 : (Matrix.of fun a j : w594081 g =>
        w200425 a (algebraMap (w034115 g) (w951984 g) (F' j))) =
        (Matrix.of fun a k : w594081 g => w200425 a (w131093 M (f₀ k))) *
          Matrix.of fun k j : w594081 g => D k (algebraMap (w034115 g) (w951984 g) (F' j)) := by
      ext a j
      rw [Matrix.of_apply, hchain a _ (hF' j), Matrix.mul_apply]
      rfl
    rw [w841431, Matrix.det_mul]
    refine mul_mem ?_ (w752727 _ _ fun k j => w971667 k _ (hF' j))
    rw [show (Matrix.of fun a k : w594081 g => w200425 a (w131093 M (f₀ k))) =
      Matrix.of fun a k => w200425 a (algebraMap (w034115 g) (w951984 g) (w252331 M (f₀ k))) from rfl,
      w772568]
    exact hgen (some (.inr (.inl f₀)))
  rintro _ ⟨F, hF, rfl⟩
  exact hle hF

theorem w860766 : w231086 := by
  intro g M h x hx
  have hK : w165526 g M ≤ w868461 g M :=
    Subfield.closure_le.mpr (w331399 h)
  have w428092 : w868461 g M ≤
      (Subfield.closure (Set.range fun o => w918602 g M (.inl o))).comap (w415910 g) := by
    refine Subfield.closure_le.mpr ?_
    rintro _ ⟨o, rfl⟩
    change w415910 g (w874278 g M o) ∈ Subfield.closure (Set.range fun o => w918602 g M (.inl o))
    rw [w702187]
    exact Subfield.subset_closure ⟨o, rfl⟩
  exact w428092 (hK hx)

end w439130.w611278.w808686
