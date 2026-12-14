module

public import P.M66984
public import P.M70407

@[expose] public section

noncomputable section
namespace w357961.w080701
open v747052 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} (O : M.Sub Unit)

def v500975 : M.W →ₗ[K] (w904492.v728589 ⊤ O le_top).W where
  toFun w := Submodule.Quotient.mk ⟨fun _ => w, trivial⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem w576980 : Function.Surjective (v500975 O) := fun y => by
  obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨x (), rfl⟩

variable {O}

theorem w683991 {w : M.W} : v500975 O w = 0 ↔ (fun _ => w) ∈ O.1 := Submodule.Quotient.mk_eq_zero _

theorem w302327 {f : M.tov747052.w775052} (hf : Stab f O) {w : M.W} (hw : v500975 O w = 0) : v500975 O (f.1 w) = 0 :=
  w683991.2 (hf ⟨_, w683991.1 hw, rfl⟩)

theorem w243347 {ι : Type} [Fintype ι] {S : M.Sub ι} {y} :
    y ∈ (v163401 ⊤ O le_top ι S).1 ↔ ∃ x ∈ S.1, (fun i => v500975 O (x i)) = y := by
  have spec (x : ι → M.W) : (fun i => v500975 O (x i)) ∈ (v163401 ⊤ O le_top ι S).1 ↔ x ∈ (S ⊔ w264436 fun _ => O).1 := by
    have h := (w242266 ⊤ O le_top).choose_spec ι S fun p => x p.1
    rw [w800802, inf_top_eq] at h
    exact Iff.trans ⟨fun h => ⟨fun _ => trivial, h⟩, fun ⟨_, h⟩ => h⟩ h
  constructor
  · intro hy
    choose z hz using fun i => w576980 O (y i)
    obtain rfl : (fun i => v500975 O (z i)) = y := funext hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.v041526.1 ((spec z).1 hy)
    refine ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, w683991.2 ((w380618 _ b).1 hb i), add_zero]
  · rintro ⟨x, hx, rfl⟩
    exact (spec x).2 (Submodule.mem_sup_left hx)

theorem w746122 : v163401 ⊤ O le_top Unit ⊤ = ⊤ := top_le_iff.1 fun y _ => by
  obtain ⟨w, hw⟩ := w576980 O (y ())
  exact w243347.2 ⟨fun _ => w, trivial, funext fun _ => hw⟩

theorem w448424 {S T : M.Sub Unit} : v163401 ⊤ O le_top Unit S ≤ v163401 ⊤ O le_top Unit T ↔ S ≤ T ⊔ O := by
  constructor
  · intro h x hx
    obtain ⟨a, ha, e⟩ := w243347.1 (h (w243347.2 ⟨x, hx, rfl⟩))
    refine Sub.v041526.2 ⟨a, ha, x - a, (w683991 (w := x () - a ())).1 ?_, add_sub_cancel a x⟩
    rw [map_sub, congrFun e (), sub_self]
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := w243347.1 hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Sub.v041526.1 (h hx)
    refine w243347.2 ⟨a, ha, funext fun i => ?_⟩
    rw [Pi.add_apply, map_add, (w683991 (w := b i)).2 hb, add_zero]

theorem w146296 {J : Sort*} (A : J → M.Sub Unit) :
    v163401 ⊤ O le_top Unit (⨆ j, A j) = ⨆ j, v163401 ⊤ O le_top Unit (A j) := by
  refine le_antisymm ?_ (iSup_le fun j => (v163401 ⊤ O le_top Unit).mono (le_iSup A j))
  obtain ⟨T, hT⟩ := w318696 ⊤ O le_top Unit (⨆ j, v163401 ⊤ O le_top Unit (A j))
  rw [← hT, w448424]
  exact iSup_le fun j => w448424.1 (hT ▸ le_iSup (fun j => v163401 ⊤ O le_top Unit (A j)) j)

theorem w209937 (S : M.Sub Unit) : w322504.w553964 (v163401 ⊤ O le_top Unit S) ≤ w322504.w553964 S := by
  rw [w785871, w800802, inf_top_eq]
  exact sub_le_self _ (w322504.w847496 _)

theorem w608276 {f : M.tov747052.w775052} (hf : Stab f O) :
    ∃ g : (w904492.v728589 ⊤ O le_top).tov747052.w775052, ∀ w, g.1 (v500975 O w) = v500975 O (f.1 w) := by
  obtain ⟨s, hs⟩ := (v500975 O).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (w576980 O))
  have key : ∀ w, (v500975 O ∘ₗ f.1 ∘ₗ s) (v500975 O w) = v500975 O (f.1 w) := fun w => by
    have h : v500975 O (s (v500975 O w) - w) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    simpa only [map_sub, sub_eq_zero, LinearMap.comp_apply] using w302327 hf h
  refine ⟨⟨v500975 O ∘ₗ f.1 ∘ₗ s, (v163401 ⊤ O le_top _ (v076777 f)).1, (v163401 ⊤ O le_top _ (v076777 f)).2, fun y => ?_⟩, key⟩
  rw [w243347]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [key, ← v714250.1 hx]
  · intro hy
    obtain ⟨w, hw⟩ := w576980 O (y (.inl ()))
    refine ⟨Sum.elim (fun _ => w) fun _ => f.1 w, v714250.2 rfl, funext fun | .inl () => hw | .inr () => ?_⟩
    rw [hy, ← hw, key]
    rfl

private theorem w374412 {g g' : (w904492.v728589 ⊤ O le_top).tov747052.w775052} (h : ∀ w, g.1 (v500975 O w) = g'.1 (v500975 O w)) : g = g' :=
  Subtype.ext (LinearMap.ext ((w576980 O).forall.2 h))

variable (O) in
theorem w374874 : ∃ Φ : w852413 O →ₐ[K] (w904492.v728589 ⊤ O le_top).tov747052.w775052,
    ∀ f w, (Φ f).1 (v500975 O w) = v500975 O (f.1.1 w) := by
  choose φ h using fun f : w852413 O => w608276 f.2
  refine ⟨AlgHom.mk' ⟨⟨⟨φ, w374412 fun w => h 1 w⟩, fun f g => w374412 fun w => ?_⟩, w374412 fun w => ?_,
    fun f g => w374412 fun w => ?_⟩ fun c f => w374412 fun w => ?_, h⟩
  · exact (h _ w).trans ((h f _).symm.trans (congrArg (φ f).1 (h g w).symm))
  · exact (h _ w).trans (map_zero _)
  · exact (h _ w).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) (h f w).symm (h g w).symm))
  · exact (h _ w).trans ((map_smul _ _ _).trans (congrArg (c • ·) (h f w).symm))

variable (O) in
def w627422 : w852413 O →ₐ[K] (w904492.v728589 ⊤ O le_top).tov747052.w775052 := (w374874 O).choose

theorem w900250 (f : w852413 O) (w : M.W) : (w627422 O f).1 (v500975 O w) = v500975 O (f.1.1 w) :=
  (w374874 O).choose_spec f w

theorem w579259 (f : w852413 O) (S : M.Sub Unit) :
    (v163401 ⊤ O le_top Unit S).v945542 (w627422 O f) = v163401 ⊤ O le_top Unit (S.v945542 f.1) := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, rfl⟩ := w243347.1 hz
    exact w243347.2 ⟨_, ⟨x, hx, rfl⟩, funext fun i => (w900250 f _).symm⟩
  · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := w243347.1 hy
    exact ⟨_, w243347.2 ⟨x, hx, rfl⟩, funext fun i => w900250 f _⟩

theorem w207598 (f : w852413 O) : v825352 (w627422 O f) = v163401 ⊤ O le_top Unit (v825352 f.1) := by
  rw [v825352, ← w746122, w579259, v825352]

theorem w422001 {f : w852413 O} (h : v825352 f.1 ≤ O) : w627422 O f = 0 :=
  w374412 fun w => (w900250 f w).trans (w683991.2 (h ⟨fun _ => w, trivial, rfl⟩))

theorem Stab.w199037 {f : w852413 O} {T : M.Sub Unit} (h : Stab f.1 T) : Stab (w627422 O f) (v163401 ⊤ O le_top Unit T) :=
  (w579259 f T).trans_le ((v163401 ⊤ O le_top Unit).mono h)
end w357961.w080701
