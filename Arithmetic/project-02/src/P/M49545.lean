module
public import P.M28838
public import P.M56525

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {R S : Type} [CommRing R] [CommRing S] {φ : Type}

namespace w950109

variable (t : w950109 s φ R) (c : w405116 s φ) (b : w201712 s R)

theorem w082576 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.w560990 f).w560990 g = t.w560990 (g.comp f) := by
  cases t
  simp only [w560990, w130153.v708928, RingHom.comp_apply]

theorem w867625 (i : φ) : (t.v135461 c b i).Finite := by
  exact (Set.Finite.biUnion (Set.toFinite _) fun η _ => (t.table i η).w519139).insert _

theorem w048130 (f : R →+* S) (i : φ) : (t.w560990 f).v135461 c (b.w560990 f) i = f '' t.v135461 c b i := by
  simp only [v135461, w560990, w201712.w560990, w130153.w708955, Set.image_insert_eq, Set.image_iUnion₂,
    map_pow]

theorem w621400 [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : w950109 s φ A, t'.w560990 A.subtype = t := by
  refine ⟨(⋃ i, ⋃ η, (t.table i η).v716576) ∪ ⋃ i, Set.range (t.scale i),
    (Set.finite_iUnion fun i => Set.finite_iUnion fun η => (t.table i η).w519139).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  choose table' w095458 using fun i η => w130153.w844128 (A := A) (t := t.table i η)
    fun x hx => hA (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨η, hx⟩⟩))
  refine ⟨⟨fun i j => ⟨t.scale i j, hA (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩, table'⟩, ?_⟩
  cases t
  simp only [w560990, w095458, Subring.coe_subtype]

variable {t c b}

theorem w776169.map (hb : b.w776169) (h : t.w776169 c b) (f : R →+* S) :
    (t.w560990 f).w776169 c (b.w560990 f) := by
  intro i η hη
  have := (h i η hη).map (s.w640541 η) (w201712.w322866 hb.branch _ η) f
  rw [← w201712.w797512] at this
  exact this

theorem w776169.w164136 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : w265536 f) (hb : b.w776169)
    (h : ∀ o, (t.w560990 (f o)).w776169 c (b.w560990 (f o))) : t.w776169 c b := by
  intro i η hη
  refine w130153.w009652.w164136 hf (s.w640541 η) (w201712.w322866 hb.branch _ η) fun o => ?_
  rw [← w201712.w797512]
  exact h o i η hη

end w950109

namespace w189896

variable (t : w189896 s φ R) (c : w972627 s φ)

theorem w082576 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.w560990 f).w560990 g = t.w560990 (g.comp f) := by
  cases t
  simp only [w560990, w201712.w082576, w950109.w082576, RingHom.comp_apply]

theorem w867625 (i : φ) : (t.v135461 c i).Finite := by
  exact ((t.classes.w867625 c.tow405116 t.base i).union (Set.finite_range _)).union (Set.finite_range _)

theorem w048130 (f : R →+* S) (i : φ) : (t.w560990 f).v135461 c i = f '' t.v135461 c i := by
  simp only [v135461, Set.image_union, ← Set.range_comp]
  rw [show (t.w560990 f).classes = t.classes.w560990 f from rfl, show (t.w560990 f).base = t.base.w560990 f from rfl,
    w950109.w048130]
  rfl

theorem w932726 (f : R →+* S) (i : φ) : (t.w560990 f).v490912 c i = f (t.v490912 c i) := by
  simp only [v490912, w560990, w201712.w560990, map_mul, map_pow]

theorem w621400 [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : w189896 s φ A, t'.w560990 A.subtype = t := by
  obtain ⟨w048350, w051239, hb⟩ := t.base.w621400
  obtain ⟨w065886, hZc, hc⟩ := t.classes.w621400
  refine ⟨w048350 ∪ w065886 ∪ (⋃ i, Set.range (t.θ i)) ∪ ⋃ i, Set.range (t.M i),
    ((w051239.union hZc).union (Set.finite_iUnion fun i => Set.finite_range _)).union
      (Set.finite_iUnion fun i => Set.finite_range _), fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (Or.inl (Or.inl (Or.inl hx)))
  obtain ⟨c', hc'⟩ := hc A fun x hx => hA (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨⟨b', c', fun i j => ⟨t.θ i j, hA (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩)))⟩,
    fun i j => ⟨t.M i j, hA (Or.inr (Set.mem_iUnion.2 ⟨i, j, rfl⟩))⟩⟩, ?_⟩
  cases t
  simp only [w560990, hb', hc', Subring.coe_subtype]

variable {t c}

theorem w776169.w952917 (h : t.w776169 c) (i : φ) : IsUnit (t.v490912 c i) := by
  exact (IsUnit.of_mul_eq_one_right _ h.base.w640317).mul ((IsUnit.of_mul_eq_one_right _ h.base.w673934).pow _)

theorem w776169.map (h : t.w776169 c) (f : R →+* S) : (t.w560990 f).w776169 c := by
  refine ⟨h.base.map f, h.classes.map h.base f, fun i => ?_, fun i a => ?_, fun i j hj hj' => ?_, fun i a => ?_⟩
  · simp only [w560990, w950109.w560990, h.w475453, map_one]
  · simp only [w560990, w950109.w560990, w201712.w560990, ← map_mul, ← map_pow, h.w336860]
  · simp only [w560990, w950109.w560990, w201712.w560990, ← map_pow, h.w505449 i j hj hj']
  · have := congrArg f (h.dual i a)
    simp only [map_sum, map_mul, map_pow, apply_ite f, map_zero] at this
    simpa only [w560990, w950109.w560990, w201712.w560990, w130153.w560990, coeff_map] using this

theorem w776169.w164136 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : w265536 f) (h : ∀ o, (t.w560990 (f o)).w776169 c) : t.w776169 c := by
  have hb : t.base.w776169 := w201712.w776169.w164136 hf fun o => (h o).base
  refine ⟨hb, w950109.w776169.w164136 hf hb fun o => (h o).classes, fun i => hf.eq fun o => ?_,
    fun i a => hf.eq fun o => ?_, fun i j hj hj' => hf.eq fun o => ?_, fun i a => hf.eq fun o => ?_⟩
  · have := (h o).w475453 i
    simp only [w560990, w950109.w560990] at this
    rw [this, map_one]
  · have := (h o).w336860 i a
    simp only [w560990, w950109.w560990, w201712.w560990, ← map_mul, ← map_pow] at this
    exact this
  · have := (h o).w505449 i j hj hj'
    simp only [w560990, w950109.w560990, w201712.w560990, ← map_pow] at this
    exact this
  · have := (h o).dual i a
    simp only [w560990, w950109.w560990, w201712.w560990, w130153.w560990, coeff_map] at this
    simp only [map_sum, map_mul, map_pow, apply_ite (f o), map_zero]
    exact this

end w189896

end w439130.w250134
