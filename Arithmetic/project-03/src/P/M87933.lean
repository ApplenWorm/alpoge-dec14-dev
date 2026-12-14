module
public import P.M49545
public import P.M06574

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {R S : Type} [CommRing R] [CommRing S] {ψ φ : Type}

namespace w577912

variable (t : w577912 s ψ φ R) (c : w695717 s ψ φ)

theorem w082576 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (t.w560990 f).w560990 g = t.w560990 (g.comp f) := by
  simp only [w560990, w201712.w082576, w950109.w082576, w001041.w082576,
    RingHom.comp_apply]

theorem w590580 (f : R →+* S) (i : φ) : (t.w560990 f).small c i = f (t.small c i) := by
  unfold small
  split_ifs <;> rfl

theorem w130251 (f : R →+* S) (i : φ) : (t.w560990 f).w363970 c i = f (t.w363970 c i) := by
  unfold w363970
  split_ifs <;> rfl

theorem w867625 (i : ψ ⊕ φ) : (t.v135461 c i).Finite := by
  rcases i with i | i
  · exact w001041.w867625 _ _ _ _
  · exact ((((t.classes.w867625 _ _ i).union ((Set.toFinite _).image _)).union (Set.finite_range _)).union
      (Set.finite_range _)).insert _

theorem w048130 (f : R →+* S) (i : ψ ⊕ φ) : (t.w560990 f).v135461 c i = f '' t.v135461 c i := by
  rcases i with i | i
  · exact w001041.w048130 _ _ _ _ f
  · simp only [v135461, Set.image_insert_eq, Set.image_union, w590580]
    rw [← w950109.w048130, ← Set.range_comp, ← Set.range_comp, Set.image_image]
    simp only [Function.comp_def, ← w201712.w552609]
    rfl

theorem w932726 (f : R →+* S) (i : ψ ⊕ φ) : (t.w560990 f).v490912 c i = f (t.v490912 c i) := by
  rcases i with i | i
  · rfl
  · simp only [v490912, w130251, map_mul, map_pow]
    rfl

theorem w621400 [Finite ψ] [Finite φ] : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ t' : w577912 s ψ φ A, t'.w560990 A.subtype = t := by
  rcases t with ⟨b, k, P, u, v⟩
  obtain ⟨w048350, w051239, hb⟩ := b.w621400
  obtain ⟨w493300, w806963, hk⟩ := k.w621400
  choose w924622 w323015 hP using fun i => (P i).w621400
  refine ⟨w048350 ∪ w493300 ∪ (⋃ i, w924622 i) ∪ Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => u x.1 x.2.1 x.2.2) ∪
    Set.range (fun x : φ × Fin s.β.r × Fin s.β.r => v x.1 x.2.1 x.2.2),
    (((w051239.union w806963).union (Set.finite_iUnion w323015)).union (Set.finite_range _)).union (Set.finite_range _),
    fun A hA => ?_⟩
  obtain ⟨b', hb'⟩ := hb A fun x hx => hA (by simp [hx])
  obtain ⟨k', hk'⟩ := hk A fun x hx => hA (by simp [hx])
  choose P' hP' using fun i => hP i A fun x hx => hA (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, hx⟩))))
  refine ⟨⟨b', k', P', fun x i j => ⟨u x i j, hA (Or.inl (Or.inr ⟨(x, i, j), rfl⟩))⟩,
    fun x i j => ⟨v x i j, hA (Or.inr ⟨(x, i, j), rfl⟩)⟩⟩, ?_⟩
  simp only [w560990, hb', hk', hP']
  rfl

variable {t c}

theorem w776169.w411294 (h : t.w776169 c) (i : φ) : t.small c i * t.w363970 c i = 1 := by
  unfold small w363970
  split_ifs
  · exact h.base.w640317
  · rw [mul_comm]; exact h.base.w640317

theorem w776169.w952917 (h : t.w776169 c) (i : ψ ⊕ φ) : IsUnit (t.v490912 c i) := by
  rcases i with i | i
  · exact IsUnit.of_mul_eq_one t.base.U (by rw [mul_comm]; exact h.base.w640317)
  · exact (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.w411294 i)).mul
      ((IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h.base.w673934)).pow _)

theorem w776169.map (h : t.w776169 c) (f : R →+* S) : (t.w560990 f).w776169 c where
  base := h.base.map f
  classes := h.classes.map h.base f
  pair i := (h.pair i).map f
  w191871 i := by
    change f _ = f _ ^ _
    rw [h.w191871, map_pow]
  w505449 i k hk := by
    change f _ = f _ ^ _
    rw [h.w505449 i k hk, map_pow]
  part i j k hjk := by
    rw [w590580, show (t.w560990 f).base = t.base.w560990 f from rfl, w201712.w985313,
      w201712.w985313]
    change (f _ - f _) * _ = _ * f _
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul, h.part i j k hjk]
  w633405 i j k hjk := by
    rw [w590580]
    change f _ * f _ = _
    rw [← map_mul, h.w633405 i j k hjk]

theorem w776169.w164136 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : w265536 f) (h : ∀ o, (t.w560990 (f o)).w776169 c) : t.w776169 c := by
  have hb : t.base.w776169 := w201712.w776169.w164136 hf fun o => (h o).base
  refine ⟨hb, w950109.w776169.w164136 hf hb fun o => (h o).classes,
    fun i => w001041.w776169.w164136 hf fun o => (h o).pair i, fun i => hf.eq fun o => ?_,
    fun i k hk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_, fun i j k hjk => hf.eq fun o => ?_⟩
  · have := (h o).w191871 i
    rw [map_pow]
    exact this
  · have := (h o).w505449 i k hk
    rw [map_pow]
    exact this
  · have := (h o).part i j k hjk
    rw [w590580, show (t.w560990 (f o)).base = t.base.w560990 (f o) from rfl, w201712.w985313,
      w201712.w985313] at this
    rw [map_mul, map_mul, map_sub, map_pow, map_pow]
    exact this
  · have := (h o).w633405 i j k hjk
    rw [w590580] at this
    rw [map_mul]
    exact this

end w577912

end w439130.w250134
