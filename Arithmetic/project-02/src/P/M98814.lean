module
public import P.M32450

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {κ : Type} {N n m : ℕ} {R S : Type} [CommRing R] [CommRing S] {L : w390194 κ R} {t : w130153 κ N R}

theorem w390194.w722587 (L : w390194 κ R) (f : R →+* S) : (L.w560990 f).w393044 = L.w393044.map f := by
  simp [w390194.w393044, w390194.w560990, Polynomial.map_mul, Polynomial.map_sub]

theorem w390194.w169095.map (h : L.w169095 n m) (f : R →+* S) : (L.w560990 f).w169095 n m := by
  refine ⟨h.w116226.map (mapRingHom f), h.w209693.map f, ?_⟩
  simp only [w390194.w560990]
  rw [← map_mul, h.unit, map_one]

theorem w130153.v708928 {T : Type} [CommRing T] (t : w130153 κ N R) (f : R →+* S) (g : S →+* T) :
    (t.w560990 f).w560990 g = t.w560990 (g.comp f) := by
  simp only [w130153.w560990, Polynomial.map_map, mapRingHom_comp]

theorem w130153.w519139 [Finite κ] (t : w130153 κ N R) : t.v716576.Finite := by
  exact (Set.finite_iUnion fun c => w199974 (t.χ c)).union
    (Set.finite_iUnion fun γ => w917452 (t.τ γ))

theorem w130153.w708955 (t : w130153 κ N R) (f : R →+* S) : (t.w560990 f).v716576 = f '' t.v716576 := by
  simp only [w130153.v716576, w130153.w560990, w027210, w964662, Set.image_union, Set.image_iUnion]

theorem w130153.w844128 {A : Subring R} (h : t.v716576 ⊆ A) :
    ∃ t' : w130153 κ N A, t'.w560990 A.subtype = t := by
  choose χ' hχ' using fun c => w550396 (A := A) (q := t.χ c) fun x hx =>
    h (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩))
  choose τ' hτ' using fun γ => w439130.w250134.w844128 (A := A) (q := t.τ γ) fun x hx =>
    h (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩))
  refine ⟨⟨χ', τ'⟩, ?_⟩
  cases t
  simp only [w130153.w560990, hχ', hτ']

private theorem w773809 (t : w130153 κ N R) (L : w390194 κ R) (f : R →+* S) (c : κ) :
    (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.w393044) * L.num c ^ j *
      C (L.D.comp L.w393044) ^ (L.wt c * (n * m - j))).map (mapRingHom f) =
    ∑ j ∈ Finset.range (n * m + 1), C ((((t.w560990 f).χ c).coeff j).comp (L.w560990 f).w393044) *
      (L.w560990 f).num c ^ j *
        C ((L.w560990 f).D.comp (L.w560990 f).w393044) ^ ((L.w560990 f).wt c * (n * m - j)) := by
  rw [w390194.w722587]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, coe_mapRingHom,
    Polynomial.map_comp, w130153.w560990, w390194.w560990, coeff_map]

private theorem w495403 [Fintype κ] (hm : 0 < m) (hL : L.w169095 n m) (t : w130153 κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.w560990 f).τ γ * (L.w560990 f).D ^ (∑ c, (L.w560990 f).wt c * γ c) ∧
    ((w109326 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (w109326 n m (L.w560990 f).G (L.w560990 f).π (∏ c, (L.w560990 f).num c ^ (γ c : ℕ))).comp
        (C (L.w560990 f).ρ * X + C (L.w560990 f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, w130153.w560990, w390194.w560990], ?_⟩
  have hP : (∏ c, (L.w560990 f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, w390194.w560990]
  rw [hP, show (L.w560990 f).G = L.G.map (mapRingHom f) from rfl, show (L.w560990 f).π = L.π.map f from rfl,
    w744016 f hm hL.w116226.v730958 hL.w209693, Polynomial.map_comp]
  simp [w390194.w560990]

variable [Fintype κ]

theorem w130153.w009652.map (hm : 0 < m) (hL : L.w169095 n m) (h : t.w009652 L n m) (f : R →+* S) :
    (t.w560990 f).w009652 (L.w560990 f) n m := by
  refine ⟨fun c => (h.monic c).map (mapRingHom f), fun c => ?_, fun γ => ?_⟩
  · rw [← w773809]
    exact Polynomial.map_dvd _ (h.eqn c)
  · obtain ⟨h1, h2⟩ := w495403 hm hL t f γ
    rw [← h1, ← h2, h.trace γ]

theorem w130153.w009652.w164136 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : w265536 f) (hm : 0 < m) (hL : L.w169095 n m)
    (h : ∀ o, (t.w560990 (f o)).w009652 (L.w560990 (f o)) n m) : t.w009652 L n m := by
  refine ⟨fun c => hf.polynomial.w961559 fun o => (h o).monic c, fun c => ?_, fun γ => ?_⟩
  · refine hf.polynomial.v375454 hL.w116226.v730958 fun o => ?_
    rw [w773809]
    exact (h o).eqn c
  · refine hf.polynomial.eq fun o => ?_
    obtain ⟨h1, h2⟩ := w495403 hm hL t (f o) γ
    simp only [coe_mapRingHom]
    rw [h1, h2]
    exact (h o).trace γ

end w439130.w250134
