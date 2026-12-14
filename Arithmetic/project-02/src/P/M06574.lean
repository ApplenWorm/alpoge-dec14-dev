module
public import P.M28838
public import P.M66300

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {R S : Type} [CommRing R] [CommRing S]

namespace w001041

variable (P : w001041 R) (b : w201712 s R) (A B : s.σ.Γ) (e : ℕ)

theorem w082576 {T : Type} [CommRing T] (f : R →+* S) (g : S →+* T) :
    (P.w560990 f).w560990 g = P.w560990 (g.comp f) := by
  simp only [w001041.w560990, Polynomial.map_map, mapRingHom_comp, RingHom.comp_apply]

theorem w740430 (f : R →+* S) : (P.w560990 f).w474787 = P.w474787.map f := by
  simp only [w474787, w001041.w560990, coeff_map, coe_mapRingHom, Polynomial.map_mul, map_C]

theorem w867625 : (P.v135461 b A e).Finite := by
  exact (((((((((w199974 _).union (w199974 _)).union (w199974 _)).union
    (w199974 _)).union (w199974 _)).union (w917452 _)).union (w917452 _)).union
      (w917452 _)).union (Set.finite_iUnion fun _ => w199974 _)).insert _

theorem w048130 (f : R →+* S) : (P.w560990 f).v135461 (b.w560990 f) A e = f '' P.v135461 b A e := by
  have hG : (b.w399135 A).Monic := v088177.w024196 b.core A
  simp only [v135461, Set.image_insert_eq, Set.image_union, Set.image_iUnion, ← w027210, ← w964662,
    w201712.w034425, w201712.w376797, w740430, ← Polynomial.map_pow,
    ← map_modByMonic _ hG]
  rfl

theorem w621400 : ∃ Z : Set R, Z.Finite ∧ ∀ A : Subring R, Z ⊆ A →
    ∃ P' : w001041 A, P'.w560990 A.subtype = P := by
  refine ⟨w344380 P.num ∪ w344380 P.den ∪ w344380 P.w826713 ∪ w344380 P.w294514 ∪
    w270035 P.n ∪ w270035 P.w517729 ∪ w270035 P.a ∪ w344380 P.χ ∪ {P.lcInv}, ?_, fun A hA => ?_⟩
  · exact ((((((((w199974 _).union (w199974 _)).union (w199974 _)).union
      (w199974 _)).union (w917452 _)).union (w917452 _)).union (w917452 _)).union
        (w199974 _)).union (Set.finite_singleton _)
  simp only [Set.union_subset_iff, Set.singleton_subset_iff] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, w911673⟩, h7⟩, w376869⟩, w004267⟩ := hA
  obtain ⟨num, hnum⟩ := w550396 h1
  obtain ⟨den, hden⟩ := w550396 h2
  obtain ⟨pc, hpc⟩ := w550396 h3
  obtain ⟨w127315, hwc⟩ := w550396 h4
  obtain ⟨n, hn⟩ := w844128 h5
  obtain ⟨w, hw⟩ := w844128 w911673
  obtain ⟨a, ha⟩ := w844128 h7
  obtain ⟨χ, hχ⟩ := w550396 w376869
  refine ⟨⟨num, den, pc, w127315, n, w, P.w144115, a, χ, ⟨P.lcInv, w004267⟩⟩, ?_⟩
  simp only [w001041.w560990, hnum, hden, hpc, hwc, hn, hw, ha, hχ, Subring.coe_subtype]

variable {P b A B e}

theorem w776169.map (h : P.w776169 b A B e) (f : R →+* S) :
    (P.w560990 f).w776169 (b.w560990 f) A B e := by
  have hE : (b.w560990 f).w399135 = fun c => (b.w399135 c).map (mapRingHom f) :=
    funext (w201712.w034425 b f)
  have hN : (b.w560990 f).w136368 A = fun t => (b.w136368 A t).map (mapRingHom f) :=
    funext (w201712.w376797 b f A)
  have hD {x y : R[X][Y]} (hxy : x ∣ y) : x.map (mapRingHom f) ∣ y.map (mapRingHom f) :=
    Polynomial.map_dvd _ hxy
  refine ⟨?_, h.nonzero.map f, ?_, ?_, h.w942209.map _, fun j => ?_, ?_, ?_, ?_⟩
  · rw [hE, hN]
    simpa [w001041.w560990] using hD h.fraction
  · rw [hE]
    simpa [w001041.w560990, derivative_map] using hD h.polar
  · rw [hE, w740430]
    simpa [w001041.w560990, w206193] using hD h.wronskian
  · simp only [w001041.w560990, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (h.w281910 j)
  · rw [hE, hN]
    simpa [w001041.w560990, Polynomial.map_sum, v088177.w894855] using hD h.eqn
  · rw [w740430]
    exact h.w880696.map f
  · rw [w740430]
    simpa [w001041.w560990] using Polynomial.map_dvd f h.w096180

theorem w776169.w164136 {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : w265536 f)
    (h : ∀ o, (P.w560990 (f o)).w776169 (b.w560990 (f o)) A B e) : P.w776169 b A B e := by
  have hF := hf.polynomial
  have hG : (b.w399135 A).Monic := v088177.w024196 b.core A
  have hE (o : Ω) : (b.w560990 (f o)).w399135 = fun c => (b.w399135 c).map (mapRingHom (f o)) :=
    funext (w201712.w034425 b (f o))
  have hN (o : Ω) : (b.w560990 (f o)).w136368 A = fun t => (b.w136368 A t).map (mapRingHom (f o)) :=
    funext (w201712.w376797 b (f o) A)
  have hnorm : w829881 (s.σ.w095456 * s.σ.w095456) P.w474787 :=
    hf.w961559 fun o => w740430 P (f o) ▸ (h o).w880696
  refine ⟨hF.v375454 hG fun o => ?_, hf.w730560 fun o => (h o).nonzero, hF.v375454 hG fun o => ?_,
    hF.v375454 hG fun o => ?_, hF.w961559 fun o => (h o).w942209, fun j => hf.v951357 fun o => ?_,
    hF.v375454 hG fun o => ?_, hnorm, hf.v375454 (hnorm.v730958.pow e) fun o => ?_⟩
  · have h1 := (h o).fraction
    rw [hE, hN] at h1
    simpa [w001041.w560990] using h1
  · have h1 := (h o).polar
    rw [hE] at h1
    simpa [w001041.w560990, derivative_map] using h1
  · have h1 := (h o).wronskian
    rw [hE, w740430] at h1
    simpa [w001041.w560990, w206193] using h1
  · simpa [w001041.w560990, coeff_map] using (h o).w281910 j
  · have h1 := (h o).eqn
    rw [hE, hN] at h1
    simpa [w001041.w560990, Polynomial.map_sum, v088177.w894855] using h1
  · have h1 := (h o).w096180
    rw [w740430] at h1
    simpa [w001041.w560990] using h1

end w001041

end w439130.w250134
