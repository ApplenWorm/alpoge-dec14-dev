module
public import P.M24525
public import P.M80595
public import P.M57791
import all P.M57791

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module w439130.V.w618655
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {φ A : Type} [CommRing A] {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
include hG

theorem w950109.w776169.w563124 {u : w201712 s A} {t : w950109 s φ A} {c : w405116 s φ}
    (hu : u.w776169) (ht : t.w776169 c u) (w795580 : t.w841495 (w900740 A) (G^[i] b)) :
    ∃ D ≤ G^[i + 5] b, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : w852238 s.σ.g → ℕ,
      ∃ Q ∈ v370472.w331577 (w087422 p (t.v135461 c u f)) (D * (∑ l, β l + 1)),
        ∀ (x : w281707 p A) (C : w478571 (u.w560990 x.v711957).core),
          Algebra.trace (w080701.w702044 p)⟮(u.w560990 x.v711957).w384502 C η⟯ C.K
              (∏ l, (u.w560990 x.v711957).w116414 C ((t.w560990 x.v711957).scale f) η l ^ β l) =
            aeval (AdjoinSimple.gen (w080701.w702044 p) ((u.w560990 x.v711957).w384502 C η))
              (Q.map (Pi.evalRingHom (fun _ => w080701.w702044 p) x)) := by
  classical
  set B := G^[i + 1] b with hB
  have hB₁ : ∀ f η c k, (((t.table f η).χ c).coeff k).natDegree ≤ B := fun f η c k =>
    (w153303 _).symm.trans_le (v100803.w940624 (w900740 A).v185148 hG ((w795580.table f η).eqn c) k)
  have hB₂ : ∀ f η γ, ((t.table f η).τ γ).natDegree ≤ B := fun f η γ =>
    hG.up ((w153303 _).symm.trans_le ((w795580.table f η).trace γ)) (by omega)
  have hD : 1 + (B + B) ≤ G^[i + 5] b := by
    have h₂ : B + B ≤ G^[i + 2] b := hG.v707039 (i := i + 1) le_rfl le_rfl
    have h₃ : B + B + 1 ≤ G^[i + 3] b := hG.v749740 (i := i + 2) h₂
    exact hG.up (i := i + 3) (by omega) (by omega)
  refine ⟨1 + (B + B), hD, fun p _ f η hη β => ?_⟩
  have w512847 : (t.table f η).v716576 ⊆ t.v135461 c u f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have w632393 := ht f η hη
  have hn := s.w365779 η
  obtain ⟨Q, hQ, w931161⟩ := w576689 ((w887489 p (t.v135461 c u f)).w562024 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (v545052 p)))
    (τ := fun γ => ((t.table f η).τ γ).map (v545052 p))
    (c₀ := ((1 + (B + B) : ℕ) : ℤ)) (c₁ := ((1 + (B + B) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (w632393.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (w632393.monic c).2)
    (fun c k _ => by
      rw [coeff_map, coe_mapRingHom]
      exact w952158 (hB₁ f η c k) (by push_cast; omega)
        fun e => w512847 (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, k), rfl⟩⟩)))
    (fun γ => w952158 (hB₂ f η γ) (by push_cast; omega)
      fun e => w512847 (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((w887489 p (t.v135461 c u f)).w562024 1).F ((1 + (B + B)) * (∑ l, β l + 1) : ℕ) 0 :=
    ((w887489 p (t.v135461 c u f)).w562024 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, w672867 hQ', fun x C => ?_⟩
  have w000881 : (Pi.evalRingHom (fun _ => w080701.w702044 p) x).comp (v545052 p) = x.v711957 :=
    RingHom.ext fun _ => rfl
  have hu' : (u.w560990 x.v711957).w776169 := w201712.w776169.map (f := x.v711957) hu
  have hh := w201712.w776169.w462940 (C := C) hu' (ht.map hu x.v711957 f η hη)
  refine w931161 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, w000881]
    exact hh.eqn c'
  · rw [Polynomial.map_map, w000881]
    exact hh.trace γ

end w439130.w250134
