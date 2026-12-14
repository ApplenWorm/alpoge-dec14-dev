module
public import P.M98458
public import P.M49545
public import P.M51820
public import P.M81675

@[expose] public section

noncomputable section

open w357961 w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {s : w119141} {φ A : Type} [CommRing A]

def w087422 (p : ℕ) [Fact p.Prime] (Z : Set A) : v370472.w237025 (w080701.w702044 p) (w499213 p A) where
  level := w714333 p Z
  mono _ _ h := w251555 subset_rfl h
  one_mem := w732725
  mul_mem := w346921

private lemma w651699 {p : ℕ} [Fact p.Prime] {Z : Set A} {a : A} (ha : a ∈ Z) :
    v545052 p a ∈ (w887489 p Z).F 1 0 := by
  have h := (w072050 (p := p) (Z := Z) (a := 1) (b := 0)).2 (by simpa using w952718 (p := p) ha)
  simpa using h

private lemma w952158 {p : ℕ} [Fact p.Prime] {Z : Set A} {q : A[X]} {B : ℕ} {a : ℤ}
    (hq : q.natDegree ≤ B) (ha : 1 + (B : ℤ) ≤ a) (w512847 : ∀ e, q.coeff e ∈ Z) :
    q.map (v545052 p) ∈ ((w887489 p Z).w562024 1).F a 0 := by
  refine ((w887489 p Z).w562024 1).mono (by push_cast; omega) le_rfl
    ((w887489 p Z).w326886 1 (a := 1) (b := 0) (n := B) (natDegree_map_le.trans hq) fun e => ?_)
  rw [coeff_map]
  exact w651699 (w512847 e)

private lemma w672867 {p : ℕ} [Fact p.Prime] {Z : Set A} {Q : (w499213 p A)[X]} {n : ℕ}
    (hQ : Q ∈ ((w887489 p Z).w562024 1).F n 0) : Q ∈ v370472.w331577 (w087422 p Z) n := by
  intro j
  refine ⟨fun hj => ?_, fun hj => (w887489 p Z).eq_zero_of_neg (by omega) (hQ j)⟩
  have h := hQ j
  have he : (n : ℤ) - ((1 : ℕ) : ℤ) * j = ((n - j : ℕ) : ℤ) := by push_cast [Nat.cast_sub hj]; ring
  rw [he, w072050] at h
  have h' : Q.coeff j ∈ w714333 p Z (n - j) := by simpa using h
  exact h'

theorem w950109.w776169.w249632 [Finite φ] {b : w201712 s A} {t : w950109 s φ A}
    {c : w405116 s φ} (hb : b.w776169) (ht : t.w776169 c b) :
    ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : w852238 s.σ.g → ℕ,
      ∃ Q ∈ v370472.w331577 (w087422 p (t.v135461 c b f)) (D * (∑ i, β i + 1)),
        ∀ (x : w281707 p A) (C : w478571 (b.w560990 x.v711957).core),
          Algebra.trace (w080701.w702044 p)⟮(b.w560990 x.v711957).w384502 C η⟯ C.K
              (∏ i, (b.w560990 x.v711957).w116414 C ((t.w560990 x.v711957).scale f) η i ^ β i) =
            aeval (AdjoinSimple.gen (w080701.w702044 p) ((b.w560990 x.v711957).w384502 C η))
              (Q.map (Pi.evalRingHom (fun _ => w080701.w702044 p) x)) := by
  classical
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range fun v : φ × s.w114624 × w852238 s.σ.g × Fin s.w252263 =>
    (((t.table v.1 v.2.1).χ v.2.2.1).coeff v.2.2.2).natDegree).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range fun v : φ × s.w114624 × (w852238 s.σ.g → Fin s.w252263) =>
    ((t.table v.1 v.2.1).τ v.2.2).natDegree).bddAbove
  refine ⟨1 + (B₁ + B₂), fun p _ f η hη β => ?_⟩
  have w512847 : (t.table f η).v716576 ⊆ t.v135461 c b f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have w632393 := ht f η hη
  have hn := s.w365779 η
  obtain ⟨Q, hQ, w931161⟩ := w576689 ((w887489 p (t.v135461 c b f)).w562024 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (v545052 p)))
    (τ := fun γ => ((t.table f η).τ γ).map (v545052 p))
    (c₀ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (c₁ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (w632393.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (w632393.monic c).2)
    (fun c i hi => by
      rw [coeff_map, coe_mapRingHom]
      exact w952158 (hB₁ ⟨(f, η, c, ⟨i, hi.trans hn⟩), rfl⟩) (by push_cast; omega)
        fun e => w512847 (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, i), rfl⟩⟩)))
    (fun γ => w952158 (hB₂ ⟨(f, η, γ), rfl⟩) (by push_cast; omega)
      fun e => w512847 (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((w887489 p (t.v135461 c b f)).w562024 1).F ((1 + (B₁ + B₂)) * (∑ i, β i + 1) : ℕ) 0 :=
    ((w887489 p (t.v135461 c b f)).w562024 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, w672867 hQ', fun x C => ?_⟩
  have w000881 : (Pi.evalRingHom (fun _ => w080701.w702044 p) x).comp (v545052 p) = x.v711957 :=
    RingHom.ext fun _ => rfl
  have hb' : (b.w560990 x.v711957).w776169 := w201712.w776169.map (f := x.v711957) hb
  have hh := w201712.w776169.w462940 (C := C) hb' (ht.map hb x.v711957 f η hη)
  refine w931161 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, w000881]
    exact hh.eqn c'
  · rw [Polynomial.map_map, w000881]
    exact hh.trace γ

end w439130.w250134
