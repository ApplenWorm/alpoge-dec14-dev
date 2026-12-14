module
public import P.M72150
public import P.M37099
public import P.M01369
public import P.M93453
public import P.M12445
public import P.M37002

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type}

theorem w084521.w848259 (V : w084521 hT s d Ω) {b : w201712 s V.v276569}
    (hb : ∀ o, (V.C o).w200862 (V.f o) (b.w560990 (V.v080867 o))) (A B : s.σ.Γ)
    (hAB : ∀ o, ∃ l ∉ (V.X o).S, (V.C o).pair l = (A, B)) :
    ∃ P : w001041 V.v276569, ∀ o, (P.w560990 (V.v080867 o)).w776169 (b.w560990 (V.v080867 o)) A B s.w441915 ∧
      ∀ l ∉ (V.X o).S, (V.C o).pair l = (A, B) → FinitePlace.mk l (V.v080867 o b.U) ≤ 1 →
        ∀ z ∈ (P.w560990 (V.v080867 o)).v135461 (b.w560990 (V.v080867 o)) A s.w441915, FinitePlace.mk l z ≤ 1 := by
  have key : ∀ o, w829881 (s.σ.w095456 * s.σ.w095456) ((V.C o).w778860 A B) ∧
      IsCoprime ((V.C o).w778860 A B) ((V.C o).w739387 A) := by
    intro o
    obtain ⟨l, hl, hp⟩ := hAB o
    have h := (V.C o).w421145 (V.admissible o) hl
    rw [hp] at h
    obtain ⟨m, n, -, hmn, hm, hn⟩ := h.coprime
    refine ⟨h.monic, ?_⟩
    rw [← Polynomial.isCoprime_map (algebraMap (V.X o).F (V.X o).v911682), ← hm, ← hn]
    obtain ⟨u, v, huv⟩ := hmn
    exact ⟨u.map _, v.map _, by rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, huv,
      Polynomial.map_one]⟩
  obtain ⟨P, hP⟩ := V.w317938 A B (fun o => (key o).1) (fun o => (key o).2)
  refine ⟨P, fun o => ⟨w433795.w542772.w380616 (hP o) (hb o) (key o).1, fun l hl hp hU z hz => ?_⟩⟩
  have hf : ∀ i, V.f o i ∈ (V.X o).v922057 l hl i.1.1 := fun i => by
    rw [← (V.C o).w916566 (V.admissible o) hl hT]
    exact w979426.v888220.1 ((V.reduced o i.1).mem i.2) l
  have hcan : (V.C o).w542772 ((V.C o).pair l).1 ((V.C o).pair l).2 (P.w560990 (V.v080867 o)) := by
    rw [hp]
    exact hP o
  have hle := w433795.w542772.v815630 (V.admissible o) hl hcan (hb o) hf hU
  rw [hp] at hle
  exact hle z hz

end w439130.w250134
