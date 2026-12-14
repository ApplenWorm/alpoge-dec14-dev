import Mathlib
import P.M93610
import P.M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w498153

open Metric Topology Filter
open scoped MatrixGroups

def w377384 {n : ℕ} (X : v232698 n) (i : Fin n) : Set ℂ :=
  ⋃ (α : ℂ → Fin n → ℂ) (_ : w650034 X.C α ∧ w767388 X.α0 α), (fun u => α u i) '' v017302

theorem w108491 {O : Set ℂ} (hO : IsOpen O) (w713276 : O.Nonempty) : ¬ O.Countable := by
  intro hc
  obtain ⟨x, hx1, hx2⟩ := (hc.dense_compl ℂ).inter_open_nonempty O hO w713276
  exact hx2 hx1

theorem w188761 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : w558414 n) (i : Fin n) :
    ContinuousOn (fun u => w040099 γ P u i) v017302 :=
  fun u hu => ((differentiableAt_pi.1 (w034104 γ P hu) i).continuousAt).continuousWithinAt

theorem w878847 (w : ℂ) : w091073 1 w = w := by simp [w091073]

theorem w466817 (w681327 : w099071.P.w420963) {n : ℕ} (X : v232698 n) {i : Fin n} (hi : i ∈ X.C.S)
    {z0 : ℂ} (w333658 : z0 ∈ v017302) (hK : z0 ∈ closure (w377384 X i)) :
    ∃ ρ > 0, ball z0 ρ ⊆ closure (w377384 X i) := by
  obtain ⟨ρ, hρ, 𝓑, hfin, w257393, hcov, hsurj⟩ := w681327 n X.C i hi z0 w333658
  obtain ⟨b, w105713, hb⟩ := Metric.mem_closure_iff.1 hK ρ hρ
  have w835002 : b ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : w650034 X.C α ∧ w767388 X.α0 α),
      (fun u => α u i) '' v017302 := w105713
  obtain ⟨α, ⟨hα, w926297⟩, w660561⟩ := Set.mem_iUnion₂.1 w835002
  obtain ⟨u1, hu1, rfl⟩ := w660561
  obtain ⟨γ, P, hP, rfl⟩ := hα
  set N : Set ℂ := v017302 ∩ (fun u => w040099 γ P u i) ⁻¹' ball z0 ρ with hN
  have w194282 : IsOpen N :=
    (w188761 γ P i).isOpen_inter_preimage w099071.A.w567072.w755986 isOpen_ball
  have w668281 : u1 ∈ N := ⟨hu1, by rw [Set.mem_preimage, mem_ball, dist_comm]; exact hb⟩
  have w252588 := w295854 γ P hP hi z0
  set O : Set ℂ := N \ {u | u ∈ v017302 ∧ w040099 γ P u i = z0} with hO
  have w358162 : ¬ O.Countable := by
    intro hc
    apply w108491 w194282 ⟨u1, w668281⟩
    refine (hc.union w252588).mono ?_
    intro u hu
    by_cases h : u ∈ {u | u ∈ v017302 ∧ w040099 γ P u i = z0}
    · exact Or.inr h
    · exact Or.inl ⟨hu, h⟩
  have w167635 : ∀ u ∈ O, ∃ β ∈ 𝓑, ∃ u' ∈ R, ∃ γ' : Fin n → SL(2, ℤ), γ' i = 1 ∧
      w040099 γ P u = v089970 γ' (β.β u') := by
    intro u hu
    have huH : u ∈ v017302 := hu.1.1
    have w713276 : w040099 γ P u i ≠ z0 := fun h => hu.2 ⟨huH, h⟩
    have hball : dist (w040099 γ P u i) z0 < ρ := hu.1.2
    apply hcov
    · exact Set.mem_univ_pi.1 (w231901 γ P huH)
    · show w289926 (v089970 γ (P.β u)) ∈ X.C.V
      rw [w099071.P.w171634.w732839 w099071.J.w191729 γ
        (fun k => w099071.P.w171634.w857373 P huH k)]
      exact hP.1 u huH
    · exact norm_pos_iff.2 (sub_ne_zero.2 w713276)
    · rw [← dist_eq_norm]; exact hball
  have : Countable 𝓑 := hfin.countable.to_subtype
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  let A : (𝓑 × (Fin n → SL(2, ℤ))) → ℂ → Fin n → ℂ := fun m => w040099 m.2 m.1.1
  have hA : ∀ m, w650034 X.C (A m) := fun m => ⟨m.2, m.1.1, w257393 _ m.1.2, rfl⟩
  have hloc : ∀ u ∈ O, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), m.2 i = 1 ∧
      ∃ v ∈ v017302, A m v = w040099 γ P u := by
    intro u hu
    obtain ⟨β, hβ, u', hu', γ', hγ', heq⟩ := w167635 u hu
    exact ⟨(⟨β, hβ⟩, γ'), hγ', u', w788328 hu', heq.symm⟩
  obtain ⟨u0, hu0⟩ : O.Nonempty :=
    Set.nonempty_iff_ne_empty.2 fun h => w358162 (h ▸ Set.countable_empty)
  obtain ⟨m0, -⟩ := hloc u0 hu0
  have hex : ∀ u, ∃ m : 𝓑 × (Fin n → SL(2, ℤ)), u ∈ O →
      (m.2 i = 1 ∧ ∃ v ∈ v017302, A m v = w040099 γ P u) := by
    intro u
    by_cases h : u ∈ O
    · obtain ⟨m, hm⟩ := hloc u h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨m0, fun h' => absurd h' h⟩
  choose pick w816570 using hex
  have hc := w099071.I.w719572 n X.C X.α0 (w040099 γ P) ⟨i, hi⟩ ⟨γ, P, hP, rfl⟩ w926297
    (𝓑 × (Fin n → SL(2, ℤ))) A hA ∅ O pick Set.countable_empty (fun u hu => hu.1.1)
    (fun u hu _ => (w816570 u hu).2)
  obtain ⟨u, w204069, hgu⟩ : ∃ u ∈ O, w767388 X.α0 (A (pick u)) := by
    by_contra h
    push Not at h
    have hsub : O ⊆ {u | u ∈ O ∧ (w040099 γ P u ∈ (∅ : Set (Fin n → ℂ)) ∨
        ¬ w767388 X.α0 (A (pick u)))} := fun u hu => ⟨hu, Or.inr (h u hu)⟩
    exact w358162 (hc.mono hsub)
  refine ⟨ρ, hρ, fun w hw => ?_⟩
  by_cases hw0 : w = z0
  · rw [hw0]; exact hK
  · obtain ⟨v, w573381, hvw⟩ := hsurj (pick u).1.1 (pick u).1.2 w (norm_pos_iff.2 (sub_ne_zero.2 hw0))
      (by rw [← dist_eq_norm]; exact hw)
    apply subset_closure
    show w ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : w650034 X.C α ∧ w767388 X.α0 α), (fun u => α u i) '' v017302
    refine Set.mem_iUnion₂.2 ⟨A (pick u), ⟨hA _, hgu⟩, v, w573381, ?_⟩
    show w091073 ((pick u).2 i) ((pick u).1.1.β v i) = w
    rw [(w816570 u w204069).1, hvw]
    exact w878847 w

theorem w609257 (w681327 : w099071.P.w420963) {n : ℕ} (X : v232698 n) {i : Fin n} (hi : i ∈ X.C.S)
    {z : ℂ} (hz : z ∈ v017302) (hK : z ∈ closure (w377384 X i)) : z ∈ interior (closure (w377384 X i)) := by
  obtain ⟨ρ, hρ, hball⟩ := w466817 w681327 X hi hz hK
  exact mem_interior.2 ⟨ball z ρ, hball, isOpen_ball, mem_ball_self hρ⟩

end w099071.I.w498153

namespace w099071.I

open w099071.I.w498153

theorem w940076 (w681327 : w099071.P.w420963) : w932084 := by
  intro n X i hi
  show v017302 ⊆ closure (w377384 X i)
  have hsub : closure (interior (closure (w377384 X i))) ∩ v017302 ⊆ interior (closure (w377384 X i)) := by
    rintro z ⟨hz, w787437⟩
    exact w609257 w681327 X hi w787437
      (closure_minimal interior_subset isClosed_closure hz)
  have hI : Complex.I ∈ v017302 := by
    show 0 < Complex.I.im
    simp
  have w787437 : X.α0.β Complex.I i ∈ v017302 := w099071.P.w171634.w857373 _ hI i
  have w453528 : X.α0.β Complex.I i ∈ w377384 X i := by
    show _ ∈ ⋃ (α : ℂ → Fin n → ℂ) (_ : w650034 X.C α ∧ w767388 X.α0 α), (fun u => α u i) '' v017302
    exact Set.mem_iUnion₂.2
      ⟨X.α0.β, ⟨w556818 X.C X.α0 X.w257393, w558061 X.α0⟩, Complex.I, hI, rfl⟩
  have w713276 : (v017302 ∩ interior (closure (w377384 X i))).Nonempty :=
    ⟨_, w787437, w609257 w681327 X hi w787437 (subset_closure w453528)⟩
  exact (w099071.A.w567072.w495770.subset_of_closure_inter_subset isOpen_interior w713276
    hsub).trans interior_subset

end w099071.I

