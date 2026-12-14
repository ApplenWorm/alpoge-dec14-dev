import P.M62199
import P.M51961
set_option autoImplicit false

namespace w675311.w776185
open w715224

theorem w626220 : w056416 → w361255 := by
  intro L n Z
  have m := fun x : Z.M => mem_chart_source (E n) x
  have w801325 : ∀ (c : w289150 n Z.M) x, x ∈ c.source → toP c (c x) = fderiv ℝ (chartAt (E n) x ∘ c.symm) (c x) := fun c x h => by
    rw [toP, c.left_inv h]; rfl
  have w289015 : ∀ (c : w289150 n Z.M) x, x ∈ c.source → w255332 c (c x) = fderiv ℝ (c ∘ (chartAt (E n) x).symm) (chartAt (E n) x x) := fun c x h => by
    rw [w255332, c.left_inv h]; rfl
  have tg : ∀ (c : w289150 n Z.M) y, y ∈ c.target → ∃ x, x ∈ c.source ∧ c x = y := fun c y h => ⟨c.symm y, c.map_target h, c.right_inv h⟩
  have w942729 : ∀ c : w289150 n Z.M, w091285 c → ∀ x₀ x, x ∈ c.source → x ∈ (chartAt (E n) x₀).source → R c (chartAt (E n) x₀) x := fun c h x₀ x p q => h x₀ x ⟨p, q⟩
  have nn : ∀ A : E n →L[ℝ] E n, w368574 A → 0 ≤ A.det := fun A h => by
    obtain ⟨k, ⟨G⟩⟩ := L.w979360 n
    exact (sq_nonneg _).trans ((L.G2 n _ G).2.2.2.2.2 A h).2.1.ge
  refine ⟨fun c h => ⟨fun x₀ x p => ?_, fun y q => ?_⟩, fun x => ⟨(w801325 _ x (m x)).trans (w346350 (m x)), (w289015 _ x (m x)).trans (w346350 (m x))⟩, fun c h y q => ?_,
    fun c c' h h' x p => ?_, fun c h x₀ x p => ?_, fun c h x₀ x p => ?_⟩
  · have h1 := w088230 (a := c) (b := chartAt (E n) x₀) (L.w160042 (E n) (E n)) (fun x p q => (h x₀ x ⟨p, q⟩).1) p.1 p.2
    have h2 := w088230 (a := chartAt (E n) x₀) (b := c) (L.w160042 (E n) (E n)) (fun x p q => (h x₀ x ⟨q, p⟩).2) p.2 p.1
    exact ⟨h1, h2, lt_of_le_of_ne (nn _ (v957874 (h x₀ x p).1)) (right_ne_zero_of_mul_eq_one (v122109 (v308409 p.1 p.2 h1 h2))).symm⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    rw [w801325 c x p, w289015 c x p]
    exact ⟨v957874 (h x x ⟨p, m x⟩).1, v957874 (h x x ⟨p, m x⟩).2⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    have r := w942729 c h x x p (m x)
    rw [w801325 c x p, w289015 c x p]
    exact ⟨v308409 (m x) p r.2.1 r.1, v308409 p (m x) r.1 r.2.1, r.2.2⟩
  · have r := w942729 c h x x p.1 (m x)
    have r' := w942729 c' h' x x p.2 (m x)
    have s := r.trans (r'.symm p.2 (m x)) p.1 (m x) p.2
    rw [w801325 c x p.1, w801325 c' x p.2, w289015 c x p.1, w289015 c' x p.2]
    refine ⟨s.1, s.2.2, (v811181 _ p.1 p.2 s.1 r'.1).2, (v811181 c' (m x) p.1 r.2.1 s.1).2, v308409 p.1 p.2 s.1 s.2.1, fun k k' => ?_⟩
    have d := (w301269 c' p.1 (m x) (k x x ⟨p.1, m x⟩).1 (k' x x ⟨p.2, m x⟩).2).1
    exact ⟨d, v957874 d⟩
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    have r : R c' c x := ⟨r1, sym q p.1 r1 r2.ne', r2⟩
    exact (r.symm q p.1).trans (w942729 c' h' x₀ x q p.2) p.1 q p.2
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    exact ⟨(w301269 _ p.1 q r2 (h' x₀ x ⟨q, p.2⟩).1).1, (w301269 c p.2 q (h' x₀ x ⟨q, p.2⟩).2 r1).1⟩

end w675311.w776185
