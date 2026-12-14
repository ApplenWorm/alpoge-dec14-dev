import P.M63273
import P.M06368
set_option autoImplicit false

namespace w675311.K
open Matrix

theorem w074002.w687994 {R ι Λ : Type} [CommRing R] [Fintype ι] {κ : ι → Λ} {g h : Matrix ι ι R} (hg : w036615 κ g) (hh : w036615 κ h) :
    w036615 κ (g * h) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : κ i = κ l
  · rw [hh l j (h1 ▸ hij), mul_zero]
  · rw [hg i l h1, zero_mul]

theorem w887885 : w970317 → w622363 → w759449 := by
  intro al w962180 Ω ι Λ _ _ _ _ m κ x hx
  have hw : ∀ (I : Fin m → ι) (n : ι → ℕ), ∑ i, wt I i * n i = ∑ s, n (I s) := fun I n => (w074002.v892529 I n).symm
  have w713276 : ∀ h : Matrix ι ι Ω, h.det ≠ 0 → {I | v089970 h x I ≠ 0}.Nonempty := by
    intro h hh
    by_contra h0
    have h1 : ∀ I, v089970 h x I = 0 := fun I => by_contra fun hI => h0 ⟨I, hI⟩
    obtain ⟨h2, h3, -⟩ := al Ω ι m 0 (fun _ => 0) h⁻¹ h x
    rw [Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.2 hh), h3] at h2
    apply hx
    rw [h2]
    funext I
    exact Finset.sum_eq_zero fun J _ => by rw [h1, mul_zero]
  obtain ⟨S, ⟨h, hb, hd, rfl⟩, d, n, d0, c1, c2⟩ := w074002.v537254 (J := Fin m → ι) (ι := ι) wt
    {S | ∃ h : Matrix ι ι Ω, w036615 κ h ∧ h.det ≠ 0 ∧ S = {I | v089970 h x I ≠ 0}}
    ⟨_, 1, fun i j hij => Matrix.one_apply_ne fun e => hij (by rw [e]), by simp, rfl⟩ (by
      rintro S ⟨h, -, hd, rfl⟩ _
      have := (w713276 h hd).to_subtype
      exact w962180 ι _ fun s i => (wt (s : {I | v089970 h x I ≠ 0}).1 i : ℚ))
  simp only [hw] at c1 c2
  refine ⟨h, d, n, hb, hd, d0, c1, fun k _ φ l lb ln ld => ?_⟩
  obtain ⟨R, _, a, j, ψ, l', hj, ja, w663671, rfl, w890937⟩ := w074002.spec φ l ld
  have z : ∀ i i', (l'.map j) i i' = 0 → (l'.map ψ) i i' = 0 := fun i i' h0 => by
    have h1 : l' i i' = 0 := hj (by rw [map_zero]; exact h0)
    rw [Matrix.map_apply, h1, map_zero]
  have lb' : w036615 κ (l'.map ψ) := fun i i' hh => z i i' (lb i i' hh)
  have w990714 : w036615 n (l'.map ψ) := fun i i' hh => z i i' (ln i i' hh)
  obtain ⟨-, -, -, -, -, w142267⟩ := al Ω ι m d n (l'.map ψ) (l'.map ψ) (v089970 h x)
  obtain ⟨a7, w955566⟩ := (w142267 (fun i i' hh => w990714 i i' hh.ne) (fun i i' => by
    by_cases hh : n i = n i'
    · rw [if_pos hh]
    · rw [if_neg hh]; exact w990714 i i' hh)).2 c1 d0
  have a1 := (al Ω ι m d n (l'.map ψ) h x).1
  obtain ⟨c, c0, w684624, cs⟩ := c2 _ ⟨l'.map ψ * h, w074002.w687994 lb' hb, by rw [Matrix.det_mul]; exact mul_ne_zero w890937 hd, rfl⟩
    (fun I hI => w955566 I (by rw [← a1]; exact hI))
  refine ⟨c, c0, fun I hI => w684624 I ?_, cs⟩
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, -, -, w531508, -⟩ := al R ι m d n l' l' (a ∘ lead d n (v089970 h x))
  have w747348 := congrFun (w531508 k j).1 I
  have w583709 := congrFun (w531508 Ω ψ).1 I
  have e1 : j ∘ a ∘ lead d n (v089970 h x) = φ ∘ lead d n (v089970 h x) := funext fun J => ja _
  have e2 : ψ ∘ a ∘ lead d n (v089970 h x) = lead d n (v089970 h x) := funext fun J => w663671 _
  rw [e1, hI] at w747348
  have w462446 : v089970 l' (a ∘ lead d n (v089970 h x)) I = 0 := hj (by rw [map_zero]; exact w747348)
  rw [e2, ← a7, ← a1, Function.comp_apply, w462446, map_zero] at w583709
  apply h1
  have w810668 : lead d n (v089970 (l'.map ψ * h) x) I = v089970 (l'.map ψ * h) x I := if_pos h2
  rw [← w810668]; exact w583709.symm

end w675311.K
