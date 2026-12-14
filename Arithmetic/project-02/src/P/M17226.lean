import P.M34654
import P.M68668
noncomputable section
namespace w439130.w618655
open MvPolynomial w902588 w237453

theorem w902554 : w809116 := by
  intro hC w513159 hP K _ _ _ u v D hu w573381
  refine ⟨⟨fun ⟨P, h1, h2⟩ y hy => w607936 hC P h1 h2 D y hy,
    fun H => w507645 hC w513159 hP u v D hu w573381 H⟩, ?_⟩
  intro Φ ψ hx
  have w575570 : Φ.D u = 1 := hx ▸ Φ.hD
  have fwd : ∀ y, aeval ![u, v] (w455305 D y) = 0 →
      aeval ![u, v] (w455305 D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (w455305 D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * Φ.D v = 0 := by
    intro y hy
    have := v113546 Φ.D ![u, v] (w455305 D y)
    rw [hy, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, w575570, mul_one] at this
    rw [w346851, w874676]
    exact this.symm
  constructor
  · rintro rfl; exact fwd
  · intro H
    have hu' : ∀ c : ℂ, u ≠ algebraMap ℂ K c := fun c h => by
      rw [h, Derivation.map_algebraMap] at w575570; exact zero_ne_one w575570
    obtain ⟨G, hG, w441061, w110546, w579870⟩ := w492460 hC w513159 hP u v (Or.inl hu')
    let w253539 := fun m : ℕ × ℕ => G.coeff (Finsupp.equivFunOnFinite.symm ![m.1, m.2])
    have he : w455305 D w253539 = G := hP.w069986 G D (fun j => by
      fin_cases j
      · exact w579870.trans w573381.le
      · exact w110546.trans hu.le)
    have h0 : aeval ![u, v] (w455305 D w253539) = 0 := by rw [he]; exact (w441061 G).2 dvd_rfl
    have h1 := H w253539 h0
    have h2 := fwd w253539 h0
    rw [w874676, he] at h1 h2
    have w713276 := w080959 u v (w740290 hu') hG w441061
    apply mul_left_cancel₀ w713276
    linear_combination h1 - h2

end w439130.w618655
