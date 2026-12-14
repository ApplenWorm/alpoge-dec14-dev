import P.M01934
import P.M69324
import P.M95843

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix Complex Filter Topology Metric w581521.L
open w581521.N (v298013 w165337)
open w581521.w964983 (w379299 v376252)
variable {D : w063846}

theorem v956908 (cn : w964983.w731612) : w777587 := fun D a => by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, w465394, hE⟩ := w596354 (D := D)
  obtain ⟨B, w858269, hB⟩ := w741118 a
  have w246440 : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (w246440 _ w964983.P.w350410)
  refine ⟨B * (1 + D.n * C * (E * C)), fun y hy γ hγ ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have w223984 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  rw [mul_assoc]
  refine hB _ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right K0) w223984) t (fun j => ⟨t0 j, ?_⟩) x hx _ ht
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', w425014, ra', e, hg⟩ := w568519 ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [w954675.w819044 ra'.1.2 e']
    exact w374647 e (by rw [w964983.Y.w902578, ← map_pow, pow_three', (a.w067924 j j j).2, map_zero])
  have w300559 : ad D.L ℂ (v337716 (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [w108612]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (w004499 w246440 w300559 z (w739387 a t0 (a.w115587.2 hx) w425014 ra' e' (by rw [hg]; exact ht) j)) w465394.le)
  obtain ⟨i, hi⟩ := w103532 γ⁻¹ (a.ind.ne_zero j)
  have r := fun i j => (h2 _ (w562004 (w020875 hγ) w425014) i j).1
  have e1 : (w656176 ℝ γ⁻¹ * g) *ᵥ D.y₀ = y := by
    rw [← mulVec_mulVec, hg, v089970, mulVec_mulVec, (w619373 γ).2, one_mulVec]
  rw [e1] at r
  have k := w949409 r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have w475049 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖y‖) / t j by ring, one_le_div₀ z] at w475049
  linarith

end w581521.Z.w384949
