import P.M68241

set_option autoImplicit false
noncomputable section
namespace w581521.Z.w384949
open Matrix Complex Filter Topology Metric w581521.L
open w581521.N (v298013 w165337)
open w581521.w964983 (w379299 v376252)
open w581521.w964983.Y
open w581521.w964983.P (w350410)
variable {D : w063846}

theorem w739387 (a : D.w498032) {t : Fin a.m → ℝ} (t0 : ∀ j, 0 ≤ t j) {x : w295602 D.n ℝ} (hx : x ∈ D.X) {g g' : w427199 D.n ℝ} (w425014 : w379299 D g)
    (ra' : w379299 D g') (e : g' * g = 1) (ht : D.w062698 (a.w366591 fun j => I * t j) x (g *ᵥ D.y₀)) (j : Fin a.m) :
    ∀ ζ ∈ ball (0 : ℂ) (t j), ∃ p, w165337 D (D.e2 (ζ • v337716 (g' *ᵥ fun i => (a.N j i : ℝ)))) D.y₀ p := fun ζ hζ => by
  have w109143 := w337615
  obtain ⟨p, hp⟩ := a.pos (Pi.single j ζ + fun j => I * t j) (fun k => by
    rcases eq_or_ne k j with rfl | n
    · have := (abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      rw [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]
      linarith [neg_abs_le ζ.im]
    · rw [Pi.add_apply, Pi.single_eq_of_ne n, zero_add, I_mul_im, ofReal_re]
      exact t0 k) x hx
  have hp1 : w165337 D (D.e2 (a.w366591 (Pi.single j ζ)) * D.e2 (a.w366591 fun j => I * t j)) x p := by
    rw [← (w109143 D).2.1]; exact hp
  have hp2 := (w354353 w109143 hx (w038680 w109143 a _) ht (w038680 w109143 a _)).2 hp1
  have hp3 := (w354353 w109143 w350410 (w731153 w425014.1) (w104969 w425014 w350410) (w038680 w109143 a _)).1 hp2
  have w431311 := (w354353 w109143 w350410 (N.w019269.w165106 (w038680 w109143 a _) (w731153 w425014.1)) hp3 (w731153 ra'.1)).1 (w104969 ra' hp3.1)
  have w617143 : a.w366591 (Pi.single j ζ) = ζ • v337716 fun i => (a.N j i : ℝ) := by
    rw [w063846.w498032.w366591, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    exact congrArg _ (funext fun i => (ofReal_intCast _).symm)
  refine ⟨g' *ᵥ p, ?_⟩
  rw [w801708, ← mulVec_smul, ← w617143, w505297 (w731153 ra'.1) (w310978 e)]
  exact w431311

end w581521.Z.w384949
