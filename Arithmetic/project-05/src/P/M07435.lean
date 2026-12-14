module
public import P.M40234

@[expose] public section

noncomputable section
namespace w439130.w000119.v692232
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w874774

theorem v381339 {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ))) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end w874774

theorem w103239 : ∀ (_ : w490031) (_ : w204510), w874774 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have w054075 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := w606670.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [w423200.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, w767044, hh, hδ, w060340⟩ := hκ p hp K (Fin 2) (w158898 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ w054075
  refine ⟨h, δ, w767044, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (w202732 hγ (w952297 (fun _ => Nat.succ_pos m) hh) w060340)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have w468990 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact w874774.v381339 hIc)
  simpa using w468990

end w439130.w000119.v692232
