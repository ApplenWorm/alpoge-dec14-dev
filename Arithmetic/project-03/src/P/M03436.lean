module
public import P.M63598

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

def w896971 : Prop :=
  ∀ g N : ℕ, 0 < N → 2 ∣ N → ∃ k : ℕ, 0 < k ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ y : w935068 g N → ℂ, y ≠ 0 →
      (∀ G : MvPolynomial (w935068 g N) ℂ, G.IsHomogeneous k →
        (∀ z, eval (w352600 N τ z) G = 0) → eval y G = 0) →
      ∃ z, ∃ κ : ℂ, y = κ • w352600 N τ z

theorem w923381 {g M : ℕ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {G : MvPolynomial (w935068 g M) ℂ}
    (hG : ∀ z, eval (w352600 M τ z) G = 0) :
    G ∈ w798904 ℂ (RingHom.id ℂ) τ M := by
  rw [w798904, RingHom.mem_ker]
  funext z
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ))
    (fun c z => w304546 M τ z c) G
  have hc : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp (RingHom.id ℂ)) = RingHom.id ℂ := by
    ext; rfl
  rw [hc] at h
  simpa [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval, w352600, Function.comp_def] using
    h.trans (hG z)

theorem w094379 (w094007 : w896971) : w044007 := by
  intro g
  refine ⟨2, two_pos, fun M hM hdvd τ hτ p hp hrel => ?_⟩
  obtain ⟨k, -, hk⟩ := w094007 g M hM hdvd
  obtain ⟨z, κ, hz⟩ := hk τ hτ p hp fun G _ hG =>
    hrel G (w923381 hG)
  refine ⟨z, κ, ?_, fun c => ?_⟩
  · rintro rfl
    exact hp (by simpa using hz)
  · simpa [w352600] using congrFun hz c

end w439130.w611278
