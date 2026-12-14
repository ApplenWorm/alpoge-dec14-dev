import P.M70493
import P.M08914
import P.M82021
import P.M88036

namespace w595962

open w242173.K Matrix w439130.w611278 w439130.w611278.w960567 MvPolynomial

private theorem w447717 {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (a : V (Fin g)) :
    w352600 N Ω (w443008 Ω a) = ex (-(w040329 a.1 ⬝ᵥ w443008 Ω a)) • fun b => w855666 b * v779970 N Ω a b := by
  funext b
  have e := congrFun (w177509 (P := (Ω, w443008 Ω a)) h b) (.inl (.inl true))
  simp only [w899672, w457676, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, w393588,
    w485562, one_mul] at e
  rw [w352600, e, Pi.smul_apply, smul_eq_mul, w791820 h, w284339 h.1, ← mul_assoc, mul_mul_mul_comm,
    ← w340837, neg_add_cancel, w340790, one_mul]

theorem w706225 : w755114 w184670 := by
  intro g N k hN h₂ hk
  refine ⟨Nat.mul_pos hN hk, fun τ G h hG hz z => ?_⟩
  have even := even_iff_two_dvd.2 h₂
  obtain ⟨P, hP⟩ := w421579.w867373 h
  obtain ⟨a, rfl⟩ := P.surjective z
  have link (a) : eval (w352600 N τ (w443008 τ a)) G = 0 ↔
      eval (fun b => w855666 b * v779970 N τ a b) G = 0 := by
    rw [w447717 h, w310208 hG, mul_eq_zero_iff_left (pow_ne_zero _ (w384488 _))]
  rw [hP, link]
  by_contra ne
  obtain ⟨l, hl⟩ := (w884518.eval (x := fun a b => w855666 b * v779970 N τ a b) (w := 1)
    (fun b => (w884518.const _).mul (w727009 h even b)) hG).w163248 h even (Nat.mul_pos hN hk).ne'
    dvd_rfl (Function.ne_iff.2 ⟨a, ne⟩)
  refine hl ((link _).1 ?_)
  rw [v422919, w371225, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact hz l.1 l.2

end w595962
