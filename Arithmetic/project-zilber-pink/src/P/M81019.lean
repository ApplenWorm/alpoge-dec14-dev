import P.M01975
import P.M86607
import P.M22567
import P.M02182
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w725849
open Matrix w581521.L w581521.w476069
open w692049 (w555103)
open Lie (v298013)
open v011509 (w112899 w931262)
open w380013 (w590302 Lift w237790)
open w556393 (w584435 w686899 v885827 w619142 w225860)
variable {n l p N : ℕ} {H : w555103 n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem w809268 (w644784 : w380013.w460388) (s : w380013.w681938) (c₁ : ℕ) : w399838.Y.w213904 ((w399838.Y.w943200 s).v873474 (w399838.Y.w943200 c₁)) (w399838.Y.v836415 2) w399838.Y.w943200 fun c => 0 < c ∧ ∀ p (e : w380013.Loc p), e.tow681938 = s → c < p → c₁ < p ∧ p.Prime ∧ w590302 p e.W ∧
    (w584435 p e.W).IsMaximal ∧ Lift p e.w836620 ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.w836620 ∧ ∃ c₀, w509195 e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → w753623 e.H R ∧ w112899 e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.w226299
  obtain ⟨b, -, hb⟩ := w110075 _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := w644784.2 p e
  have w109143 : w509195 e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → w753623 e.H R ∧ w112899 e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (w858303 hp u (by omega)), w858303 hp u (by omega)⟩
  have M : (w584435 p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [w584435, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := v011509.w145921 d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have w087246 := q (e.W.comap c).toSubring fun u => v885041 M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, v537254 (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) w087246.2.1 w087246.2.2 w109143 hμ hp, b, w109143, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end w581521.w725849
