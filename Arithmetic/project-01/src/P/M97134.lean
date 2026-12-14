import P.M53518
import P.M70798

noncomputable section

open MvPolynomial w439130.V.w052580 w439130.w733592 w439130.w733592.w214604

namespace w439130.w772194.v795747

variable {k K : Type} [Field k] [Field K] [Algebra k K] {s d : ℕ}

def w811989 (Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (hg : ∀ l, (g l).IsHomogeneous d)
    (h : ∃ l, aeval Y.x (g l) ≠ 0) : w546665 Y :=
  ⟨1, s, fun _ => g, fun _ => d, 1, fun _ => 0, one_pos, fun _ => hg, fun _ => h⟩

theorem w322330 (Y : v827334 k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) (h : ∃ l, aeval Y.x (g l) ≠ 0) (O : ValuationSubring K) {p m : ℕ}
    {ω : w187923 k K p m} (hω : w311490 g d Y.x O ω) : (w811989 Y g hg h).v024771 O ω := by
  obtain ⟨t, c, z, hc, hz, hsum⟩ := hω
  by_cases hoff : w193029 g d Y.x O
  · refine ⟨t, c, z, fun _ _ _ => none, fun a e i => (hz a e i).2 hoff, fun a => ?_, hsum⟩
    simpa [w811989] using hc a
  · simp only [w193029, not_forall, not_exists, not_le] at hoff
    obtain ⟨b, -, hb, hlt⟩ := hoff
    obtain ⟨l₀, -⟩ := id h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (aeval Y.x (g l)))
      ⟨l₀, Finset.mem_univ _⟩
    refine ⟨t, c, z, fun _ _ _ => some (0 : Fin 1), fun a e i => Or.inr ⟨rfl, aeval Y.x (g l) / Y.x b ^ d,
      ⟨b, l, hb, rfl, fun l' => hl l' (Finset.mem_univ _)⟩, hlt l⟩, fun a => ?_, hsum⟩
    simpa [w811989] using hc a

theorem w283276 (hFI : w665913) : w360671 := by
  intro k K _ _ _ _ Y n s d g hn hk hg h ⟨w592256, m, ω, hind, hreg⟩
  obtain ⟨G, e, hG, w860779, hfin⟩ := w088089 hFI hk Y (w811989 Y g hg h) hn w592256 ω hind
    fun i O hO => w322330 Y g hg h O (hreg i O hO)
  refine ⟨G * X 0, e + 1, hG.mul (isHomogeneous_X _ _), by simpa [Y.x_zero] using w860779, fun F _ _ T hF => ?_⟩
  let φ : Projectivization F (Fin (Y.M + 1) → F) → Fin (Y.M + 1) → F := fun x j => (x.rep 0)⁻¹ * x.rep j
  have w713276 : ∀ x : Projectivization F (Fin (Y.M + 1) → F), aeval x.rep (G * X 0) ≠ 0 →
      x.rep 0 ≠ 0 ∧ aeval x.rep G ≠ 0 := by
    intro x hx
    rw [map_mul, aeval_X] at hx
    exact ⟨right_ne_zero_of_mul hx, left_ne_zero_of_mul hx⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F T hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx, w895189, w254762⟩, rfl⟩
    obtain ⟨h0, w736210⟩ := w713276 x w895189
    refine ⟨inv_mul_cancel₀ h0, w280190 Y hx (inv_ne_zero h0), ?_, fun O hO j b hb hy => Or.inl ?_⟩
    · change aeval (fun i => (x.rep 0)⁻¹ * x.rep i) G ≠ 0
      rw [w013223.w306198 hG]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) w736210
    · obtain ⟨l, hl⟩ := w254762 O hO b (right_ne_zero_of_mul hb) fun i => by
        have := hy i
        simp only [φ] at this
        rwa [mul_div_mul_left _ _ (inv_ne_zero h0)] at this
      refine ⟨l, ?_⟩
      change 1 ≤ O.valuation (aeval (fun i => (x.rep 0)⁻¹ * x.rep i) (g l) / ((x.rep 0)⁻¹ * x.rep b) ^ d)
      rwa [w013223.w306198 (hg l), mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero h0))]
  · rintro x ⟨-, w895189, -⟩ x' ⟨-, w572698, -⟩ hxx'
    have h0 := (w713276 x w895189).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep 0 * (x'.rep 0)⁻¹, funext fun i => ?_⟩
    have hi := congrFun hxx' i
    simp only [φ] at hi
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← hi, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

end w439130.w772194.v795747
