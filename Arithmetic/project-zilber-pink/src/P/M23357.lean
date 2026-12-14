module
public import P.M17682
public import P.M19582
import P.M61223

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem v768555 {c : ℕ → ℕ} (hc : w653020 p c) {K : Type} [Field K] [CharP K p] [Infinite K]
    {E : Type} [Ring E] [Algebra K E] (D : ℕ) {t : v174850 (w088082 dep) →₀ E} (ht : w710721 p K t)
    (w469651 : ∀ I (β : v973332 dep), p ^ (D + β.1.2 + 1) ≤ w731930 p I β → t I = 0) :
    ∃ ϱ ν, Lift p K D t (w888348 p dep c K) ϱ ν := by
  obtain ⟨A, _, _, f, T, hf, hT, w734129, w573381⟩ := ht.v343950
  obtain ⟨n, M, hb, hM, w107972⟩ := w458571.w503276 hc ht w469651 hf hT w734129 w573381
  obtain ⟨M', ν, g⟩ := hb.w510091 hc
  exact ⟨_, _, w458571.w172881 hc hb g hM w107972⟩
end w357961.w560388.w846893
