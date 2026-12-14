import Mathlib
import P.M83901
import P.M89722
import P.M51130

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.I.w179731

open MvPolynomial Filter Topology
open scoped MatrixGroups

noncomputable section

theorem w625921 (g : SL(2, ℤ)) :
    (g 0 0 : ℂ) * (g 1 1 : ℂ) - (g 0 1 : ℂ) * (g 1 0 : ℂ) = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem w644064 (g : SL(2, ℤ)) {z : ℂ} (hz : 0 < z.im) :
    (g 1 0 : ℂ) * z + (g 1 1 : ℂ) ≠ 0 := by
  intro h
  have w588651 : ((g 1 0 : ℤ) : ℝ) * z.im = 0 := by
    have h2 := congrArg Complex.im h
    simpa using h2
  have hc : (g 1 0 : ℂ) = 0 := by
    rcases mul_eq_zero.1 w588651 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : (g 1 1 : ℂ) = 0 := by
    rw [hc, zero_mul, zero_add] at h
    exact h
  have h3 := w625921 g
  rw [hc, hd] at h3
  simp at h3

theorem w774498 {n : ℕ} {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ => eval (fun k : S0 => z k) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have w990265 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p + q)) =
        fun z => eval (fun k : S0 => z k) p + eval (fun k : S0 => z k) q := by
      funext z; simp
    rw [w990265]
    exact hp.add hq
  | mul_X p k hp =>
    have w990265 : (fun z : Fin n → ℂ => eval (fun k : S0 => z k) (p * X k)) =
        fun z => eval (fun k : S0 => z k) p * z k := by
      funext z; simp
    rw [w990265]
    exact hp.mul (differentiable_apply (k : Fin n))

theorem w393542 {n : ℕ} {α0 : w099071.w558414 n} {α : ℂ → Fin n → ℂ} (hg : w099071.I.w767388 α0 α)
    {S0 : Finset (Fin n)} (Q : MvPolynomial S0 ℂ) :
    (∀ u ∈ w099071.v017302, eval (fun k : S0 => α u k) Q = 0) ↔ Q ∈ w099071.I.w235974 α0 S0 :=
  hg _ (w774498 Q).differentiableOn

theorem w860860 {σ : Type} (Nf w673381 : σ → Polynomial ℂ) (Q : MvPolynomial σ ℂ) :
    ∃ P E : Polynomial ℂ, ∀ s : ℂ, (∀ k, (w673381 k).eval s ≠ 0) →
      E.eval s ≠ 0 ∧ eval (fun k => (Nf k).eval s / (w673381 k).eval s) Q * E.eval s = P.eval s := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, 1, fun s _ => ⟨by simp, by simp⟩⟩
  | add p q hp hq =>
    obtain ⟨w047994, w926895, h1⟩ := hp
    obtain ⟨w260135, E2, h2⟩ := hq
    refine ⟨w047994 * E2 + w260135 * w926895, w926895 * E2, fun s hs => ?_⟩
    obtain ⟨e1, f1⟩ := h1 s hs
    obtain ⟨e2, f2⟩ := h2 s hs
    refine ⟨by simp [e1, e2], ?_⟩
    simp only [map_add, Polynomial.eval_add, Polynomial.eval_mul, ← f1, ← f2]
    ring
  | mul_X p k hp =>
    obtain ⟨P, E, h⟩ := hp
    refine ⟨P * Nf k, E * w673381 k, fun s hs => ?_⟩
    obtain ⟨e, f⟩ := h s hs
    refine ⟨by simp [e, hs k], ?_⟩
    simp only [map_mul, eval_X, Polynomial.eval_mul, ← f]
    field_simp
    rw [mul_div_assoc, div_self (hs k), mul_one]

theorem w100530 {σ : Type} (w : σ → MvPolynomial σ ℂ) (x : ℂ → σ → ℂ) (v : σ → ℂ)
    (s0 : ℂ) (hx : ∀ k, HasDerivAt (fun s => x s k) (v k) s0)
    (hw : ∀ k, eval (x s0) (w k) = v k) (Q : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) Q) (eval (x s0) (MvPolynomial.mkDerivation ℂ w Q)) s0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.derivation_C] using hasDerivAt_const s0 a
  | add p q hp hq =>
    have w990265 : (fun s => eval (x s) (p + q)) = fun s => eval (x s) p + eval (x s) q := by
      funext s; simp
    rw [w990265]
    exact (hp.add hq).congr_deriv (by simp [map_add])
  | mul_X p k hp =>
    have w990265 : (fun s => eval (x s) (p * X k)) = fun s => eval (x s) p * x s k := by
      funext s; simp
    rw [w990265]
    refine (hp.mul (hx k)).congr_deriv ?_
    rw [Derivation.leibniz, MvPolynomial.mkDerivation_X]
    simp only [map_mul, eval_X, smul_eq_mul, map_add, hw k]
    ring

theorem w305592 {n : ℕ} (P : w099071.w558414 n) (u : ℂ) (k : Fin n) (m : ℕ) :
    P.β (u + m) k = P.β u k + (m : ℂ) * (P.e k : ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := w099071.w558414.w158440 P (u + m) k
    push_cast
    rw [← add_assoc, h, ih]
    ring

end

end w099071.I.w179731

namespace w099071.I

open MvPolynomial Filter Topology
open scoped MatrixGroups

theorem w480324 : w099071.I.w124080 := by
  intro n X γ P w218603 w926297 Q hQ
  have hQa := (w179731.w393542 w926297 Q).2 hQ
  apply (w179731.w393542 w926297 _).1
  intro u hu
  have w967849 : ∀ k : Fin n, 0 < (P.β u k).im := fun k => w099071.P.w171634.w857373 P hu k
  let Nf : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 0 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 0 1 : ℤ) : ℂ)
  let w673381 : X.S0 → Polynomial ℂ := fun k => Polynomial.C ((γ k 1 0 : ℤ) : ℂ) *
    (Polynomial.C (P.β u k) + Polynomial.X * Polynomial.C (P.e k : ℂ)) + Polynomial.C ((γ k 1 1 : ℤ) : ℂ)
  have hN : ∀ k s, (Nf k).eval s = (γ k 0 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 0 1 : ℂ) := by
    intro k s; simp [Nf]
  have hD : ∀ k s, (w673381 k).eval s = (γ k 1 0 : ℂ) * (P.β u k + s * (P.e k : ℂ)) + (γ k 1 1 : ℂ) := by
    intro k s; simp [w673381]
  have w564942 : ∀ (m : ℕ) k, (w673381 k).eval (m : ℂ) ≠ 0 := by
    intro m k
    rw [hD]
    apply w179731.w644064
    simpa using w967849 k
  obtain ⟨w728383, E, w647901⟩ := w179731.w860860 Nf w673381 Q
  have w022361 : ∀ m : ℕ, w728383.eval (m : ℂ) = 0 := by
    intro m
    have hum : u + m ∈ w099071.v017302 := by
      have hu' : 0 < u.im := hu
      show 0 < (u + m).im
      simpa using hu'
    have h0 := hQa (u + m) hum
    obtain ⟨_, h1⟩ := w647901 m (w564942 m)
    rw [← h1]
    have w990265 : (fun k : X.S0 => (Nf k).eval (m : ℂ) / (w673381 k).eval (m : ℂ)) =
        fun k : X.S0 => w099071.I.w040099 γ P (u + m) k := by
      funext k
      simp only [w099071.I.w040099, w099071.v089970, w099071.w091073, w179731.w305592, hN, hD]
    rw [w990265, h0, zero_mul]
  have hP0 : w728383 = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ)) Nat.cast_injective
    intro m
    exact w022361 m
  have w000881 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ k, (w673381 k).eval s ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    exact (Polynomial.continuous (w673381 k)).continuousAt.eventually_ne (by simpa using w564942 0 k)
  let x : ℂ → X.S0 → ℂ := fun s k => (Nf k).eval s / (w673381 k).eval s
  have w029106 : (fun s => eval (x s) Q) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
    filter_upwards [w000881] with s hs
    obtain ⟨hE, h1⟩ := w647901 s hs
    rw [hP0, Polynomial.eval_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hE
  let v : X.S0 → ℂ := fun k => (P.e k : ℂ) / ((γ k 1 0 : ℂ) * P.β u k + (γ k 1 1 : ℂ)) ^ 2
  have hx : ∀ k, HasDerivAt (fun s => x s k) (v k) 0 := by
    intro k
    have hD0 := w564942 0 k
    have h := (Polynomial.hasDerivAt (Nf k) 0).div (Polynomial.hasDerivAt (w673381 k) 0) (by simpa using hD0)
    refine h.congr_deriv ?_
    have w557112 := w179731.w625921 (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [v, Nf, w673381, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_zero, zero_mul, add_zero, zero_add, one_mul]
    field_simp
    linear_combination (P.e k : ℂ) * w557112
  have hw : ∀ k, eval (x 0) (w099071.I.w669254 (w099071.I.w162896 γ P X.S0 k) k) = v k := by
    intro k
    have hD0 := w564942 0 k
    have w557112 := w179731.w625921 (γ k)
    rw [hD] at hD0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hD0
    simp only [x, v, hN, hD, w099071.I.w669254, w099071.I.w162896, w099071.I.v728589, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, add_zero]
    push_cast
    field_simp
    linear_combination (P.e k : ℂ) * ((γ k 0 0 : ℂ) * (γ k 1 1 : ℂ) - (γ k 0 1 : ℂ) * (γ k 1 0 : ℂ) + 1) * w557112
  have w197245 := w179731.w100530 _ x v 0 hx hw Q
  have w783849 : HasDerivAt (fun s => eval (x s) Q) 0 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq w029106
  have w107972 := w197245.unique w783849
  have hx0 : x 0 = fun k : X.S0 => w099071.I.w040099 γ P u k := by
    funext k
    simp [x, hN, hD, w099071.I.w040099, w099071.v089970, w099071.w091073]
  rw [hx0] at w107972
  exact w107972

end w099071.I
