import Mathlib
import P.M33870
import P.M62015
import P.M58045
import P.M01456
import P.M71685
import P.M64436
import P.M13335
import P.M70521
import P.M21735
import P.M67685
import P.M08902
import P.M79027
import P.M55706
import P.M32734
import P.M95939

namespace v648205
namespace w636409

open NumberField IsDedekindDomain NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
theorem v278763 (hFE : w230043) (w673464 : w740790) (hhk : w632576)
    (w472461 : w784830) (hr : w590000) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∃ (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ) (a b : (Gal(L/K) →* ℂˣ) → ℕ),
      (∀ ψ ∈ w203552 K L, Core.w923874 (F ψ) (w043416 hr ψ).v471415
        (if ψ = 1 then 1 else 0) (a ψ) (b ψ) (if ψ = 1 then |(discr L : ℝ)| else 1)) ∧
      (∀ ψ, a ψ + b ψ = Module.finrank ℚ K) ∧
      Core.v783835 (fun s => ∏ ψ ∈ w203552 K L, F ψ s) := by
  classical
  have hex : ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = (w043416 hr ψ).v368909 s * (w043416 hr ψ).w040367 s :=
    fun ψ hψ => w790496 hhk w472461 _ (w617668 hr hab hψ)
  let w459039 : ℂ → ℂ := fun s =>
    v481545.w700534 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2)
  let G : (Gal(L/K) →* ℂˣ) → ℂ → ℂ := fun ψ => if h : ψ = 1 then w459039 else (hex ψ h).choose
  have w417284 : G 1 = w459039 := by simp [G]
  have w953530 : ∀ ψ (h : ψ ≠ 1), G ψ = (hex ψ h).choose := fun ψ h => by simp [G, h]
  have w728137 : ∀ s, ∏ ψ ∈ w203552 K L, G ψ s = v481545.w700534 hFE L s :=
    w259225 hFE hr hab G w417284 (fun ψ h => by
      rw [w953530 ψ h]; exact ⟨(hex ψ h).choose_spec.1, (hex ψ h).choose_spec.2.2⟩)
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard : ∀ c : w043154 K, c.w340140.card ≤ nrRealPlaces K := fun c =>
    (Finset.card_le_univ _).trans_eq rfl
  refine ⟨G, fun ψ => if ψ = 1 then nrRealPlaces K + nrComplexPlaces K else
      nrRealPlaces K - (w043416 hr ψ).w340140.card + nrComplexPlaces K,
    fun ψ => if ψ = 1 then nrComplexPlaces K else
      (w043416 hr ψ).w340140.card + nrComplexPlaces K, ?_, ?_, ?_⟩
  · intro ψ hψ
    by_cases h : ψ = 1
    · subst h
      simp only [ite_true]
      rw [w417284]
      have hc : (w043416 hr (1 : Gal(L/K) →* ℂˣ)).v471415 =
          fun n => (v481545.w253713 K n : ℂ) := funext (w226271 hr)
      rw [hc]
      exact w990349 w673464 hFE w472461 K L
    · simp only [h, ite_false]
      rw [w953530 ψ h]
      obtain ⟨hd, w955860, heq⟩ := (hex ψ h).choose_spec
      refine ⟨hd, w955860, ?_, le_refl 1, ?_, ?_⟩
      · intro s hs
        have h0 : v481545.w700534 hFE L s = 0 := by
          rw [← w728137 s]
          exact Finset.prod_eq_zero hψ (by rw [w953530 ψ h]; exact hs)
        exact v481545.w397567 w673464 hFE L h0
      · intro n
        have h1 := w043154.w651271 (w043416 hr ψ) n
        have h2 := v481545.w485372 (K := K) n
        have hsum : nrRealPlaces K - (w043416 hr ψ).w340140.card + nrComplexPlaces K +
            ((w043416 hr ψ).w340140.card + nrComplexPlaces K) = Module.finrank ℚ K := by
          have := hcard (w043416 hr ψ); omega
        rw [hsum]
        exact h1.trans h2
      · intro s hs
        have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have w000881 : (hex ψ h).choose =ᶠ[nhds s]
            fun z => (w043416 hr ψ).v368909 z * (w043416 hr ψ).w040367 z :=
          Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => heq z hz)
        have hl : logDeriv (hex ψ h).choose s =
            logDeriv (fun z => (w043416 hr ψ).v368909 z * (w043416 hr ψ).w040367 z) s := by
          simp only [logDeriv_apply, w000881.deriv_eq, w000881.eq_of_nhds]
        rw [hl]
        exact w102938 (w043416 hr ψ) hs
  · intro ψ
    by_cases h : ψ = 1
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]
      have := hcard (w043416 hr ψ); omega
  · intro s
    simp only [w728137]
    exact v481545.w790054 hFE L s

end

end w636409
end v648205
