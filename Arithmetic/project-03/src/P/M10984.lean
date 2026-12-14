module
public import P.M26281
public import P.M22441

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w659939 (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (w859874 F) := by
  rcases F.support.eq_empty_or_nonempty with h | ⟨m, hm⟩
  · simp [w859874, h]
  · refine Real.log_nonneg ?_
    have hc : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
      have := mem_support_iff.1 hm
      exact_mod_cast Int.one_le_abs this
    exact hc.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm)

theorem w977420 : w157894 := by
  unfold w157894
  intro w967068 w070761 w911673 w188932 w655704 w528978 w027095 w788802 n d k K h e t₀ ν κ hd hκ hA w395855
  obtain ⟨hn, ht₀, w243701, hh, w810295, w809222⟩ := hA
  intro F hF ha
  obtain ⟨D, hD0, w973610, w238492⟩ := w967068 d F (by omega) hF ha
  refine ⟨D, hD0, ?_, ?_⟩
  · refine w973610.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [w659939 F]))
    exact_mod_cast w809222
  intro x y hx hy hxy hF0 p hp hkp w105227 lam s τ w605702 hs w551961 w532044 hτ1 w703474 hτ2 w378263
  have w462590 : ¬ (p : ℤ) ∣ D := fun h' => w105227 (dvd_mul_of_dvd_right h' _)
  have hpxy : ¬ (p : ℤ) ∣ x * y := fun h' => w105227 (dvd_mul_of_dvd_left h' _)
  obtain ⟨ha0, hsq⟩ := w238492 p w462590
  obtain ⟨α, β, w948087, hprim, hind⟩ := w070761 p n d F (by omega) hF.1 ha0 hsq
  obtain ⟨Q, w307765, hQ, w129428⟩ := w395855 p α β hprim
  have hS : ∑ l : Fin 2, (w635352 n l - 1) ≤ 2 * (n - 1) := by simp [w635352, Fin.sum_univ_two]
  obtain ⟨f, δ, w029106, hfh, hδ, w916922⟩ := w655704 (2 * (n - 1)) e p (by omega) (w080701.w702044 p) (Fin 2) (w635352 n) Q e
    (fun _ => hn) hS w307765 hQ le_rfl
  refine ⟨w199037 p _ _ (X 0 * X 1) ^ (2 * h), ?_, w788802 p n h F x y hn hpxy⟩
  refine w023000 w528978 hn w029106 hfh (by omega) w810295 hQ w916922 (fun I hI => ?_) w532044 w703474
  refine w311627 w027095 w911673 w188932 hn (by omega) hF.1 w948087 hprim hind hQ w129428 w243701 (by omega) hκ w605702 hs
    w551961 w532044 hτ1 w703474 hτ2 w378263 I ?_
  have h4 : ((t₀ + 2 * (2 * (n - 1)) : ℕ) : ℝ) ≤ ν := by exact_mod_cast (by omega : t₀ + 2 * (2 * (n - 1)) ≤ ν)
  push_cast at h4 hI ⊢
  linarith

end w439130.v447140
