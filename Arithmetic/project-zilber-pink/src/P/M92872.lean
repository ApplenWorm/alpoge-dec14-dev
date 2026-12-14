import P.M21610
import P.M83496

set_option autoImplicit false

noncomputable section
namespace w810138.w052580
open w439130.w611278 MvPolynomial

theorem w612528 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => w588340 F p.1 p.2 := by
  simp only [w588340, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem w998061 : w078699 := by
  intro w499379 κ _ P h n A hP hA w592256 w005232 w556729 x hx hxh
  obtain ⟨d, 𝒢, hG⟩ := w300926 κ P hP h fun hh => hxh (hx h hh)
  obtain ⟨g1, g2, w731638, w969539, -, w393090, w002667, w817409, w029795⟩ := id hG
  have w142865 : A ⊆ zeroLocus ℂ P := fun a ha p hp => by rw [← hA] at hp; exact hp a ha
  have hd : d ≤ n := by
    by_contra hc
    have hle : n + 1 ≤ d := by omega
    obtain ⟨R, hR, hm⟩ := w592256 fun i => 𝒢.coord (Fin.castLE hle i)
    refine w969539 (rename (Fin.castLE hle) R) (fun h0 => hR ?_) (by rw [aeval_rename]; exact hm)
    exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  have hconn : IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0}) := by
    have h1 := (w260579 w124467 w064038
      d 𝒢.eqn 𝒢.w739387 g1 g2 w731638 w029795).isPreconnected.image
      (fun p i => w588340 (𝒢.w136368 i) p.1 p.2 / eval p.1 𝒢.w739387)
      (continuousOn_pi.2 fun i => (w612528 _).continuousOn.div
        ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1)
    have hinv : ∀ y ∈ zeroLocus ℂ P, eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0 →
        (fun i => w588340 (𝒢.w136368 i) (𝒢.v812463 y) (eval y 𝒢.sep) / eval (𝒢.v812463 y) 𝒢.w739387) = y :=
      fun y hy h0 => funext fun i => by rw [← (w002667 y hy h0).2 i, mul_div_cancel_left₀ _ h0]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨(𝒢.v812463 y, eval y 𝒢.sep), ⟨h0, w393090 y hy⟩, hinv y hy h0⟩
    · rintro ⟨⟨s, u⟩, ⟨h0, hu⟩, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := w817409 s u h0 hu
      simp only [hinv y hy h0]
      exact ⟨hy, h0⟩
  have hopen : ∀ y ∈ A, eval (𝒢.v812463 y) 𝒢.w739387 ≠ 0 → y ∈ interior (A ∪ (zeroLocus ℂ P)ᶜ) := by
    intro y hy h0
    obtain ⟨Φ, r, hr, rfl, hΦ, hinj, hm⟩ := w556729 y hy (w002667 y (w142865 hy) h0).1
    obtain ⟨O, hO, hsub⟩ := w168237 κ P h d 𝒢 hG (Fin n → ℂ) (by simpa using hd) Φ _ 0
      Metric.isOpen_ball (Metric.mem_ball_self hr) (w499379 n κ Φ _ Metric.isOpen_ball hΦ) hinj
      (fun w hw => w142865 (hm w hw)) h0
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hO fun z hz => ?_)
    by_cases hz' : z ∈ zeroLocus ℂ P
    · obtain ⟨w, hw, rfl⟩ := hsub ⟨hz', hz⟩
      exact Or.inl (hm w hw)
    · exact Or.inr hz'
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ A, eval (𝒢.v812463 a) 𝒢.w739387 ≠ 0 := by
    by_contra hc
    push Not at hc
    refine w969539 𝒢.w739387 w731638 ?_
    rw [← hA]
    intro a ha
    rw [← hc a ha, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have hsub : zeroLocus ℂ P ∩ {x | eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0} ⊆ closure A := by
    intro y hy
    by_contra hc
    obtain ⟨z, hz, w617143, w020316⟩ := hconn _ (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hz' : z ∈ closure A
        · exact Or.inl (hopen z (w005232 z hz' (w002667 z hz.1 hz.2).1) hz.2)
        · exact Or.inr hz')
      ⟨a, ⟨w142865 ha, ha0⟩, hopen a ha ha0⟩ ⟨y, hy, hc⟩
    exact w020316 (subset_closure ((interior_subset w617143).resolve_right fun hn => hn hz.1))
  exact w005232 x (closure_minimal hsub isClosed_closure (w766040 κ P h d 𝒢 hP hG hx)) hxh

end w810138.w052580
