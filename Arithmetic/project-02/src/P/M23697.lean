import P.M03148

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w826779 (w733344 : w223670) {g : ℕ} {C : w569116 ℂ g} (hg : 0 < g) (hC : C.v225906)
    (hn : IsIntegrallyClosed C.ring) : ¬ C.w839332 := by
  rintro ⟨T, hT, w462571⟩
  have w473837 := w733344.1 g C hC
  obtain ⟨B, -, hB, -, -, -, hBA⟩ := (w733344.2 C.ring g w473837).2.2.2
  have hint : IsIntegral C.ring T :=
    IsIntegral.of_pow (n := 2 * g) (by omega) (isIntegral_algebraMap (x := (⟨_, w462571 _ le_rfl⟩ : C.ring)))
  have hmem : T ∈ C.ring := hBA.1 hn ▸ (hB T).2 ⟨hint, _, w462571 _ le_rfl, pow_ne_zero _ hT.v915263,
    pow_succ T (2 * g) ▸ w462571 _ (Nat.le_succ _)⟩
  have hempty : {j : ℕ | ∀ y ∈ C.ring, y.order ≠ -j} = ∅ := eq_empty_of_forall_notMem fun j hj =>
    hj _ (pow_mem hmem j) (by simpa using (hT.pow j).v490586)
  have h := w473837.2
  rw [hempty, encard_empty] at h
  exact hg.ne (Nat.cast_injective (R := ℕ∞) h)

theorem w023768 : w530263 := by
  intro cl w733344 pf mm w341874 w731930 g R _ _ _ _ C hg hC hs
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, h, hh, w926297⟩ := w341874 g (2 * g + 6) ((4 * g + 3) + 2) R C hC hs le_rfl hd
  refine ⟨h, hh, fun n X _ U ρ ψ θ hρ w178376 hU w245098 => ?_⟩
  have w107972 : ∀ x, (C.map (ρ x)).v225906 := fun x => ((cl g R C hC).2.2.2.2 ℂ (ρ x)).1
  obtain ⟨y, hy₁, hy₂, -, hy⟩ := pf g (2 * g + 6) ((4 * g + 3) + 2) X continuousSubalgebra C.w658876
    (fun x => C.map (ρ x)) (fun _ j => a j) (fun _ => 0) (by omega) (by omega) hd (fun x => ⟨w107972 x, rfl⟩)
    (fun j w => hρ (C.c j w)) (fun _ => continuous_const) fun _ => continuous_const
  have w829438 : ∀ x (φ f : (C.map (ρ x)).ring), φ.1 = shift (C.map (ρ x)) (2 * g + 6) (fun j => a j) →
      f.1 = (C.map (ρ x)).f (2 * g + 6 + 1) → w486150 φ f (y x) := fun x φ f hφ hf =>
    (hy x φ f hφ (hf.trans (w535229 _ _).symm) _).2 rfl
  have hyg : ∀ x, (y x).w767388 := fun x => by
    obtain ⟨φ, hφ, -⟩ := cl.w083346 (w107972 x) (k := 2 * g + 6) (by omega) fun j => a j
    obtain ⟨f, hf, -⟩ := cl.w083346 (w107972 x) (k := 2 * g + 6 + 1) (by omega) 0
    exact w926297 (ρ x) φ f (y x) (w178376 x) hφ (w829438 x φ f hφ (hf.trans (w535229 _ _)))
  refine w731930 n (2 * g + 6) (4 * g + 3) X U y ψ θ (by omega) (by omega) hU
    ((continuous_pi hy₁).prodMk (continuous_pi hy₂)) hyg fun σ hσ => ?_
  have hmm := fun N e C' hm hb => mm g (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => C.map (ρ x)) ∘ σ) C'
    (fun j => a j) (y ∘ σ) (by omega) hd hm hb fun s => ⟨w107972 _, hyg _, w829438 _⟩
  obtain ⟨⟨N, e, C', hm, hb, hψ, hθ⟩, w425588⟩ := w245098 σ hσ
  constructor
  · obtain ⟨u, hu, hc, hn⟩ := hmm N e C' hm hb
    exact ⟨N, -e, u, hu, hc, by simpa using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, C', hm, hn⟩ := w425588 h₀
    obtain ⟨r, hr, -, w573381, -⟩ := hm.2
    obtain ⟨u, hu, hc, hn'⟩ := hmm N 0 C' hm
      (w826779 w733344 hg (w573381 0 (mem_ball_self hr)).2 hn)
    exact ⟨N, u, by simpa using hu, hc, hn'.2 hn⟩

end w439130.w705092.w742786
