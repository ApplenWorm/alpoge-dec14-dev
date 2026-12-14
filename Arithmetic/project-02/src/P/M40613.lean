import P.M01273
import P.M83621

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w883855 : w295280 := by
  intro cl w733344 fl dl w785338 fa g k d C a u β φ f hk hg ⟨r, hr, hd, w573381⟩ hφ hf
  have h₀ : (0 : ℂ) ∈ ball 0 r := mem_ball_self hr
  have hp := (w573381 0 h₀).2.2 φ f hφ hf
  have hA := w733344.1 g _ (w573381 0 h₀).2.1
  obtain ⟨⟨h, hh⟩, -, -, w423081⟩ := fl _ g k φ f hA hk hp.1 hp.2.1
  obtain ⟨χ, E, P, H, han, w004413, hH⟩ :=
    w620169 cl w785338 fa d h₀ hd (fun s hs => ⟨(w573381 s hs).1, (w573381 s hs).2.1⟩) hk hg a h
  have w518293 := (hH 0 h₀).2 φ f h (u 0) hφ hf (fun i => (w004413 i).symm) hp
  refine ⟨fun z i => (∑ j, P i j (z.1, z.2.1) * z.2.2 ^ (j : ℕ)) / E (z.1, z.2.1), h,
    ⟨χ, (han (0, β) h₀).1.continuousAt, ?_, ?_⟩, fun w hw i => ?_⟩
  · obtain ⟨c, hc, w643909⟩ := (dl _ g k φ f hA hk hp.1 hp.2.1).2.2.1 _ h hp.2.2.2 hh
    refine w070559 (χ := fun T => χ (0, T)) (w714236 (u 0).2).ne_zero hc
      ((han (0, β) h₀).1.continuousAt.comp (Continuous.prodMk_right (0 : ℂ)).continuousAt) ?_
    filter_upwards [(w423081 d (u 0) hp.2.2.1).1] with T hT
    obtain ⟨-, w795580, hb⟩ := (w423081 d (u 0) hp.2.2.1).2 T
    rw [← w643909 T (w636419 hT w795580 (hb hT)), (w518293 T hT).1]
  · filter_upwards [isOpen_ball.mem_nhds h₀] with s hs
    obtain ⟨-, hC, w618899⟩ := w573381 s hs
    let φ' : (C s).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
    let f' : (C s).ring := ⟨(C s).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
    let h' : Fin k → (C s).ring := fun i => ⟨H s i, (hH s hs).1 i⟩
    have hp' := w618899 φ' f' rfl rfl
    have key := (hH s hs).2 φ' f' h' (u s) rfl rfl (fun _ => rfl) hp'
    obtain ⟨⟨b', hb'⟩, -, -, w909681⟩ := fl _ g k φ' f' (w733344.1 g _ hC) hk hp'.1 hp'.2.1
    have hbij := (w909681 d (u s) hp'.2.2.1).2
    have hx : ∀ T, ((u s).F T).Separable → ∀ x ∈ w715738 φ' T, ∀ i,
        (∑ j, P i j (s, T) * x f' ^ (j : ℕ)) / E (s, T) = x (h' i) := fun T hT x hx i => by
      rw [← (key T hT).2.2 x hx i, mul_div_cancel_left₀ _ (key T hT).2.1]
    refine ⟨fun z hz => w045599 z.2 (han (s, z.1) hs).2.1 (han (s, z.1) hs).2.2 (key z.1 hz.2.1).2.1, ?_,
      fun T hT => ?_⟩
    · choose M hM using fun i => hb'.v983619 (h' i) β 1
      refine ⟨∑ i, |M i|, fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
      obtain ⟨x, w254762, hxz⟩ := ((hbij z.1).2.2 hz.2.1).surjOn
        (mem_rootSet.2 ⟨(hbij z.1).1.ne_zero, by simpa using hz.2.2⟩)
      have hxi := hx z.1 hz.2.1 x w254762 i
      simp only at hxz ⊢
      rw [← hxz, hxi]
      exact ((hM i x (w254762.symm ▸ hz.1)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i))
    · rw [← (key T hT).1]
      exact w613387 hT ((hbij T).2.2 hT) h'
        (fun Y i => (∑ j, P i j (s, T) * Y ^ (j : ℕ)) / E (s, T)) (hx T hT)
  · simp only
    rw [← (w518293 _ hw).2.2 w rfl i, mul_div_cancel_left₀ _ (w518293 _ hw).2.1]

end w439130.w705092.w742786
