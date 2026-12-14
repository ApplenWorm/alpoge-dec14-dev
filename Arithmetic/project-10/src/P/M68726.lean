import P.M72764
import P.M01112

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w909699 (hf : w928867) (w573381 : w488056) (hs : w624679) (w206190 : w832637) : w176993 := by
  intro ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517 Q J z ρ u g τ γ w513829 hH
  have w281186 : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (w782495 k)) w513829
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ v023688 (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h w281186
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, w059894⟩ := hf ι φ s k c1 w915672 (by omega) w550517 g τ γ (fun j f => v023688 (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) w281186.le, by
      rw [div_le_iff₀ w281186]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, w573381 hs w206190 ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 Q J z ρ u g τ γ x w513829 ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((w059894 i f).1 hi).2), hA, hG⟩

theorem w777504 (h1 : v739701) (w310858 : w713533) (h1f : w335713) (h2 : w171972) (w228912 : w787071) (w560619 : w928867) (w723646 : w488056) (w864800 : w624679) (w004267 : w600746) (w754179 : w978397) (w145372 : w839217)
    (w206190 : w832637) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), w965529 ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 w915672 w905775 w383179 w550517
  obtain ⟨hk, hwf⟩ := w228912 ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517
  refine ⟨w186908 ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ w513829 hH
    obtain ⟨x, hV, hF⟩ := w909699 w560619 w723646 w864800 w206190 ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 Q J z ρ u g τ γ w513829 hH
    refine ⟨w834666 ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, w491099 (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN w360284 hR
    exact w145372 h1 w310858 h1f h2 w004267 w754179 w206190 ι κ φ n s k c1 c2 w915672 w905775 w383179 w550517 z ρ u g τ γ x p N _ _
      (fun i f => v023688 (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN w360284 (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1

theorem w023217 (h1 : v739701) (w310858 : w713533) (h1f : w335713) (h2 : w171972) (w228912 : w787071) (w560619 : w928867) (w723646 : w488056) (w864800 : w624679) (w004267 : w600746) (w754179 : w978397) (w145372 : w839217)
    (w206190 : w832637) : w574104 w468242 :=
  w976558 (w777504 h1 w310858 h1f h2 w228912 w560619 w723646 w864800 w004267 w754179 w145372 w206190)

theorem w131044 (h1 : v739701) (w310858 : w713533) (h1f : w335713) (h2 : w171972) (w228912 : w787071) (w560619 : w928867) (w723646 : w488056) (w864800 : w624679)
    (w388816 : w501882) (w249836 : w933089) (w170105 : w270486) (w518698 : w129761) (w525934 : w366746) (w926846 : w988078) (w754179 : w978397) (w145372 : w839217) (w206190 : w832637) :
    w574104 w468242 :=
  w023217 h1 w310858 h1f h2 w228912 w560619 w723646 w864800 (w388816 h1f w206190 w249836 w170105 w518698 w525934 w926846) w754179 w145372 w206190

end w439130.w949381
