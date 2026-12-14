import P.M54061

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial w949381

theorem w285057 (h1 : v739701) (w310858 : w713533) (h1f : w335713) (h2 : w171972) (w228912 : w787071) (w560619 : w928867) (w864800 : w624679) (w004267 : w600746)
    (w754179 : w978397) (w145372 : w839217) (w206190 : w832637) (hT : w101724) (hV : w593562) (hR : w856905) : w301703 := by
  intro F hF ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs J pl w g τ γ M w513829 hτ w618899 hM w354958
  have w578897 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := w228912 ι κ φ n s k hι hκ hφ hn hnk hs
  have w786317 : 1 ≤ w468242 k := le_trans w578897 hk.le
  have w281186 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) w786317) w513829
  obtain ⟨x, hA, hG, -⟩ := w560619 ι φ s k hι hφ w578897 hs g τ γ (fun j f => v023688 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((w618899 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) w281186.le, by
      rw [div_le_iff₀ w281186]; linarith [((w618899 j hj).1 f).2.2.2]⟩, (w618899 j hj).2.2.1, (w618899 j hj).2.2.2⟩)
  have hM' : v023688 M ≤ ((w834666 ι κ φ n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  have w632629 : ((F (w834666 ι κ φ n s k x).k : ℕ) : ℝ) ≤ J := by
    refine le_trans ?_ w513829
    exact_mod_cast (show F (w468242 k) ≤ w305122 F k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ w786317))
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hF _ (hwf x) (hT ι κ φ n s k x w578897) J w632629 M hM hM'
  refine ⟨q, hq, w780477, w423175, ?_⟩
  intro y e ρ w446436 hρ w294486
  obtain ⟨p, hp, N, w062196, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (hV w864800 w206190 ι κ φ n s k hι hκ hφ hn hnk hs (F (w468242 k)) J pl w g τ γ M q y e ρ x w513829 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1⟩) w780477 w446436 (fun i => (hρ i).1) w294486 hA)
  refine ⟨p, hp, w062196, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => w062196 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, w157548⟩ := hR ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) w294486 hz
  exact w145372 h1 w310858 h1f h2 w004267 w754179 w206190 ι κ φ n s k hι hκ hφ hn hnk hs z ρ (fun j f => X (pl j f)) g τ γ x p N
    (w491099 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => v023688 (w565859 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => v023688 (w i f) / J)
    (fun c => ⟨(hρ c).1.1, w157548 c⟩) (fun j _ f => by rw [totalDegree_X]; exact w578897) hkp w844260 w360284
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (w927163 _ hrep) hA

end w439130.E.w735106
