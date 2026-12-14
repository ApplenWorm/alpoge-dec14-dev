import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w369112 : w304813 := by
  intro hm hS hE hV hR hP L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB β hβ h1 hd a a' i ha ha' s hs c y hc hgm hy
  have hl := (hm.chains L Ω F t ht hg X b S M hM hB β hβ).1
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  obtain ⟨l1, w609525, w603843, w348476, w668629⟩ := red a β.1
  obtain ⟨w079641, -, -, w536752, w492315⟩ := red a' β.1
  obtain ⟨-, w777485, -⟩ := red (a + a' + i) β.1
  have hbc : b.1 c ≠ 0 := by simpa using hc
  have w107972 : M.w393737 X (a + a' + i) β.1 (w656176 X.D i s) = b.1 c := by rw [hgm, w777485, hy, mul_one]
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hbc (by simpa [w289150.w393737] using w107972.symm)
  obtain ⟨r, r', f, f', γ, c₀, hf, hf', on, w937026, hc₀, hsum, hγ, ⟨l₀, w277462, h₀⟩, w619423⟩ :=
    hS Ω F F b.1 _ _ _ _ _ _ (w348476 (by omega)).1 l1 (w536752 (by omega)).1 w079641 (w348476 (by omega)).2 (w536752 (by omega)).2
      s hs.1 hs0
  have hμ : b.1 c₀ ≠ 0 := by simpa using hc₀
  rw [← Fintype.sum_prod_type' (f := fun l l' => (γ l l' • f l) ⊗ₜ[Ω] f' l')] at hsum
  have w307406 : ∑ p : Fin r × Fin r', (γ p.1 p.2 • f p.1) ⊗ₜ[Ω] f' p.2 ∈ w684590 X.D i :=
    (Submodule.smul_mem_iff _ hc₀).1 (hsum ▸ hs.2)
  have w674330 : ∀ p : Fin r × Fin r', M.w393737 X a β.1 (γ p.1 p.2 • f p.1) ≤ 1 := fun p => (w122085 on _ _).le.trans (hγ _ _)
  have w399631 : ∀ p : Fin r × Fin r', M.w393737 X a' β.1 (f' p.2) ≤ 1 := fun p => (w843165 w937026 _).le
  obtain ⟨v1, v2⟩ := hV L Ω F t ht hg X b S M hM a a' i β.1
  have up : b.1 c ≤ b.1 c₀ := by
    rw [← w107972, hsum, map_smul, w777485]
    exact mul_le_of_le_one_right' (v1 _ (sum_mem fun p _ => w083360 (w674330 p) (w399631 p)) w307406)
  obtain ⟨E, w400209, w238992⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a (b.1 c₀) (by omega) hμ
  obtain ⟨E', w152260, w669096⟩ := hP L Ω F t ht hg X b S M hM hB β hβ h1 hd a' (b.1 c₀) (by omega) hμ
  choose g hg' using fun p : Fin r × Fin r' => res _ (hγ p.1 p.2)
  have hrf : ∀ p : Fin r × Fin r', M.w785338 X a (γ p.1 p.2 • f p.1) β.1 = g p • M.w785338 X a (f p.1) β.1 := fun p => by
    simpa using (w668629 1 fun _ => f p.1).2 (fun _ => γ p.1 p.2) (fun _ => g p) (fun _ => (w843165 on _).le)
      fun _ => hg' p
  have key := hE L (S.K β.1) (S.X β.1) h1 E E' i _ ⟨sum_mem fun p _ => ?_, v2 _ _ _ w674330 w399631 w307406⟩ fun h0 => ?_
  · have w456038 : (4 * i : ℝ) ≤ E.v957260 + E'.v957260 := by exact_mod_cast key
    have w475049 := w876856 hbc up
    have w303567 := mul_le_mul_of_nonneg_right w456038 hl.le
    nlinarith
  · by_cases h : b.1 (γ p.1 p.2) = 1
    · rw [hrf]
      exact w343672 (Submodule.smul_mem _ _ (w238992 _ (hf _) (w843165 on _) (w619423 _ _ h).1))
        (w669096 _ (hf' _) (w843165 w937026 _) (w619423 _ _ h).2)
    · have : M.w785338 X a (γ p.1 p.2 • f p.1) β.1 = 0 := by
        by_contra h'
        exact h ((w122085 on _ _).symm.trans ((w603843 _ (w674330 p)).1 h'))
      rw [this, zero_tmul]
      exact Submodule.zero_mem _
  · have ind := ((w668629 r f).1 on).tmul_of_isDomain ((w492315 r' f').1 w937026)
    simp only [hrf, ← smul_tmul'] at h0
    have := Fintype.linearIndependent_iff.1 ind g h0 (l₀, w277462)
    exact (w603843 _ (w674330 (l₀, w277462))).2 ((w122085 on _ _).trans h₀) (by rw [hrf, this, zero_smul])

end w439130.w902588.v878938
