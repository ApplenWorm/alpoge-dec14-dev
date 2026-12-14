import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w251790 : w883143 := by
  intro w265480 K w779923 L Ω F _ _ _ _ _ _ t ht X b S M hP n hn q hq
  have cl := w265480.w482450
  have hM := K.fill L Ω F t ht X b S M hP
  have one : ∀ q ∈ X.R n 0, (∀ i, M.w393737 X n i q ≤ 1) → ∀ w z, w549286 b.1 w z → w (q / X.D z ^ n) ≤ 1 := by
    intro q hq w573381 w z hw
    obtain ⟨β, hβ⟩ := hP.centre w hw.w214752
    obtain ⟨a1, a2, a3, -⟩ := w779923 L Ω F t ht X b S M hP β n q
    have h1 := hβ _ ⟨fun x hx => (eq_or_ne q 0).imp (fun h => by rw [h, zero_mul]) fun h => by
      have := (x.w428718 h).1 ((w183966 cl).1 hq x)
      rw [a3 h x hx]
      simpa [neg_le_iff_add_nonneg] using this, a1 ▸ w573381 _, a2 ▸ w573381 _⟩
    have w586492 : M.gen X β ≠ 0 := fun h => by simpa [h, w289150.w393737] using (K.w083519 L Ω F t ht X b S M hP β).2.1
    have h2 : w ((M.gen X β)⁻¹ / X.D z) ≤ 1 := by
      have := ((K.w672110 L Ω F t ht X b).1 w z hw).2 (M.par β)
      rw [w289150.gen, inv_div, div_right_comm, map_div₀]
      split_ifs
      · exact div_le_one_of_le₀ this (by simp)
      · simpa using this.trans (hβ _ (hP.par β).1)
    rw [show q / X.D z ^ n = q * M.gen X β ^ n * ((M.gen X β)⁻¹ / X.D z) ^ n by
      rw [mul_assoc, ← mul_zpow, ← mul_div_assoc, mul_inv_cancel₀ w586492, one_div, inv_zpow, div_eq_mul_inv],
      map_mul, map_zpow₀]
    exact mul_le_one' h1 (by lift n to ℕ using hn; rw [zpow_natCast]; exact pow_le_one' h2 _)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty_iff.2 S.pos) fun i => M.w393737 X n i q
  have up : ∀ w z, w549286 b.1 w z → w (q / X.D z ^ n) ≤ M.w393737 X n i q := fun w z hw => by
    obtain ⟨c, hc⟩ := hM.group i (q / X.D (M.z i) ^ n)
    by_cases c0 : c = 0
    · have : q = 0 := by
        simpa [zpow_ne_zero n (K.vertex L Ω F t ht X b S M hP i).2.2] using
          (map_eq_zero _).1 (hc.trans (by rw [c0, map_zero]))
      simp [this]
    have cp : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using c0)
    have := one _ (Submodule.smul_mem _ c⁻¹ hq) (fun j => by
      rw [w182671 hM, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← hc]
      exact (Finset.le_sup (f := fun i => M.w393737 X n i q) (Finset.mem_univ j)).trans hi.le) w z hw
    rwa [smul_div_assoc, hw.w567911, map_inv₀, inv_mul_le_iff₀ cp, mul_one, ← hc] at this
  have e : w460837 X n b.1 q = M.w393737 X n i q := IsGreatest.csSup_eq
    ⟨⟨_, _, (K.vertex L Ω F t ht X b S M hP i).2.1, rfl⟩, by rintro _ ⟨w, z, hw, rfl⟩; exact up w z hw⟩
  exact ⟨e ▸ up, e.trans hi.symm⟩

end w439130.w902588.w880667
