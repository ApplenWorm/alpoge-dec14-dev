import P.M60607
import P.M86570

namespace w595962.v240081

open w242173.K w544855

variable {e C : ℕ → ℕ → ℕ} {d G : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem w016201 (j : ℕ) (x : ℕ × ℕ × ℕ) : x.2.2 ≤ ((w505802 e C d G)^[j] x).2.2 := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih => exact le_trans (by simp only [w505802]; omega) (ih (w505802 e C d G x))

private theorem w623600.mono {g k} {X : w544855 g k Γ} {D D' H H'} (h : X.w623600 D H) (hD : D ≤ D') (hH : H ≤ H') :
    X.w623600 D' H' := by
  obtain ⟨⟨L, _, _, i, y, a, b, c⟩, S, s, t⟩ := h
  exact ⟨⟨L, _, ‹_›, i, y, a, b.trans hD, c.trans hH⟩, S, s, t.trans hH⟩

theorem w414320 : w379968 → w656138 → w581091 → w840618 → w064460 → w955403 := by
  intro rules w013556 zero restrict low e C w771921 G Γ X d a η i₀ hd fixed height
  have w009972 := height.1
  suffices key : ∀ j g k (Y : w544855 g k Γ) (φ : Hom Y X) b ν B, g < j → g ≤ G → φ.v917309 → 0 < ν →
      ν • a - φ.real b ∈ X.v610481 → X.v728938 a ((w505802 e C d G)^[j] (k, ν, B)).2.2 η from
    key _ G 1 X (.v011996 X) a 1 1 G.lt_succ_self le_rfl Hom.w539934 one_pos (by simp [Hom.v011996])
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro g k Y φ b ν B hj hG hφ w366876 hb
    have up := w016201 (e := e) (C := C) (d := d) (G := G) j (w505802 e C d G (k, ν, B))
    rw [Function.iterate_succ_apply]
    change B + k + ν + ν ^ 2 * w189785 e C d (G + k) ≤ _ at up
    obtain ⟨f₁, h₁⟩ := (rules _ _ _ X a η fixed).2 ν _ w366876.ne' hb
    obtain ⟨p₁, p₂⟩ := w013556 _ _ _ X _ _ Y φ b hφ
    have f₂ := p₁.1 f₁
    rcases eq_or_ne g 0 with rfl | g₀
    · exact ⟨ν, w366876, by omega, .inl (by rwa [Subsingleton.elim b 0, map_zero, sub_zero] at hb)⟩
    by_cases test : Y.w141148 (w899227 e C d (G + k)) b
    · have one : 1 ≤ ν ^ 2 := Nat.one_le_pow _ _ w366876
      refine ⟨ν, w366876, by omega, .inr ⟨g, hG, k, by omega, Y, φ, b, hφ, hb, w623600.mono
        (low e C w771921 _ _ _ Y d _ b _ g₀ (by omega) i₀ hd f₂ ((p₂ i₀ f₂ _).1 (h₁ height)) test) (by nlinarith) ?_⟩⟩
      rw [← mul_assoc, mul_comm _ (_ ^ 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_self.trans up) w009972
    obtain ⟨p, q, hp, hq, x, hx⟩ := zero _ _ _ Y (w899227 e C d (G + k)) (G + k + w899227 e C d (G + k)) b (by omega)
      (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _) f₂ test
    obtain ⟨g', hg', Y', φ', hφ', range⟩ := restrict _ _ _ Y _ p q (Nat.factorial_ne_zero _) hp hq
    obtain ⟨b', hb'⟩ := range x
    refine ih g' _ Y' (φ.comp φ') b' _ _ (by omega) (by omega) (hφ.comp hφ') (mul_pos w366876 (Nat.factorial_pos _)) ?_
    have := add_mem (nsmul_mem hb (w486558 (G + k + w899227 e C d (G + k))).factorial) (φ.w786240 hx)
    rw [map_sub, map_nsmul, ← hb', smul_sub, sub_add_sub_cancel, ← mul_smul, mul_comm] at this
    exact this

end w595962.v240081
