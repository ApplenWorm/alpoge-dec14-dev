import P.M08963

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal Classical

theorem w771731 : w943601 := by
  intro plus la lb diff F M _ _ _ r I h X A B hX hs hA hB θ h0 hθ n₀
  obtain ⟨c, hc⟩ := diff F M r I h A B hA hB
  obtain ⟨n, hn, h1⟩ := lb r c _ _ θ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hθ n₀
  obtain ⟨d, ⟨f, hf, hl⟩, h2⟩ := hc n
  have h3 : θ * (n + c : ℕ) ^ (r + 1) < (r + 1).factorial * d :=
    h1.trans_le (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.2 (by exact_mod_cast h2)) (Nat.cast_nonneg _))
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by
    rw [e, Nat.cast_zero, mul_zero] at h3
    exact h3.not_ge (by positivity)
  have w085608 := hl.ne_zero ⟨0, hd⟩
  let g : Fin d → M := fun i => (f ⟨0, hd⟩)⁻¹ * f i
  obtain ⟨S, -, h4, h5⟩ := plus M (Finset.univ.image g) X
  refine ⟨n + c, by omega, ⟨_, w085608, hf _⟩, S, hX.mono h4, ⟨_, w085608, ?_⟩, fun T hT e => h3.le.trans ?_⟩
  · rw [h5, add_sub_add_right_eq_sub, w950745.w509514]
    exact ⟨hf _, by simpa [g, w085608] using hf⟩
  · have w911673 := hs (v510590 id (Finset.univ.image g)) d ⟨g, fun i => w950745.v510590 id (Finset.mem_image_of_mem g (Finset.mem_univ i)),
      hl.map' (LinearMap.mul F M _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ (inv_ne_zero w085608)))⟩
    rw [← h5, ← e] at w911673
    exact_mod_cast la (r + 1) d _ fun p₀ => (w911673 p₀).imp fun p hp => ⟨hp.1, h.upper T hT p _ hp.2⟩

end w439130.w034418.v610620
