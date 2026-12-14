import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w241519 : w692673 := by
  intro k hT hO hA hF hC hP L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  have w544947 := k.w453110 hb
  obtain ⟨a, ha0, ha⟩ := w544947.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : v114827 fun b : w267866 L t => if w553964 (b.1 a) = 0 then (0 : ℝ) else 1 :=
    w544947.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (w544947.product a ha0).1 hφ
  set χ : w267866 L t → ℝ := fun b => if w553964 (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ v463997 χ := w544947.w327158.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (v463997 χ + 1) := by positivity
  have hs : v114827 ((ε / (v463997 χ + 1)) • χ) := w544947.map₂ (fun u _ => (ε / (v463997 χ + 1)) * u) _ _ (by simp) hi hi
  have hy : v114827 (φ + (ε / (v463997 χ + 1)) • χ) := w544947.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (v463997 χ + 1)) • χ with w590547
  have good : ∀ b : w267866 L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d, w767388 L t E n b.1 d (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ n G _ hM hG (by simpa [w590547, hχ, h0, h, w094607] using hc)
  have all : ∀ b : w267866 L t, ∃ n₀, ∀ n ≥ n₀, ∃ d, w767388 L t E n b.1 d (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, good b h⟩
    obtain ⟨S, M, P, hM, hc⟩ := hc b _ he
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n hn
    have h' : w553964 (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((w240364 one_ne_zero h0).1 (by rw [w094607, e]))
        ((w240364 h0 one_ne_zero).1 (by rw [w094607, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P n G _ hM hG (by simpa [w590547, hχ, h', w353121] using hc)
  choose n₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := w544947.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  refine ⟨y, max 3 (s.sup n₀), hy, ?_, fun b => ?_⟩
  · rw [w590547, w544947.w327158.add _ _ hφ hs, w544947.w327158.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (le_max_left _ _)
  obtain ⟨γ, hm⟩ := w544947.conj N b b' h
  obtain ⟨d, h1, z, μ, 𝒱, h2, h3⟩ := hn₀ b' _ ((Finset.le_sup hb').trans (le_max_right 3 _))
  have hm' : b.w492574 (j γ).τ b' := fun a => by rw [hj.base, hm a]
  obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d hm'
  obtain ⟨μ', w218542, w042049, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d μ 𝒱 z hm' h3
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, p1 h1, z, μ', w218542, e ▸ p2 z _ h2, w042049⟩

end w439130.w893729.v024315
