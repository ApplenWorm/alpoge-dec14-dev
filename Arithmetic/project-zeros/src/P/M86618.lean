module
public import P.M53554
public import P.M52190
public import P.M18680

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

def w103517 : Prop :=
  ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c₀ sc g →
    w386538 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → w648824.w841544 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ), kl ≤ i₀ → i₀ + w202795 ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → w202795 = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∃ 𝓔 : Finset (w536022 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (w877402 𝓔 N) ∧
      (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        v477383.w623087 (w954675 (w := w) 𝓔 N ϖ R) (v477383.w062687 (5 * m : ℝ≥0) id (w204465 𝓔 N ϖ R)) (w648824.v670591 sc 6) ∧
        v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (w648824.v670591 sc 7) ∧
        (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : w536022 κ m, w551197 w sc N₁ (w715442 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
            Le (w137588 (𝓔 := 𝓔) (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R)
              (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))
              (C * m ^ 3 * √(ε * κ) + w648824.v670591 sc 7)) ∧
        ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : w049437 G κ m → ℕ) [∀ α, NeZero (q α)]
          (x : v617641 → w889322 w (∀ α, ZMod (q α))) (ρ : v617641 → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
          S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
          (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
          (∀ v, v477383.v974137 (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, v477383.w790130 (w889322.smul (w364621 v) (x v)) (Rx / ϖ) o) →
          (∀ v, Le (w690536 𝓔 N) (x v)
            (w889322.v361912 fun _ : G => v477383.w062687 (ρ v : ℝ≥0) id (v211162 (w := w) m v (w877402 𝓔 N))) (δ' * √(Fintype.card (w049437 G κ m)))) →
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
            ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : w049437 G κ m, w551197 w sc N₁ (w715442 g i₀ kl w202795 (α.1.2, α.2)), (∀ α, w648824.w464626 (ζ α)) →
            Le (w961946 (q := fun _ => N₁)) (w966174 ϖ Rx x)
              (v477383.add (w889322.w780036 (5 * m + w218967 fun v => (ρ v : ℝ≥0))) (w889322.smul (5 * m : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)))
              (C₀ * (C * m ^ 3 * √ε + δ' + e + o + w648824.v670591 sc 7) * √(Fintype.card (w049437 G κ m)))

private theorem w425000 {n : ℕ} {Y Θ : ℝ} (hn : 1 ≤ n) (hΘ : 100 ≤ Θ) (h : n * Real.log Y ≤ Θ) :
    Real.log Y ≤ Θ := by
  rcases le_or_gt (Real.log Y) 0 with h0 | h0
  · linarith
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

theorem w864162 (hF : w603929) (hH : w883580.w416668) : w103517 := by
  obtain ⟨c₀, w359813⟩ := w214250 hF hH
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨C, c, w821773, hc1, hc⟩ := w359813 ce hce
  obtain ⟨C₀, hu⟩ := w155091 c₀ ce
  refine ⟨C₀, C, c, ?_⟩
  intro w sc g hR w040182 hG w528228 he hT ε Θ m κ hε w316566 hη hκ hm hmn w394628 w263410 w886349 hY hΘ w641282 w671688 ϖ i₀ kl w202795 w794563 w407437 hϖ w550424
    w171090 N _ hN w587115
  obtain ⟨𝓔, w608516, hinj, w240261, w264725⟩ := hc w sc g hR w040182 hG w528228 he hT ε Θ m κ hε w316566 hη hκ hm hmn w394628 w263410 w886349 hY hΘ
    w641282 w671688 ϖ i₀ kl w202795 w794563 w407437 hϖ w550424 w171090 N hN w587115
  refine ⟨𝓔, w608516, hinj, w240261, fun R hR1 w043364 => ?_⟩
  obtain ⟨hs, w245098, w434411⟩ := w264725 R hR1 w043364
  exact ⟨hs, w245098, w434411, hu C c w821773 hc1 w sc g hR w040182 hG w528228 he hT ε Θ m κ hε w316566 hη hκ hm hmn w394628 w263410 w886349 (w425000 (hm.trans hmn) hΘ hY) hΘ w641282
    w671688 ϖ i₀ kl w202795 w794563 w407437 hϖ w550424 w171090 N hN w587115 𝓔 w608516 hinj w240261 R hR1 w043364 hs w245098 w434411⟩

end w920300.v193216
