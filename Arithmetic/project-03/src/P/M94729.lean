module
public import P.M43957

@[expose] public section

noncomputable section

namespace w439130.w611278

private lemma w352872 (w890153 : w518047) (g M : ℕ) (hM : 0 < M) :
    (w566588 M 1 : w935068 g M → ℂ) = fun _ => 1 :=
  funext ((w890153 g M hM 1).2.2)

theorem w553001 : w317068 := by
  intro hcyc hbij w890153 hrefl g M hM N₁ hC hN hB τ hτ L _ _ i y hy hζ _
  refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · rw [Module.finrank_self]
    norm_num
  intro F _ _ ρ hρ
  have e : (algebraMap L L ∘ y) = y := funext fun _ => rfl
  rw [e]
  obtain ⟨m₀, H⟩ := hN τ hτ L i y hy hζ F ρ hρ
  refine ⟨m₀, ?_, ?_⟩
  · obtain ⟨w568087, w546330⟩ := hy
    have w313712 := w352872 w890153 g M hM
    have w441061 : RingHom.ker ρ =
        w669031 L i τ M (Equiv.refl _) (w566588 M 1) := by
      rw [w313712, hrefl]
      exact hρ
    have w532567 : (fun c => w566588 M 1 c * w667951 M τ (Equiv.refl _ c)) =
        w568087 • (i ∘ y) := by
      funext c
      rw [w313712, one_mul, Equiv.refl_apply, w546330]
    have w912463 := H i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
      (fun c => ((w890153 g M hM 1).2.1 c).symm) τ w568087 hτ w441061 w532567
    rw [w313712] at w912463
    exact hB τ hτ L i y w568087 w546330 hζ F ρ hρ m₀ w912463
  · intro s
    obtain ⟨k, hk, w099518⟩ := (hcyc M hM L i s hζ).2
    obtain ⟨σ, hσ⟩ := hbij g M hM k hk
    obtain ⟨τ', κ, hτ', w441061, w532567⟩ := hC τ hτ L i y hy hζ F ρ hρ s k hk w099518 σ hσ
    exact ⟨τ', σ, w566588 M k, κ, hτ', (w890153 g M hM k).1, w441061, w532567,
      H s k hk w099518 σ hσ τ' κ hτ' w441061 w532567⟩

end w439130.w611278
