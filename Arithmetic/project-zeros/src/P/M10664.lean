module

public import P.M34069
public import P.M04769
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M86618
public import P.M41197
public import P.M27173
public import P.M35918
public import P.M68822
public import P.M07607

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498

open Classical

theorem w050974 (hH : w416668) (hT : w920300.v193216.w103517) (hF : w920300.Filter.w603929) :
    ∃ (w269188 : ℕ) (C₁ : ℝ), ∀ ce : ℕ, w269188 ≤ ce → ∀ β cp : ℝ, 0 < β → β ≤ 1 / 500 → 0 < cp →
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ϑ A₁ : ℝ, 0 < ϑ → 20 ≤ A₁ → ∃ A' h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ,
    ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m : ℕ, cp * n ≤ m → m ≤ n →
    ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ),
      (Fintype.card Λ : ℝ) ≤ x ^ a → w875043 η f → w876736 cp m η f → (∀ ℓ k, f ℓ k ≤ m) →
      (n : ℝ) * Real.log x ^ 3 ≤ side → (side : ℝ) ≤ 2 * n * Real.log x ^ 3 → e₀ ≤ side →
    ∃ N₁ eq eq₁ : ℕ, 1 ≤ N₁ ∧ (N₁ : ℝ) ≤ x ^ a' ∧ eq₁ ≤ eq ∧ eq ≤ side ∧
      (side : ℝ) - eq ≤ C * n ∧ (eq : ℝ) - eq₁ ≤ C * n ∧
    ∀ (w : w178017) (sc : w816080) (h E ρ o ε U δ : ℝ), w665743.w864537 ce c B x sc h → sc.n = n →
      0 ≤ E → E ≤ (n : ℝ) ^ 3 → ρ ≤ x ^ a →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
      0 ≤ o → o ≤ sc.T ^ (-(7 / 10 : ℝ)) → 0 ≤ ε → ε ≤ (n : ℝ) ^ (-C₁) → 0 ≤ δ → δ ≤ x ^ (-A') →
      w996456 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ S : w737879 w sc h η β ⌊cp * m / 2⌋₊ (w761229 m ⌊cp * m / 2⌋₊ Λ × Fin N₁) (2 ^ eq) (2 ^ eq₁)
        (w083648 f) ⌊Real.log (x ^ (-A₁)) / η⌋
        (h * w161261 η m ⌊cp * m / 2⌋₊ N₁ f * (eq * Real.log 2) +
          C * h * Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ N₁) * (E + n ^ 2))
        (x * Real.sqrt (Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ N₁)))
        (sc.T ^ (-(13 / 20 : ℝ)))
        (Real.sqrt (C * ⌊cp * m / 2⌋₊ * Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ N₁)))
        (3 * sc.n * Real.log sc.Y) (U / 2) (C * δ + x ^ (-(A₁ / 3))) (x ^ (-(A₁ / 3)))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
      ∃ ζ : ∀ α : w014402 m ⌊cp * m / 2⌋₊ Λ N₁, w551197 w sc (2 ^ eq) ((w083648 f α).w321324 h η),
        (∀ α, w648824.w464626 (ζ α)) ∧
        w623087 S.y (w889322.v361912 fun α => (ζ α).tow889322)
          ((C * ε + x ^ (-(A₁ / 3))) * Real.sqrt (Fintype.card (w014402 m ⌊cp * m / 2⌋₊ Λ N₁))) := by
  obtain ⟨w601006, hW⟩ := w148757.w454809 hH hT
  refine ⟨w601006, 2, fun ce hce β cp hβ w195375 hcp => ?_⟩
  obtain ⟨w355463, w734784, hW⟩ := hW ce hce cp hcp
  obtain ⟨w201609, hCf, hN⟩ := w148757.w441223 w355463 w734784 cp hcp
  refine ⟨w201609, hCf, fun ϑ A₁ w370961 hA₁ => ?_⟩
  obtain ⟨w333408, hW⟩ := hW (A₁ + 4) (by linarith)
  refine ⟨0, 4, by norm_num, fun a => ?_⟩
  obtain ⟨a', c, hcc, hN⟩ := hN ϑ A₁ w370961 hA₁ w333408 a
  refine ⟨a', c, fun B => ?_⟩
  obtain ⟨x₀, hx₀, hN⟩ := hN B
  refine ⟨x₀, fun x hx η w387727 w527486 n hn1 hn2 m hm1 w304552 Λ _ _ _ f e₀ side hΛ w685318 w015358 hfm hs1 w344415 he₀ => ?_⟩
  obtain ⟨N₀, κ, N', N'', eq', e₁, e₁', eq₂, e₃, w700772, w938284, w172159, w750103, hN1, w374197, w095754, w562510, w376072, w603485, hN⟩ :=
    hN x hx η w387727 w527486 n hn1 hn2 m hm1 w304552 (Fintype.card Λ) Fintype.card_pos hΛ side hs1 w344415
  refine ⟨N₀ * κ * N' * N'', eq₂, e₃, hN1, w374197, w095754, w562510, w376072, w603485, ?_⟩
  intro w sc h E ρ o ε U δ hS hn w076856 hE hρ w721042 w315701 w116903 ho hε0 hε w522544 _ w656390
  have hx1 : (1 : ℝ) ≤ x := hx₀.trans hx
  have hnum := hN sc.T h sc.Y E ρ o ε U δ hS.w487912 hS.w712866 (w249047 hS (by linarith)) hS.w771002 (w148757.w810841 hS) w076856 hE hρ
    w116903 ho hε0 hε w522544 w721042 w315701
  exact hW c w201609 A₁ β B x η n m Λ f e₀ side eq' e₁ e₁' eq₂ e₃ N₀ κ N' N'' w700772 w938284 w172159 w750103 w sc h E ρ o ε U δ hcc hS
    hn hβ w195375 w685318 w015358 hfm he₀ w076856 hε0 w522544 w116903 hnum w656390

end w920300.v599355
