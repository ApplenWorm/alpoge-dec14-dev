module

public import P.M07105
import P.M80834

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev w557457 (D w886607 : Type) :=
  Σ q : w050441 D w886607 ⊕ w161820 D w886607, Fin (q.elim (fun _ => 640) fun _ => 1279)

open w357961.v810778.v900361.v895175 in
theorem star (D w886607 : Type) [Fintype D] [Fintype w886607] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : w892357) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.v364617 → 𝒜.k < 𝒜.km →
    w679305 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    w645653 𝒜 c nR N (fun (k : D × w084172 D w886607 × w084172 D w886607) b o => (w855738 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × w084172 D w886607 × w084172 D w886607) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.v115716 c' ≤ 𝒜.nb →
    w645653 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : w557457 D w886607) b => w356495 π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (w161820 D w886607) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (w050441 D w886607 ⊕ w161820 D w886607) (Fin 5) v490912 (by rintro (_ | _) <;> simp)
    (card (w050441 D w886607) * (c₁ + 2) + card (w084172 D w886607 × w084172 D w886607) + card (w161820 D w886607 × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (w161820 D w886607) + t + card (w084172 D w886607) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, w501155, V, hR, w504173, hst, w994911, hK, hΨ⟩ hz hB hnb w240261 => ?_⟩
  have hG : 4 * card (w161820 D w886607) ≤ (t + 4) * card (w161820 D w886607) := Nat.mul_le_mul_right _ (by omega)
  have w845572 : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', w688142, s₁⟩ := v891008 ok hk hψ w504173 (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (w881320 (by omega))) w240261)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (w943200.fin.mono (by omega)) w016631)) w240261) hst
  obtain ⟨n', hn'⟩ : ∃ n' : w227138 D w886607 → X → (R ⊕ ((w161820 D w886607 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have w474155 : ∀ k o, w300739 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (w994911 k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have w795795 : ∀ ω, w767388 𝒜.σ₁ (w980239 w501155 (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (w997852 hω)
  have hμ := fun o => hc₁ ▸ w500362 (fun u b => Sum.inr (u, b)) o w474155
  have w581994 : ∀ ω o g row, (v665522 n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * w910061 (v665522 n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    w833488 (c := w910061 (w377696 (n' · · ω) o g)) (by have := w768196 (n := (n' · · ω)) o g; have := hK' (v994369 g) o ω; omega)
  have s₂ := v895175.v629579 (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => v596482 (w795795 ω hω) hB) s₁
  have s₃ := w393974 (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => w356495 π q b) _ (2 * K) _ (3 * B) _ _ V' w688142
    (fun q b => (w356495 π q b).injective)
    (fun q p o => (w418340 (fun k o => (w474155 k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => w118237 (fun _ _ => rfl) (w581994 ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (w876668 (fun _ _ => rfl) (w581994 ω)).trans (Nat.mul_le_mul_left 3 (v596482 (w795795 ω hω) hB)))
    fun ω hω => w674304 (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (w343827 hω)
      (w795795 ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (w161820 D w886607) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (w161820 D w886607) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (w161820 D w886607) + c₂ : ℝ) ≤ c' := by
      have : t * card (w161820 D w886607) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end w357961.v810778.v900361
