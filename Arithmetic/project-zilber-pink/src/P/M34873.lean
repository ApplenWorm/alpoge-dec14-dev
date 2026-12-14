module

public import P.M66888

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : w441728 → w049791 → ℕ → Prop}


private lemma w031619 {x d r c t : ℕ} {Ψ Φ w974855 : ℝ} (hr : 0 < r) (hx : x ≤ w974855) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * w974855 ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  have e : (x : ℝ) * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) =
      2 * (x * d * Ψ) + (d * r * c : ℕ) * x ^ 2 := by
    push_cast; field_simp; ring
  have := mul_le_mul (Nat.cast_le.2 ht) (pow_le_pow_left₀ x.cast_nonneg hx 2) (by positivity)
    (by positivity)
  rw [e]; linarith

lemma w621825 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ c', ∀ (𝒜 : w892357) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), w645653 𝒜 c nR N (w855738 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 →
    w645653 𝒜 c' nR (N + 6 * B) (w855738 fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hc⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, w501155, V, h1, hV, h2, h3, h4, h5⟩ := h
  refine (hc 𝒜 X X R Λ (w855738 π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) w501155 V hV
    (w576120 π) (fun k _ o => (h3 k o).map fun m => (m, (false, true), cl k)) (by simpa using h2)
    (fun k _ => h4 k) hK (fun ω hω => by simpa using v596482 (n := fun k o => n k o ω) (h5 ω hω) hB)
    (fun ω hω => ?_)).mono le_rfl h1 le_rfl le_rfl le_rfl
  simp only [w488775.v204373, Fintype.sum_unique, Bool.false_eq_true, ↓reduceIte, ← sum_div]
  exact div_le_div_of_nonneg_right (h5 ω hω) r.cast_nonneg

lemma w613669 (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, w359270 hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hc⟩ := w621825 D hr c
  refine ⟨c' + 6 + card D * r * c', fun 𝒜 nR N K w370372 s B w974855 Φ _ _ _ sd hΦ h => ?_⟩
  obtain ⟨X, _, _, π, Ψ, w273347, ⟨Y, _, e, w604643, comm⟩, state, w250974⟩ := h
  have H := hc 𝒜 X π nR N K B Ψ state ((Nat.mul_le_mul_right _ (by omega)).trans_lt sd.load)
    (w250974.trans hΦ)
  refine w418758.mono ⟨X, _, ‹_›, fun k => π k.1, _, w273347, ⟨Y, _, e, w604643, fun k => comm k.1⟩, H, ?_⟩
    (by omega) (Nat.le_add_right _ _) (Nat.add_le_add_left (Nat.mul_le_mul_right B (by omega)) N)
    (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left w370372 (by omega))
    (one_mul w974855).ge le_rfl
  simpa [Fintype.card_sigma] using
    w031619 hr w273347 w250974 (Nat.le_add_left _ (c' + 6))

end
end w357961.v810778.v900361
