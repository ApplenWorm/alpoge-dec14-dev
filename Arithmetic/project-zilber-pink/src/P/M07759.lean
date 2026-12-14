import P.M53159
import P.M58825
import P.M41451
import P.M15912
set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138
open w299695 (E w524132)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def w128378 : Prop := ∀ (κ : Type) [Fintype κ], ∀ R₀ : ℕ, w524132 R₀ → Fintype.card κ ≤ R₀ → ∃ e : ℕ, e ≤ E 5 R₀ ∧
  ∀ (ι : Type) (N : ℕ) (A : ι → κ → ℤ) (b : ι → ℤ),
  (∀ i, |b i| ≤ N ∧ ∀ k, |A i k| ≤ N) →
  (∀ x : κ → ℚ, (∀ i, ∑ k, (A i k : ℚ) * x k = 0) → x ∈ Submodule.span ℚ
    {y | ∃ z : κ → ℤ, (∀ k, |z k| ≤ (N + 2) ^ e) ∧ (∀ i, ∑ k, A i k * z k = 0) ∧ y = fun k => (z k : ℚ)}) ∧
  ((∃ x : κ → ℝ, ∀ i, ∑ k, (A i k : ℝ) * x k = b i) → ∃ (q : ℕ) (z : κ → ℤ), 0 < q ∧ q ≤ (N + 2) ^ e ∧
    (∀ k, |z k| ≤ (N + 2) ^ e) ∧ ∀ i, ∑ k, A i k * z k = q * b i)
def w030776 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔩 : Lie (g + r)) T N, w869835 c T → w496948 𝔩 T → w117227 𝔩 N →
  ∃ (q : ℕ) (v₀ : w772616 g r ℤ) (s₀ : w599178 r ℤ) (w431854 : Lie (g + r)), 0 < q ∧ q ≤ (N + 2) ^ e ∧ s₀.IsSymm ∧
    (∀ i j, |v₀ i j| ≤ (N + 2) ^ e) ∧ (∀ i j, |s₀ i j| ≤ (N + 2) ^ e) ∧
    w773707 (v453658 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) w431854 𝔩 ∧ v599993 g r ∈ w431854.normalizer ∧
    (w668408 𝔩 T → v599993 g r ∈ w431854) ∧ w591806 (v918797 w431854).toSubmodule ((N + 2) ^ e) ∧ w591806 (v527400 w431854) ((N + 2) ^ e) ∧
    w591806 (v638756 w431854) ((N + 2) ^ e)
def w357124 : Prop := ∀ g r (c : ℝ), 0 < c → ∀ R₀ : ℕ, w524132 R₀ → g ≤ R₀ → r ≤ R₀ → c⁻¹ ≤ R₀ → ∃ e : ℕ, e ≤ E 10 R₀ ∧
  ∀ (𝔥 : Lie (g + r)) T N, w869835 c T → w668408 𝔥 T → w117227 𝔥 N →
  ∃ (h l : w613553 (g + r) × w613553 (g + r) → v460876 (g + r) ℤ), (∀ k i j, |h k i j| ≤ (N + 2) ^ e ∧ |l k i j| ≤ (N + 2) ^ e) ∧
    v015092 𝔥 = Submodule.span ℂ (Set.range fun k => toC (v886128 (h k))) ∧
    ∀ Y, Y ∈ v015092 𝔥 ↔ ∀ k, (toC (v886128 (l k)) * Y).trace = 0
namespace w642562
def w682730 : Prop := ∃ e : ℕ, e = 6 ∧ ∀ (𝔸 Λ Γ : Type) [AddCommGroup 𝔸] [AddCommGroup Λ] [LinearOrderedCommGroupWithZero Γ]
  (j : Λ →+ 𝔸) (H : ℤ) (K lam : Γ) (φ ψ : 𝔸 → Γ), w812906 j H K lam φ ψ → (∀ a, ψ a ≠ 0) →
  (∀ P Q, ψ (P + Q) * ψ (P - Q) ≤ (K * lam) ^ e * (ψ P * ψ Q) ^ 2 ∧
    (ψ P * ψ Q) ^ 2 ≤ (K * lam) ^ e * (ψ (P + Q) * ψ (P - Q))) ∧
  (∀ P x (n : ℕ), 0 < n → n • x ∈ j.range → ψ (P + x) ≤ (K * lam) ^ e * ψ P) ∧
  (∀ P (n : ℕ), ψ P ^ n ^ 2 ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ (n • P) ∧
    ψ (n • P) ≤ (K * lam) ^ (e * (n ^ 2 + 1)) * ψ P ^ n ^ 2) ∧
  ∀ (r : ℕ) (p : Fin r → 𝔸) (B : Γ) (m : Fin r → ℤ) (n : ℕ), 1 ≤ B → (∀ i, ψ (p i) ≤ B ∧ 1 ≤ B * ψ (p i)) →
    (∀ i i', i ≠ i' → ψ (p i + p i') ≤ B ∧ 1 ≤ B * ψ (p i + p i')) → ∑ i, |m i| ≤ n →
      ψ (∑ i, m i • p i) ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) ∧ 1 ≤ (B * K * lam) ^ (e * (n ^ 2 + 1)) * ψ (∑ i, m i • p i)
theorem w293906.mono {g r M b b' : ℕ} (h : w293906 g r M b) (e : b ≤ b') : w293906 g r M b' := fun m n R hR hb =>
  h m n R hR (e.trans hb)
end w642562
end w228282

namespace w056784.R
open w810138 w299695
variable {g r M a b R₀ : ℕ} (hB₀ : w524132 R₀)
include hB₀
theorem w502888 (ha : a ≤ R₀) (hb : b ≤ R₀) : a + b ≤ E 1 R₀ := v791119 (k := 0) hB₀ (by repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
theorem w246701 (hg : g ≤ R₀) : Fintype.card (w613553 g) ≤ E 1 R₀ := v791119 (k := 0) hB₀ (by simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
theorem w888683 (hg : g ≤ R₀) : Fintype.card (w613553 g × w613553 g) ≤ E 1 R₀ := w938564 hB₀ (Le.w525027 (Le.v570375 hg))
theorem w324704 (hg : g ≤ R₀) : Fintype.card ((w613553 g × w613553 g) × (w613553 g × w613553 g)) ≤ E 1 R₀ := w938564 hB₀ (Le.w109297 (Le.v570375 hg))
theorem w249631 (hg : g ≤ R₀) (hM : M ≤ R₀) : Fintype.card (w529675 g M) ≤ E 1 R₀ :=
  v791119 (k := 0) hB₀ (by simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide))
theorem w286677 (hg : g ≤ R₀) (hr : r ≤ R₀) (hM : M ≤ R₀) : Fintype.card (w228282.w247873 g r M) ≤ E 1 R₀ := by
  have : Fintype.card (w228282.w247873 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right ((Fintype.card_subtype_le _).trans (by simp)) 1)
  exact this.trans (v791119 (k := 0) hB₀ (by repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)))
theorem shift {j B c X Y : ℕ} (hb : b ≤ R₀) (hc : c ≤ R₀) (hY : Y ≤ 2 ^ X ^ c) (h : B ≤ E j (b + Y)) :
    B ≤ E (j + 1) (R₀ + X) := by
  have h1 := hb.trans (Nat.le_add_right R₀ X)
  have h2 := hc.trans (Nat.le_add_right R₀ X)
  have h3 := Nat.le_add_left X R₀
  replace hB₀ := hB₀.mono (Nat.le_add_right R₀ X)
  generalize R₀ + X = R at *
  rw [← w579519]
  exact h.trans (w689939 j ((Nat.add_le_add_left hY b).trans (v791119 (k := 0) hB₀ (by repeat' first | exact w299695.Le.v570375 (w299695.up (by with_reducible assumption) (by norm_num)) | exact w299695.Le.v570375 (w299695.w718892 _ (by with_reducible assumption)) | (with_reducible first | apply w299695.Le.add | apply w299695.Le.mul | apply w299695.Le.pow | apply w299695.Le.max) | (apply w299695.Le.v458496; decide)))))
omit hB₀ in
theorem w876484 (C k : ℕ) : ∃ c : ℕ, c = C + k ∧ ∀ N : ℕ, C * (N + 2) ^ k ≤ (N + 2) ^ c := ⟨C + k, rfl, fun N => by
  rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le⟩
end w056784.R
