import P.M11504
import P.M25581
import P.M59837
import P.M50171
import P.M64302
import P.M90324
import P.M01416
import P.M50577
import P.M95535
import P.M88380

section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w181769
open w357961 w357961.w080701 w357961.w560388 w903466

section w057328
variable [K : v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

theorem v327209 {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in v620471,
    (w439130.w181769.w485201 s) a ≤ (w439130.w181769.w485201 s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [w705811, w580555] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩

theorem w647204.mono {j a a' c c' : ℕ} (h : w647204 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') :
    w647204 d n C₀ j a' c' := by
  filter_upwards [h, v327209 ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩

theorem w018435.mono {C₁ : ℝ} {j a c c' : ℕ} (h : w018435 d n C₀ C₁ j a c) (hc : c ≤ c') :
    w018435 d n C₀ C₁ j a c' := by
  filter_upwards [h, v327209 (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩

variable [w488775 (n : ℝ)] [w488775 (C₀ : ℝ)] [w488775 C]

end w057328

open Classical in
def w370106 {A : v746865} (d : v622112 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), w090445 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J t : ℝ) : Prop :=
    ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → v579514 (t⁻¹ ^ 2) l ≤ lo (t⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        w090445 (p := p) (A.res p) n (t⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').w576916 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * t ≤ z → z ≤ C₁ * J → v322820 J z L →
        ∃ (y : A.M.F) (w757149 : Finset ℕ), A.w152852 y ∧ y.v463997 = 0 ∧
          y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √t) * (j + 1) * lo (t⁻¹ ^ 2) l * v489123 (t⁻¹ ^ 2) * z +
            t ^ C ∧
          (w757149.card : ℝ) ≤ t⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603),
              w369767 E →
            v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I →
            w631387 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
                (l, j) then 1 else 0) ≤
              2 * t⁻¹ ^ 5

end w439130.w181769
