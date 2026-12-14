import P.M74154
import P.M54950

noncomputable section
namespace w439130.w906888
open scoped NNReal BigOperators
open w357961 w357961.w075803 NumberField w439130.E w439130.E.w541061
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

def w829849 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → w080701.v579514 η l ≤ w080701.lo η l') → 7 ≤ p →
    ∃ 𝒥 : w080701.w090445 W n η Λ, (𝒥.w576916 ∧ w588280 𝒥) ∧ ∀ l : Λ, ∃ S : w080701.w379801 W n l η,
      E.w999802.w875686 S ∧ ∀ (j : Fin n) E, w369767 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.v133105 (S.T.G (j + 1) E)

def w124767 : Prop :=
  ∀ {A : v746865} (d : v622112 A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.w969710.v533259 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : w143928 d n, v037641 S (E.w969710.v533259 n) J t ∧ w524132 n (E.w969710.v533259 n) (E.w969710.v533259 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, w672285 (p := P) (A.res P) n, ∀ P ∈ S.W, w565755 (S.ζ' P) (ξ P) S.κ' S.lam

def w561306 : Prop := w829849 → w124767

end w439130.w906888
