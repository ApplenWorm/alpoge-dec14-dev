import P.M38138
import P.M35199
import P.M98778

namespace w439130.E
open v896959
def w933082 (m : ℕ) : ℕ := 2 ^ 2 ^ (100000 * m + 100000)
def w815907 (D P : ℕ → ℕ) (k : ℕ) : ℕ := P (2 * k * D (20 * k ^ 4))
def w305122 (F : ℕ → ℕ) (k : ℕ) : ℕ := (F (w949381.w468242 k) + 1) * w949381.w468242 k
def w295084 (F : ℕ → ℕ) (k : ℕ) : ℕ := (10 ^ 4 * k ^ 8 * (F (1000 * k ^ 8) + 1)) ^ 2
def w963279 (D P : ℕ → ℕ) : ℕ → ℕ := w295084 (w305122 (w815907 D P))
end w439130.E

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E
open w357961 w357961.w075803 MvPolynomial v896959
open w357961.w560388 (w689164 w816080)

structure w077423 (T : w673368) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, e v l * Real.log q ≤ (T.τ l - 1 / T.k) * J ∧ Q * (v023688 (y v l) - e v l * Real.log q) ≤ J
  small : ∀ v ∈ T.small, e v = 0
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  w031609 : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ ¬ (q : ℤ) ∣ y r.z f.ϖ ∧
          2 * v023688 (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def w093809 {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ) (e : α → ℕ) (y' : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * y' l ≡ y l [ZMOD m]

def w555833 (T : w673368) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → v023688 M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w077423 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      ∀ y', (∀ v, w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → T.w828347 p N y' fun v l => v023688 (y v l) / J
def w500318 (F : ℕ → ℕ) : Prop := ∀ T : w673368, T.v855993 → (∀ l, T.τ l ≤ 1) → w555833 T (F T.k) (F T.k)

def w344408 (F : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : w816080, s.A ≤ F k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (σ : ℝ)
      (E : G.w536022 dep → w080701.w131897 → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ),
      w560388.v307400 ζ (σ ^ 2) → w080701.w369767 (fun ω α => E α ω) → F k ≤ σ → σ ^ 3 ≤ p →
      1 ≤ F k * G.w845683 s ζ E σ ∧ ∀ x x' : w689164 (w667447 ι V), x.v783589 (w667447.v364617 k) → x'.v783589 (w667447.v364617 k) →
        w560388.w779380.w756867 x + w560388.w779380.w756867 x' ≤ k →
        |w919496.rel (G.w634623 s ζ E σ y x) (G.w634623 s ζ E σ y x') - G.w845683 s ζ E σ * w726233 p dep (s.N * σ) y x x'| ≤
          1 / k * G.w845683 s ζ E σ

def w608433 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ Monotone F ∧ w344408 F

def w017769 (T : w673368) (len : w689164 (w667447 T.ι T.V) → w689164 (w667447 T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e

def w203720 (T : w673368) (s : w816080) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → v023688 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w077423 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p) (ζ : w745122 W T.n) (σ : ℝ)
      (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ w560388.v307400 ζ (σ ^ 2) ∧
      w080701.w369767 (fun ω α => E α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        w017769 T (fun x x' => w919496.rel (G.w634623 s ζ E σ y' x) (G.w634623 s ζ E σ y' x')) (fun v l => v023688 (y v l) / J) (1 / m)
def w537860 (F : ℕ → ℕ) : Prop := ∀ (T : w673368) (s : w816080) (m : ℕ), T.v855993 →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → w203720 T s m (F m) J
def w248621 : Prop := ∀ D P : ℕ → ℕ, w344408 D → w537860 P → w500318 (w815907 D P)

def w157367 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pl : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ v023688 (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (v023688 (w j f) / J)) →
    M ≠ 0 → v023688 M ≤ k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (v023688 (y l) - e l * Real.log q) ≤ J) →
      (∀ i, v665907 k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pl j f) = w j f) →
      ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, w093809 q ((p : ℤ) ^ n) y e z → w949381.w071004 n s k p z ρ (fun j f => X (pl j f)) g τ γ
def w059615 (F : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → w157367 ι κ φ n s k (F k) (F k)
def w614795 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ w109773 F
def w301703 : Prop := ∀ F : ℕ → ℕ, w500318 F → w059615 (w305122 F)
def w735106 : Prop := ∀ F : ℕ → ℕ, w059615 F → w109773 (w295084 F)
def w590723 : Prop := ∀ n A : ℕ, w351061.w588642 1 (1 / (n + 1)) A → w351061.w481361 (1 / (n + 1)) (3 ^ A : ℕ)

theorem w266231 {D P : ℕ → ℕ} (hD : w344408 D) (hP : w537860 P) (h₁ : w248621) (h₂ : w301703) (h₃ : w735106) :
    w109773 (w963279 D P) := h₃ _ (h₂ _ (h₁ D P hD hP))

def w262611 : Prop := ∀ (w949398 : ℕ → ℕ) (cF : ℕ → ℕ → ℕ), Computable w949398 → Computable₂ cF → w872128 w949398 → w797187 cF →
  w292731 → w198344 → w975204 → w614795 → w351061.w593162
def w383895 : Prop := w351061.w593162 → w351061.w553820
def w310834 : Prop := Computable w933082 ∧ ∀ D P : ℕ → ℕ, Computable D → Computable P → Computable (w963279 D P)
theorem w155369 (h : w351061.w593162) : w351061.w635674 :=
  let ⟨A, hA, h⟩ := h
  ⟨_, fun d => A d 0, hA.comp Computable.id (Computable.const 0), fun d => h d 0⟩

end w439130.E
