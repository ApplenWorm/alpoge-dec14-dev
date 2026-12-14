module
public import P.M38007

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open Matrix Height w439130.V.w618655 w439130.V.w564828
open Fintype (card)

structure w935068 {K κ : Type} [Field K] [CharZero K] [Fintype κ] {r c : ℕ} (f g : κ → K)
    (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ K K) : Prop where
  rank : r < card κ ∧ c + 2 ≤ 2 * card κ
  w867388 : v116952 (Submodule.span K (Set.range b))
  w377306 : v116952 (Submodule.span K (Set.range fun a => b (.inl (.inl a))))
  kernel : ∀ x, w563317 f g (b (.inl x)) = 0
  ne_zero : w563317 f g (b (.inr ())) ≠ 0
  radical : ∀ a x, w563317 f g ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0
  w783438 : (Matrix.of fun a a' => w563317 f g ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def w700153 (R : ℕ) {K ι κ : Type} [Field K] [Fintype κ] (f : ι → K) (γ : κ → K) : Prop :=
  ∀ (l : κ) (e : κ → ℤ), (∀ i, |e i| ≤ R) → ∑ i, e i * (γ i / γ l) = 0 ∨ ∑ i, e i * (γ i / γ l) ∈ Set.range f

def w097669 : Prop := ∀ (𝒢 𝒢' : Germ ℚ) (ε : 𝒢.v938478 𝒢') (X L : ℕ) (κ β : Type) [Fintype κ] [Fintype β]
  (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K), 2 ≤ X → 𝒢.v185676 X L v u →
    ∃ (n : ℕ) (v' : κ ⊕ Fin n → Derivation ℚ 𝒢'.K 𝒢'.K) (u' : β → Derivation ℚ 𝒢'.K 𝒢'.K), 𝒢'.v185676 X L v' u' ∧
      (∀ x, (∀ i, v' (.inl i) (ε.j x) = ε.j (v i x)) ∧ (∀ i, v' (.inr i) (ε.j x) = 0) ∧ ∀ i, u' i (ε.j x) = ε.j (u i x)) ∧
      (v116952 (Submodule.span 𝒢.K (Set.range v)) → v116952 (Submodule.span 𝒢'.K (Set.range v')))

def w656612 : Prop := ∀ (𝒢 : Germ ℚ) (a X L : ℕ) (κ μ : Type) [Fintype κ] [Fintype μ] (f g : κ → 𝒢.K)
  (v : μ → Derivation ℚ 𝒢.K 𝒢.K), let W := Submodule.span 𝒢.K (Set.range v)
  𝒢.w131981 a X L 4 → 𝒢.v502187 a X L f → (∀ i, 𝒢.w799124 X L (g i)) → 𝒢.v810589 X L v → v116952 W → (∃ i, g i = 1) →
  (∀ y : κ → 𝒢.K, ∃ d ∈ W, ∀ i, d (f i) / f i = y i) → (∀ d ∈ W, (∀ i, d (f i) / f i = 0 ∧ d (g i) = 0) → d = 0) →
    ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K), 𝒢.v810589 X (L + w353121 a 4) b ∧
      Submodule.span 𝒢.K (Set.range b) = W ∧ w935068 f g b

def w051067 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (w : Option Nat.Primes) (R : ℕ) (x u u' : ι → ℚ)
  (I : κ → ι) (g y y' : κ → ℚ), 0 < R → (∀ l, x l ≠ 0) → w403795 w 1 x u → w403795 w 1 x u' → (∀ i, w440787 w (g i) ≤ 1) →
  ∑ i, g i * (u (I i) / x (I i)) = 0 → ∑ i, g i * (u' (I i) / x (I i)) = 0 →
  (∀ e : κ → ℤ, (∀ i, |e i| ≤ R) → (∑ i, e i * y i = 0 ∧ ∑ i, e i * y' i = 0) ∨
    ∃ l, x l = ∑ i, e i * g i ∧ u l = ∑ i, e i * y i ∧ u' l = ∑ i, e i * y' i) →
    w440787 w (∑ i, (y' i * (u (I i) / x (I i)) - y i * (u' (I i) / x (I i)))) ≤
      w.elim (2 * card κ : ℝ) fun q => if ∀ i, |padicValRat q (x (I i))| ≤ R then 1 else ((q : ℕ) : ℝ)

def w936845 : Prop := ∀ (𝒢 : Germ ℚ) (a X L R r c : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : ι → 𝒢.K)
  (f₀ g₀ : κ → 𝒢.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K) (ϑ : ℚ) (Λ : ℝ) (S : Finset Nat.Primes),
  𝒢.w131981 a X L 4 → 𝒢.v502187 a X L f → 𝒢.v502187 a X L f₀ → (∀ i, 𝒢.w799124 X L (g₀ i)) → 𝒢.v810589 X L b →
  LinearIndependent ℚ (𝒢.w581994 b f).row → w935068 f₀ g₀ b → ϑ ≠ 0 → 0 < R →
  w943029 (𝒢.z.val ∘ f) (𝒢.w581994 b f) (Real.exp (-Λ)) (fun x => ϑ * 𝒢.z.val (w563317 f₀ g₀ (b x))) →
  (∀ w, ∃ (I : κ → ι) (γ : κ → 𝒢.K), (∀ x, w563317 (f ∘ I) γ (b x) = w563317 f₀ g₀ (b x)) ∧ w700153 R f γ ∧
    ∀ i, 𝒢.w799124 X L (γ i) ∧ (w440787 w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R) →
    w950587 (𝒢.z.val ∘ f) (𝒢.w581994 (b ∘ .inl ∘ .inl) f) (𝒢.w581994 (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f)
      ((c / 2 + 1) * Λ - c / 2 * ∑ q ∈ S, Real.log (q : ℕ) - 9 * (a + 1) ^ 2)

def w124698 : Prop := ∀ (𝒢 : Germ ℚ) (a X L R : ℕ) (h : ℝ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ]
  (f : ι → 𝒢.K) (v : κ → Derivation ℚ 𝒢.K 𝒢.K) (g : κ → 𝒢.K), let x := 𝒢.z.val ∘ f; let V := 𝒢.w581994 v f
  𝒢.w131981 a X L 4 → R ≤ a → 𝒢.v502187 a X L f → 𝒢.v810589 X L v → (∀ i, 𝒢.w799124 X L (g i)) →
  (∀ I, (w544777 x V I).det ≠ 0 → logHeight ((w544777 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g)) ≤ h) →
    ∃ (n : ℕ) (f' : Fin n → 𝒢.K), 𝒢.v502187 (card κ * (card ι * (2 * R + 1)) ^ card κ) X (L + w353121 a 4) f' ∧
      (∀ k, logHeight₁ (𝒢.z.val (f' k)) ≤ h + card κ * R) ∧ ∀ I, (w544777 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
        (∀ i, 𝒢.w799124 X (L + w353121 a 4) (γ i)) ∧ 𝒢.z.val ∘ γ = (w544777 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
          (∀ i, w563317 (f ∘ I) γ (v i) = g i) ∧ w700153 R f' γ

def w147977 : Prop := w311652 → w716025 → w097669
def w272880 : Prop := w476389 → w312441 → w311652 → w573378 → w656612
def w339528 : Prop := v131027.w110534 → w638648 → w051067
def w864908 : Prop := w476389 → v131027.w110534 → w232116 → w347470 → w311652 → w573378 →
  w051067 → w936845
def w049129 : Prop := w311652 → w017817 → w124698
def w232270 : Prop := v131027.w110534 → w638648 → w357287 → w702182 → w232116 → w919668 → w586832 →
  w311652 → w573378 → w716025 → v258121 → v477383 → w017817 → w097669 → w656612 →
  w936845 → w124698 → w472075

end w439130.V.w121505
