import P.M81011
import P.M30371
import P.M98778
import P.M34407
import P.M82343
import P.M41329

noncomputable section

namespace w403962.w003258

open _root_.w351061 _root_.NumberField Height MvPolynomial Module

def w772351 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
    Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
      w439130.w763284 d ι κ n s k (G k) (G k)

def w069064 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    (𝓜 : w759676.w972680 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ w439130.V.w618655.v992012 g 𝓜.dl ∧
    w439130.V.w618655.w596923 g 𝓜.W ∧ (∀ f, w439130.V.w618655.w596923 g (𝓜.el f)) ∧
      ∀ β, w439130.V.w618655.v992012 g (𝓜.P β)

def _root_.w439130.V.w618655.w731413 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : w759676.w972680 γ s Φ B)
    (I : Ideal (MvPolynomial γ ℤ)) (g : ℕ) (δ C : ℝ), 0 < s → w472808 𝓜 I →
    w402444 𝓜 I → w069064 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w215010 I c → (∀ g, ht (c g) ≤ ρ * J) →
          ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) → w002467 c t 𝓜.dl ≠ 0 →
          w678977 c t ϑ 𝓜.W = 0 → (∀ f, w002467 c t 𝓜.dl * v f =
              w678977 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤
              w439130.V.w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            w403962.w764877 e (r * J) t

structure w879035 (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] w879035.fintype

def w879035.w016848 {σ : Type} (S : w879035 σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, w439130.V.w618655.v992012 g (S.H j)) ∧ ∀ i, w439130.V.w618655.v992012 g (S.R i)

def w879035.v145079 {σ F : Type} [Fintype σ] [Field F] (S : w879035 σ) (c : S.γ → F)
    (t : σ → F) : Prop :=
  w439130.V.w618655.w991101 S.U S.H c ∧
    w439130.V.w618655.w991101 S.T
      (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def w879035.w467620 {σ F : Type} (S : w879035 σ) (c : S.γ → F) (t : σ → F) :
    S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def w304951 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] (x : ι → F) (v : σ → ι → F) : Prop :=
  ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
    (∀ w, w439130.V.w618655.w015344 x v (a w) ≠ 0) ∧ (∀ w, w439130.V.w618655.w015344 x v (b w) ≠ 0) ∧
      (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        w439130.V.w449595 (w439130.V.w618655.w015344 x v) (fun I s => x (I s)) a b

def w389789 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : w879035 σ), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, w439130.V.w618655.v992012 g (ρ i)) → S.w016848 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' →
      1 ≤ g' * r → ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), w439130.V.w618655.v732650 ρ x v →
        S.v145079 c (x ∘ .inl) → w304951 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
        (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        w439130.V.w618655.w536890 (G g) (x ∘ .inl) ∨
          w439130.V.w618655.w536890 (G g) (S.w467620 c (x ∘ .inl)) ∨
          w403962.w764877 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def _root_.w439130.V.w618655.w634614 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : w879035 σ) (c : S.γ → F)
    (t : σ → F), Fintype.card σ ≤ g → S.w016848 g → S.v145079 c t →
    (w439130.V.w618655.w536890 g (S.w467620 c t) → ∃ (S' : w879035 σ) (c' : S'.γ → F),
      S'.w016848 (G g) ∧ S'.v145079 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
        (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
    ∀ r : ℝ, (w403962.w764877 g r fun i : S.T => t i) → ∃ (S' : w879035 σ) (c' : S'.γ → F),
      S'.w016848 (G g) ∧ S'.v145079 c' t ∧ (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧
        S'.T.card < S.T.card

def w545073 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, w439130.V.w618655.v992012 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
      w439130.V.w618655.v732650 ρ x v → w304951 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
      w439130.V.w618655.w536890 (G g) (x ∘ .inl)

def _root_.w439130.V.w618655.w332159 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
    w439130.V.w618655.w913216 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def w532258 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, w439130.V.w618655.v992012 g (ρ i)) → w439130.V.w618655.v732650 ρ x v →
    (∀ v', w439130.V.w618655.v732650 ρ x v' → v' = v) ∧ (∀ s l, w439130.V.w618655.w913216 (G g) x (v s l)) ∧
      ∀ I, w439130.V.w618655.w913216 (G g) x (w439130.V.w618655.w015344 x v I)

def _root_.w439130.V.w618655.w300917 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def _root_.w439130.V.w618655.w902747 (G : ℕ → ℕ) : Prop :=
  w655162 G (w439130.V.w618655.w300917 G) ∧ w313156.w299671 G (w439130.V.w618655.w300917 G) ∧
    w622031 G (w439130.V.w618655.w300917 G) ∧
    w375924 G G ∧ w014837 G (w439130.V.w618655.w300917 G) ∧
      w634124 G (w439130.V.w618655.w300917 G)

def w198935 (B w949398 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (w949398 j) + 1) * (w949398 j + 1)

def w332972 (B w949398 : ℕ → ℕ) : ℕ → ℕ := w439130.V.w618655.w126701^[7] (w198935 B w949398)

def w476942 : Prop :=
  ∀ B w949398 : ℕ → ℕ, w439130.w109773 B → w439130.w872128 w949398 →
    w439130.V.w618655.w767388 (w198935 B w949398) ∧ w772351 (w198935 B w949398)

def w805152 : Prop := ∀ G G', w439130.V.w618655.Lift G G' → w439130.V.w618655.w634614 G'

def w602302 : Prop := ∀ G G', w439130.V.w618655.v383889 3 G G' → w439130.V.w618655.v074912.v602443 G'

def w459480 : Prop := ∀ G G', w439130.V.w618655.v383889 3 G G' → w772351 G →
    w439130.V.w618655.w731413 G'

def w773643 : Prop :=
  ∀ G G', w439130.V.w618655.v383889 1 G G' → w439130.V.w618655.w855058 G w439130.V.w618655.v074912.v602443 →
    w439130.V.w618655.w855058 G w439130.V.w618655.w731413 → w389789 G'

def w535118 : Prop :=
  ∀ G G', w439130.V.w618655.v383889 2 G G' → w439130.V.w618655.w634614 G → w389789 G → w545073 G'

def w269073 : Prop :=
  ∀ G G', w439130.V.w618655.v383889 1 G G' → w439130.V.w618655.w855058 G w439130.V.w618655.v074912.v602443 →
    w439130.V.w618655.w855058 G w545073 → w439130.V.w618655.w902747 G'

def w029670 : Prop :=
  w439130.V.w618655.w011933 → ∀ B w949398 : ℕ → ℕ, Computable B → Computable w949398 →
    w439130.V.w618655.w902747 (w332972 B w949398) →
      Computable (w332972 B w949398) ∧ w313156.w547078

section w057328

variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem w949550.at {i : ℕ} (h : w439130.V.w618655.w855058 G^[99 ^ i] P) (hG : w439130.V.w618655.w767388 G) (j : ℕ)
    (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.w991492 hij)

theorem w949550.next {i : ℕ} (h : w439130.V.w618655.w855058 G^[99 ^ i] P) (hG : w439130.V.w618655.w767388 G)
    (hi : i ≤ 99 := by norm_num) : w439130.V.w618655.w855058 (w439130.V.w618655.w126701 G)^[99 ^ 0] P :=
  fun _ h' => h _ fun b => (hG.w111181 hi b).trans (h' b)

theorem w688615.w858901 (hG : w439130.V.w618655.w767388 G) (i : ℕ)
    (h : ∀ G', w439130.V.w618655.Lift G^[99 ^ i] G' → P G') : w439130.V.w618655.w855058 G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.w059522 i h')

theorem w688615.w049585 (hG : w439130.V.w618655.w767388 G)
    (h : ∀ G', w439130.V.w618655.v383889 1 G^[99 ^ 0] G' → P G') :
    w439130.V.w618655.w855058 (w439130.V.w618655.w126701 G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

end w057328

end w403962.w003258
