module
public import P.M82343
public import P.M34407
public import P.M67441
public import P.M98778

@[expose] public section

noncomputable section
namespace w439130.V.w618655
open w351061 NumberField Height MvPolynomial Module
open w439130.w966260.Core (v827334)

def w333841 (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → w763284 d ι κ n s k (G k) (G k)

def w674945 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : v827334 γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ v992012 g 𝓜.dl ∧ w596923 g 𝓜.W ∧
    (∀ f, w596923 g (𝓜.el f)) ∧ ∀ β, v992012 g (𝓜.P β)

def w731413 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : v827334 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ w449595 (fun β => (v (𝓜.w353116 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            w739731 e (r * J) t

structure v750023 (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

attribute [instance] v750023.fintype

def v750023.v074912 {σ : Type} (S : v750023 σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, v992012 g (S.H j)) ∧ ∀ i, v992012 g (S.R i)

def v750023.w588642 {σ F : Type} [Fintype σ] [Field F] (S : v750023 σ) (c : S.γ → F) (t : σ → F) : Prop :=
  w991101 S.U S.H c ∧ w991101 S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def v750023.v456095 {σ F : Type} (S : v750023 σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def w899219 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, w015344 x v (a w) ≠ 0) ∧ (∀ w, w015344 x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < w449595 (w015344 x v) (fun I s => x (I s)) a b

def w349687 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : v750023 σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → S.v074912 g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), v732650 ρ x v → S.w588642 c (x ∘ .inl) → w899219 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        w536890 (G g) (x ∘ .inl) ∨ w536890 (G g) (S.v456095 c (x ∘ .inl)) ∨
          w739731 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def w634614 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : v750023 σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.v074912 g → S.w588642 c t →
  (w536890 g (S.v456095 c t) → ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (w739731 g r fun i : S.T => t i) → ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G g) ∧ S'.w588642 c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def w050735 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), v732650 ρ x v → w899219 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → w536890 (G g) (x ∘ .inl)

def w332159 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  w913216 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def w747220 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, v992012 g (ρ i)) → v732650 ρ x v → (∀ v', v732650 ρ x v' → v' = v) ∧ (∀ s l, w913216 (G g) x (v s l)) ∧
      ∀ I, w913216 (G g) x (w015344 x v I)

def w300917 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def w902747 (G : ℕ → ℕ) : Prop := w811703 G (w300917 G) ∧ w313156.w299671 G (w300917 G) ∧ w302033 G (w300917 G) ∧
  w015560 G G ∧ w134627 G (w300917 G) ∧ w368785 G (w300917 G)

def w347205 (B w949398 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (w949398 j) + 1) * (w949398 j + 1)

def w235124 (B w949398 : ℕ → ℕ) : ℕ → ℕ := w126701^[7] (w347205 B w949398)

def w563477 : Prop := ∀ B w949398 : ℕ → ℕ, w109773 B → w872128 w949398 →
  w767388 (w347205 B w949398) ∧ w333841 (w347205 B w949398)
def w003633 : Prop := ∀ G G', Lift G G' → w332159 G'
def w448835 : Prop := ∀ G G', Lift G G' → w747220 G'
def w789465 : Prop := ∀ G G', Lift G G' → w634614 G'
def w588281 : Prop := ∀ G G', v383889 3 G G' → v074912.v602443 G'
def w015205 : Prop := ∀ G G', v383889 3 G G' → w333841 G → w731413 G'
def w971860 : Prop := ∀ G G', v383889 1 G G' → w855058 G v074912.v602443 → w855058 G w731413 → w349687 G'
def w863452 : Prop := ∀ G G', v383889 2 G G' → w634614 G → w349687 G → w050735 G'
def w329741 : Prop := ∀ G G', v383889 1 G G' → w855058 G v074912.v602443 → w855058 G w050735 → w902747 G'

theorem w317659 (w727006 : w648276) (base : w563477) (next : w789465) (size : w588281) (gate : w015205)
    (step : w971860) (w691511 : w863452) (w067306 : w329741) {B w949398 : ℕ → ℕ}
    (w166170 : w109773 B) (pass : w872128 w949398) : w902747 (w235124 B w949398) := by
  obtain ⟨h₀, hc⟩ := base B w949398 w166170 pass
  unfold w235124
  generalize w347205 B w949398 = G at h₀ hc
  have up : ∀ i j, v383889 i G (w126701^[i + j] G) := (w727006 _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, w767388 (w126701^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (w727006 _ ih).2.2.1
  have mid : ∀ i j, v383889 j (w126701^[i] G) (w126701^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : w349687 (w126701^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : w634614 (w126701^[4] G) := next _ _ ((w727006 _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact w067306 _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => w691511 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def w881497 : Prop := w011933 → ∀ B w949398 : ℕ → ℕ, Computable B → Computable w949398 →
  w902747 (w235124 B w949398) → Computable (w235124 B w949398) ∧ w313156.w547078

def w826507 : Prop := ∀ e C, w368785 e C → w620450
def w921648 : Prop := ∀ e K, w015560 e K → w586998

end w439130.V.w618655
