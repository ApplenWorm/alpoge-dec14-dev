import P.M72203
import P.M32997
import P.M38007
import P.M04187
import P.M51621

noncomputable section
namespace w439130.V.w121505
open MvPolynomial NumberField Module Matrix Height w439130.V.v817492 w439130.V.w618655
open w439130.w966260.w930355 (v721114)
open w351061 (w719260)
open Fintype (card)

def w289413 {F σ ι : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (x : ι → F) (V : σ → ι → F) (c : ℝ) :
    Prop := ∀ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι), (∀ w, w015344 x V (a w) ≠ 0) →
  (∀ w, w015344 x V (b w) ≠ 0) → w449595 (w015344 x V) (fun I s => x (I s)) a b ≤ Real.log |(discr F : ℝ)| + c

def w945854 (a β : ℕ) {F σ : Type} [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] {r : ℕ}
    (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) (V : σ → σ ⊕ Fin r → F) : Prop :=
  card σ + finrank ℚ F ≤ a ∧ r ≤ 2 ^ β ∧ (∀ l, v992012 (2 ^ β) (R l)) ∧ (∀ l, x l ≠ 0) ∧ v732650 (v211985 R) x V

def w754674 {F σ ν : Type} [Field F] [NumberField F] (x : σ ⊕ ν → F) (k : σ × Fin (finrank ℚ F)) : ℚ :=
  (minpoly ℚ (x (.inl k.1))).coeff k.2

def w252182 (a β : ℕ) : ℕ := 2 ^ ((a + 11) ^ 163 * (β + 1))

def w442725 (a β : ℕ) : ℕ := w314825 0 (w252182 a β) ^ 4

def depth (a β : ℕ) : ℕ := w353121 (w442725 a β) 9 * v490912 (a ^ 2 + 1) (w442725 a β)

def w384430 (a β : ℕ) : ℕ := depth a β ^ (2 * a ^ 2 + 2) * w442725 a β

def w731405 : Prop := ∀ (γ : Type) [Fintype γ] (g : ℕ) (P : MvPolynomial γ ℤ) (y : γ → ℚ), v992012 g P →
  logHeight₁ (aeval y P) ≤ g * (1 + ∑ k, logHeight₁ (y k))

def w643908 : Prop := ∀ (F : Type) [Field F] [CharZero F] (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.v938478 𝒢') (a X L k : ℕ),
  Function.Surjective ε.e → 𝒢.w131981 a X L k → 𝒢'.w131981 a X L k

def w130564 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β a' X L r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  w945854 a β R x V → w252182 a β ≤ a' → 𝒢.s ≤ a' → a' ≤ L → 2 ≤ X →
  (∀ k, 𝒢.w799124 X L (c k) ∧ 𝒢.z.val (c k) = w754674 x k) →
    ∃ (𝒢' : Germ F) (ε : 𝒢.v938478 𝒢') (ξ : σ ⊕ Fin r → 𝒢'.K), Function.Surjective ε.e ∧
      𝒢'.v502187 (w252182 a β) X (L + w353121 a' 1) ξ ∧ 𝒢'.z.val ∘ ξ = x ∧ (∀ l, aeval ξ (v211985 R l) = 0) ∧
        w779523 (w252182 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ

def w394013 : Prop := ∀ (F : Type) [Field F] [NumberField F] (𝒢 : Germ F) (ι μ β : Type) [Fintype μ] [Fintype β]
  (n M s : ℕ) (Λ : ℝ) (ξ : ι → 𝒢.K) (f : μ → 𝒢.K) (u : β → Derivation ℚ 𝒢.K 𝒢.K) (y : μ → ℚ) (U : Matrix β μ ℚ)
  (C : Matrix (Fin s) β ℚ), 2 ≤ M → 𝒢.v113175 n M ξ f (Fin.elim0 : Fin 0 → _) u → (∀ l, y l ≠ 0 ∧ 𝒢.z.val (f l) = y l) →
  𝒢.w581994 u f = U.map Rat.cast → (∀ w i, w403795 w (Real.exp Λ) y ((C * U) i)) →
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ 4 * n ^ 2 * (finrank ℚ F + 2) * Real.log M ∧
      w176860 N (Λ + Real.log M + 1) (𝒢.z.val ∘ ξ) (C.map Rat.cast * 𝒢.w581994 u ξ)

def w187802 : Prop := ∀ (F σ ν : Type) [Field F] [CharZero F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (𝒢 : Germ F) (a X L : ℕ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (ξ : σ ⊕ ν → 𝒢.K) (V : Matrix σ (σ ⊕ ν) F), 𝒢.w131981 a X L 3 →
  card σ ≤ a → (∀ l, 𝒢.w799124 X L (ξ l)) → (∀ i, aeval ξ (ρ i) = 0) → v732650 ρ (𝒢.z.val ∘ ξ) V →
    ∃ (s : ℕ) (e : Fin s ↪ σ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (A : Matrix (Fin s) (σ ⊕ ν) F)
      (N : Matrix (Fin 𝒢.s) (Fin s) F), AlgebraicIndependent ℚ (ξ ∘ .inl ∘ e) ∧ 𝒢.w581994 𝒢.D ξ = N * A ∧ N.rank = s ∧
      A = A.submatrix id .inl * V ∧ A.submatrix id (.inl ∘ e) = 1 ∧ ∀ i ∉ Set.range e,
        let c : Option (Fin s) → σ ⊕ ν := fun o => .inl (o.elim i e)
        let x := 𝒢.z.val ∘ ξ
        v721114 X (size (L + w353121 a 2)) (P i) ∧ aeval (x ∘ c) (P i) = 0 ∧ aeval (x ∘ c) (pderiv none (P i)) ≠ 0 ∧
          ∀ k, ∑ o, aeval (x ∘ c) (pderiv o (P i)) * A k (c o) = 0

def w287646 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] (a β X L r : ℕ) (J : ℝ)
  (𝒢 : Germ ℚ) (𝒢' : Germ F) (ε : 𝒢.v938478 𝒢') (c : σ × Fin (finrank ℚ F) → 𝒢.K) (ξ : σ ⊕ Fin r → 𝒢'.K),
  card σ + finrank ℚ F ≤ a → 𝒢.w262278 (w442725 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.w799124 X L (c k) ∧ logHeight₁ (𝒢.z.val (c k)) ≤ 2 * J) → Function.Surjective ε.e →
  𝒢'.v502187 (w252182 a β) X (L + w353121 (w442725 a β) 1) ξ →
  w779523 (w252182 a β) (ε.j ∘ c) (Fin.elim0 : Fin 0 → 𝒢'.K) ξ →
    ∃ e : Matrix (Fin 𝒢'.s) (Fin 𝒢'.s) F, e.det ≠ 0 ∧ ∀ (s : ℕ) (I : Fin s → Fin 𝒢'.s), ∃ N : ℕ,
      0 < N ∧ Real.log N ≤ J / (2 ^ (β + 3) * a ^ 2) ∧
        w176860 N (J / (2 ^ (β + 1) * a ^ 2)) (𝒢'.z.val ∘ ξ) (e.submatrix I id * 𝒢'.w581994 𝒢'.D ξ)

def w723274 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β X L r : ℕ) (J : ℝ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V (𝒢 : Germ ℚ) (c : σ × Fin (finrank ℚ F) → 𝒢.K),
  w945854 a β R x V → 𝒢.w262278 (w442725 a β) X L (depth a β * L) J → (∀ k, 𝒢.T k ∈ Set.range c) →
  (∀ k, 𝒢.w799124 X L (c k) ∧ 𝒢.z.val (c k) = w754674 x k ∧ logHeight₁ (w754674 x k) ≤ 2 * J) →
    w536890 (2 ^ size (depth a β * L)) (x ∘ .inl) ∨ w289413 x V (J / 2 ^ β)

def w032690 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, w945854 a β R x V →
  (2 ^ size (w384430 a β) : ℕ) ≤ ∑ i, logHeight₁ (x (.inl i)) →
    w536890 (2 ^ size (w384430 a β)) (x ∘ .inl) ∨ w289413 x V ((∑ i, logHeight₁ (x (.inl i))) / 2 ^ β)

def w859610 : Prop := ∀ (F σ : Type) [Field F] [NumberField F] [Fintype σ] [DecidableEq σ] (a β r : ℕ)
  (R : Fin r → MvPolynomial (Option σ) ℤ) (x : σ ⊕ Fin r → F) V, w945854 a β R x V →
    w289413 x V (w252182 a β * (1 + ∑ i, logHeight₁ (x (.inl i))))

def w958737 : Prop := ∀ a β, w252182 a β * (1 + 2 ^ size (w384430 a β)) ≤ w160121 a β

def w145589 : Prop := w575420 → w450958 → (∀ a, w737740 a (w522146 a)^[81]) → w716025 → w768274 →
  w130564
def w169027 : Prop := w564828.v879065.w735649 → One.w635145 → w638648 → w394013
def w746684 : Prop := w311652 → w573378 → v834387 → w187802
def w072897 : Prop := w311652 → w716025 → w967228 → w731405 → w643908 → w882967 → w237312 →
  w394013 → w287646
def w391450 : Prop := w450958 → w311652 → w967228 → w643908 → w130564 → w287646 → w187802 → v794786 →
  w474340 → w723274
def w109960 : Prop := w214750.v879065.w082413 → w311652 → w716025 → w967228 → v258121 → w723274 →
  w032690
def w615395 : Prop := w575420 → w450958 → v665907.w472291 → w426908 w332159 → w426908 w747220 →
  w426908 w805659.w210951 → w859610
def w862641 : Prop := w967228 → w958737
def w978856 : Prop := w032690 → w859610 → w958737 → w168986

end w439130.V.w121505
