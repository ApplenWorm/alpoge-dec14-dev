module
public import P.M82343
public import P.M54094

@[expose] public section

noncomputable section
namespace w387988.w233111
open NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750

section Defs
variable {Z σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]

def w768047 (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval (Sum.elim z x) (ρ i) = 0) ∧
    (Matrix.of fun i j => aeval (Sum.elim z x) (pderiv (.inr (.inr j)) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧
    ∀ s i, ∑ l, v s l * aeval (Sum.elim z x) (pderiv (.inr l) (ρ i)) = 0

def v527894 (N : ℕ) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) : Prop :=
  ∀ H : MvPolynomial σ F, H ≠ 0 → H.totalDegree ≤ N → ∃ p ∈ T, eval (p.1 ∘ .inl) H ≠ 0

open Classical in
def w092658 [NumberField F] (z : Z → F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (E : ℝ) : Prop :=
  ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
    (∀ w, w015344 x v (a w) ≠ 0) → (∀ w, w015344 x v (b w) ≠ 0) →
      ∑ w : InfinitePlace F, w.mult * Real.log (w (w015344 x v (a w))) +
        ∑ᶠ w : FinitePlace F, (Real.log (w (w015344 x v (b w))) -
          if (∀ j, z j ≠ 0 → w (z j) = 1) ∧ ∃ s, w (x (b w s)) ≠ 1 then w874488.w370835 w else 0) ≤ E
end Defs

def w302460 (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (Z σ ν : Type) [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ), Fintype.card (Z ⊕ σ ⊕ ν) ≤ g → (∀ i, v992012 g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F], Q g (finrank ℚ F) →
      ∀ (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), (∀ p ∈ T, w768047 ρ z p.1 p.2) → v527894 (N g) T →
        ∃ p ∈ T, w092658 z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|))

def w054166 (G : ℕ → ℕ) : Prop := w302460 G (fun _ _ => True) fun g d L => G (g + d) * (1 + L)

def w607234 (G : ℕ → ℕ) : Prop := w302460 G (fun g d => d ≤ g) fun g _ L => L / (g + 1) + G g

def w890905 : Prop := ∀ (g : ℕ) (Z F : Type) [Fintype Z] [DecidableEq Z] [Field F] [CharZero F] (U : Finset Z)
  (H : Z → MvPolynomial Z ℤ) (z : Z → F), (∀ j, v992012 g (H j)) → w991101 U H z → w536890 g (fun j : U => z j) →
    ∃ j ∈ U, ∃ H' : Z → MvPolynomial Z ℤ, (∀ i, v992012 (2 ^ g * g) (H' i)) ∧ w991101 (U.erase j) H' z

def w009798 : Prop := ∀ (e r : ℕ) (U σ ν F : Type) [Fintype U] [Fintype σ] [Field F] (z : U → F)
  (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))), ¬ w536890 e z →
    v527894 (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ)) T →
      ∃ p : Fin r → (σ ⊕ ν → F) × (σ → σ ⊕ ν → F), (∀ i, p i ∈ T) ∧
        ¬ w536890 e (Sum.elim z fun q : Fin r × σ => (p q.1).1 (.inl q.2))

def w343511 : Prop := ∀ (g r : ℕ) (Z σ ν F : Type) [Fintype Z] [DecidableEq Z] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] [Field F] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (U : Finset Z) (H : Z → MvPolynomial Z ℤ)
  (z : Z → F) (x : Fin r → σ ⊕ ν → F) (v : Fin r → σ → σ ⊕ ν → F), (∀ i, v992012 g (ρ i)) → (∀ j, v992012 g (H j)) →
    w991101 U H z → (∀ i, w768047 ρ z (x i) (v i)) →
      ∃ (R : {j // j ∉ U} ⊕ Fin r × ν → MvPolynomial ((U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν) ℤ)
        (V : U ⊕ Fin r × σ → (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F), (∀ i, v992012 g (R i)) ∧
        let X : (U ⊕ Fin r × σ) ⊕ {j // j ∉ U} ⊕ Fin r × ν → F :=
          Sum.elim (Sum.elim (fun j => z j) fun q => x q.1 (.inl q.2)) (Sum.elim (fun j => z j) fun q => x q.1 (.inr q.2))
        v732650 R X V ∧ ∀ I : Fin r → σ → σ ⊕ ν, w015344 X V (Sum.elim (fun j => .inl (.inl j)) fun q =>
          (I q.1 q.2).elim (fun s => .inl (.inr (q.1, s))) fun n => .inr (.inr (q.1, n))) =
            (∏ j : U, (z j)⁻¹) * ∏ i, w015344 (x i) (v i) (I i)

def w648032 : Prop := w648276 → w890905 → w009798 → w343511 → ∀ G G' : ℕ → ℕ, v383889 1 G G' →
  ((w811703 G fun g d => G (g + d)) → w054166 G') ∧ (w291154 G G → w607234 G')

end w387988.w233111
