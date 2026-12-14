import P.M46917
import P.M53059
import P.M36376
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w456828.B
open MvPolynomial IntermediateField Module w955610 E291425 w901613 w985791.w524132 w439130.V.w618655 w439130.v734797 Height
open w439130.V (v294081)
open Fintype (card)
noncomputable section

def w243048 : Prop := ∀ (γ ι κ : Type) [Fintype ι] [Fintype κ] (M g : ℕ) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ), card ι ≤ M →
  (∀ i, v992012 g (Y i)) → (∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), w721449 Y c → ¬ AlgebraicIndependent ℚ c) →
  ∃ μ : MvPolynomial γ ℤ, μ ≠ 0 ∧ v992012 (w429958 M g) μ ∧
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] (c : γ → Ω), w721449 Y c → aeval c μ = 0
def w250134 : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ (F ι : Type) [Field F] [CharZero F] [Fintype ι] (c : ι → F)
  (k₀ : ℕ), 1 ≤ k₀ → ∃ (k : ℕ) (S : Finset ι), k₀ ≤ k ∧ k ≤ G^[card ι] k₀ ∧ ¬ w536890 (G k) (fun t : S => c t) ∧
    ∀ i, w854558 k (fun t : S => c t) (c i)
def w587167 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] (t : τ → F) (a : F) (k : ℕ), ¬ w536890 k t → w854558 k t a →
  ∃ ρ : MvPolynomial (Option τ) ℤ, v992012 (2 ^ k * k) ρ ∧ aeval (fun o => o.elim a t) ρ = 0 ∧
    aeval (fun o : Option τ => o.elim a t) (pderiv none ρ) ≠ 0
def w660822 : Prop := ∀ (σ : Type) [Fintype σ] (e : ℕ), {H : MvPolynomial σ ℤ | v992012 e H}.encard ≤ (T 8 (e + card σ) : ℕ)
def w526387 : Prop := ∀ (K τ : Type) [Field K] [Fintype τ] (ν n e : ℕ) (t : τ → K) (X : Set (v954643 K ν)), ¬ w536890 e t →
  v893965 (T 12 (e + card τ + n * ν)) X → ∃ y : Fin n → v954643 K ν, (∀ i, y i ∈ X ∧ y i 0 ≠ 0) ∧
    ¬ w536890 e (Sum.elim t fun p : Fin n × Fin ν => y p.1 p.2.succ / y p.1 0)

def w889322 {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) : Prop :=
  AlgebraicIndependent ℚ y ∧ card τ + card κ ≤ g ∧ ∀ l, w854558 g y (w l)
def w655437 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L) (a : L),
  w889322 g y w → w913216 g w a → w854558 (T 8 g) y a
def w288750 : Prop := ∀ (L τ κ : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] (g : ℕ) (y : τ → L) (w : κ → L), w889322 g y w →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ l, 1 ≤ O.valuation (w l)) →
    ∃ R : MvPolynomial κ ℤ, v992012 (T 20 g) R ∧ aeval w R = 0 ∧ R.coeff 0 ≠ 0

structure w558391 {F ι π : Type} [Field F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F) (k G : ℕ) : Type 1 where
  L : Type
  [w397363 : Field L]
  [w532367 : CharZero L]
  [w884758 : IsAlgClosed L]
  ξ : ι → L
  η : π → L
  z : v294081 L F
  w002935 : w889322 k (Sum.elim (fun t : S => ξ t) η) (Sum.elim ξ η)
  alg : ∀ i, w854558 k (fun t : S => ξ t) (ξ i)
  val : (∀ i, z.val (ξ i) = c i) ∧ ∀ p, z.val (η p) = y p
  w946645 : ∀ a, w913216 G (Sum.elim ξ η) a → a ∈ z.A
attribute [instance] w558391.w397363 w558391.w532367 w558391.w884758
def v824674 : Prop := ∀ (F ι π : Type) [Field F] [CharZero F] [Fintype ι] [Fintype π] (c : ι → F) (S : Finset ι) (y : π → F)
  (k G : ℕ), 2 * (card ι + card π) ≤ k → T 2 k ≤ G → (∀ i, w854558 k (fun t : S => c t) (c i)) →
  ¬ w536890 (T 10 G) (Sum.elim (fun t : S => c t) y) → Nonempty (w558391 c S y (T 2 k) G)
def w620646 : Prop := ∀ (L F τ κ ι ι' B κ' : Type) [Field L] [CharZero L] [Field F] [NumberField F] [Fintype τ] [Fintype κ]
  [Fintype ι] [Fintype ι'] [Fintype B] [Fintype κ'] (g r : ℕ) (y : τ → L) (w : κ → L) (z : v294081 L F) (a : ι → L) (b : ι' → L)
  (g₀ : L) (j : B → L) (u : B → κ' → L) (C : ℝ), w889322 g y w → r ≤ g → (∀ x, w913216 (T 2 g) w x → x ∈ z.A) → a ≠ 0 → g₀ ≠ 0 →
  (∀ x ∈ insert g₀ (Set.range a ∪ Set.range b), w913216 g w x) →
  (∀ β, j β ≠ 0 ∧ w913216 g w (j β) ∧ ∀ i, u β i ≠ 0 ∧ w913216 g w (u β i)) →
  (∀ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) → ∃ β, (∀ i, O.valuation (u β i) = 1) ∧
    O.valuation g₀ * w874281 O a ≤ O.valuation (j β) ^ r * w874281 O b) →
  (∀ α β, w473002 (fun v => Real.log (w225675 v)) (fun β => z.val (j β)) (fun β i => z.val (u β i)) α β ≤ C) →
  logHeight (fun i => z.val (a i)) ≤ logHeight (fun i => z.val (b i)) + r * C + finrank ℚ F * (T 50 g : ℕ)
def w554994 : Prop := ∀ (L ι : Type) [Field L] [IsAlgClosed L] [CharZero L] (ξ : ι → L) (κ : Subfield L) (ν s b₀ : ℕ)
  (Φ : Fin (ν + 1) → v514832 L ν) (A : Fin (ν + 1) → Fin (ν + 1) → v514832 L ν) (x : v954643 L ν) (K j : ℕ), (∀ i, ξ i ∈ κ) →
  (∀ a, (Φ a).IsHomogeneous s) → (∀ a α, (Φ a).coeff α ∈ insert 0 (Set.range ξ)) → (∀ c, X c ^ b₀ = ∑ i, A c i * Φ i) → x 0 = 1 →
  (AlgebraicIndependent κ fun a : Fin ν => x a.succ) → 0 < j → 2 * (j + ν) ≤ K →
  ∃ (D : Fin ν → Derivation κ (adjoin κ (Set.range fun a : Fin ν => x a.succ)) (adjoin κ (Set.range fun a : Fin ν => x a.succ)))
    (U : Finset (Fin ν → adjoin κ (Set.range fun a : Fin ν => x a.succ))),
    (∀ a b, D a ⟨x b.succ, subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) ∧
    (∀ u ∈ U, w527511 D u ≠ 0 ∧ ∀ b, w913216 (T 12 (s + K)) (Sum.elim ξ fun a : Fin ν => x a.succ) (u b : L)) ∧
    ∀ (O : ValuationSubring L) (e : O.ValueGroup), (∀ q : ℚ, (q : L) ∈ O) → 1 ≤ e → (∀ a, w413139 O (Φ a) e) →
      (∀ a b, w413139 O (A a b) e) → ∃ u ∈ U, (∀ b, O.valuation (u b : L) = 1) ∧ ∃ ζ β, v930162 O Φ K (j + ν) (e ^ 2) ζ β ∧
        O.valuation β * w874281 O x ^ s = w874281 O (fun a => eval x (Φ a)) ∧ 1 ≤ O.valuation (w561243 ζ).det ^ (j * j) * e ^ (2 * ν * j) *
          (O.valuation (w527511 D u).1 * w874281 O x ^ (ν + 1)) ^ ((j + 2 * ν) * (j + ν))
def w418446 {L F κ : Type} [Field L] [Field F] [NumberField F] (w : κ → L) (z : v294081 L F) (g : ℕ)
    (f : ∀ O : ValuationSubring L, O.ValueGroup) (h : ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (b : ι → L),
  (∀ i, w913216 g w (b i) ∧ b i ∈ z.A) ∧ (fun i => z.val (b i)) ≠ 0 ∧ (∀ O, w874281 O b = f O) ∧ w168457 (fun i => z.val (b i)) = h
def w191830 : Prop := ∀ (L F κ : Type) [Field L] [Field F] [NumberField F] (w : κ → L) (z : v294081 L F),
  (∀ g g' f h, g ≤ g' → w418446 w z g f h → w418446 w z g' f h) ∧
  (∀ g g' f f' h h', w418446 w z g f h → w418446 w z g' f' h' → w418446 w z (g + g') (fun O => f O * f' O) (h + h')) ∧
  (∀ g f h (n : ℕ), w418446 w z g f h → w418446 w z (n * g) (fun O => f O ^ n) (n * h)) ∧
  ∀ (ι : Type) [Fintype ι] g (f : ι → ∀ O : ValuationSubring L, O.ValueGroup) (h : ι → ℝ), (∀ i, w418446 w z g (f i) (h i)) →
    w418446 w z (card ι * g) (fun O => ∏ i, f i O) (∑ i, h i)
def w896348 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (n ν k g r : ℕ) (c : ι → F) (S : Finset ι)
  (y : Fin n × Fin ν → F) (M : w558391 c S y k (T 10 g)) (κ : Subfield M.L) (H : ℝ), k ≤ g → r ≤ g → n ≤ g → 0 ≤ H → (∀ i, M.ξ i ∈ κ) →
  ¬ w536890 (T 30 g) (Sum.elim (fun t : S => c t) y) → (∀ l, w168457 ![1, Sum.elim c y l] ≤ H) →
  ∀ (D : ∀ i, Fin ν → Derivation κ (adjoin κ (Set.range fun a => M.η (i, a))) (adjoin κ (Set.range fun a => M.η (i, a))))
    (U : ∀ i, Finset (Fin ν → adjoin κ (Set.range fun a => M.η (i, a)))),
  (∀ i a b, D i a ⟨M.η (i, b), subset_adjoin _ _ ⟨b, rfl⟩⟩ = if a = b then 1 else 0) →
  (∀ i, ∀ u ∈ U i, w527511 (D i) u ≠ 0 ∧ ∀ b, w913216 g (Sum.elim M.ξ fun a => M.η (i, a)) (u b : M.L)) →
  ∀ (g₀ : M.L) (a : ∀ O : ValuationSubring M.L, O.ValueGroup) (f : Fin n → ∀ O : ValuationSubring M.L, O.ValueGroup) (h h' : ℝ),
  g₀ ≠ 0 → w913216 g (Sum.elim M.ξ M.η) g₀ → w418446 (Sum.elim M.ξ M.η) M.z g a h →
  (∀ i, ∃ h₁ ≤ h', w418446 (Sum.elim M.ξ M.η) M.z g (f i) h₁) →
  (∀ O : ValuationSubring M.L, (∀ q : ℚ, (q : M.L) ∈ O) → ∀ i, ∃ u ∈ U i, (∀ b, O.valuation (u b : M.L) = 1) ∧
    O.valuation g₀ * a O ≤ O.valuation (w527511 (D i) u).1 ^ r * f i O) →
  n * h ≤ n * h' + r * (2 * (card ι : ℝ) ^ 2 + 1) * H + (T 70 g : ℕ) * (finrank ℚ F + w360195 F)
def w228005 : Prop := ∀ ν s, 2 ≤ s → ∃ b₀ c : ℕ, b₀ + c ≤ T 12 (ν + s) ∧ ∀ (K : Type) [Field K] [NumberField K] (Φ : w901613.v838904 K ν s)
  (X Y : Set (v954643 K ν)) (U η : ℝ) (m : ℕ), 1 ≤ U → Φ.v006515 X Y → w135607 U X → w135607 U Y →
  (∀ u : GL (Fin (ν + 1)) K, ¬ w932892 (c + m) X fun x => ht (u.1.mulVec x) ≤ η * U) →
  ∃ (r : K) (A : Fin (ν + 1) → Fin (ν + 1) → v514832 K ν) (z : w611616 ν m → Fin (ν + 1) ⊕ Fin (ν + 1) → v954643 K ν), r ≠ 0 ∧
    (∀ a, MvPolynomial.X a ^ b₀ = ∑ i, A a i * (C r * Φ.F i)) ∧ (∀ a b, (A a b).IsHomogeneous (b₀ - s)) ∧
    (∀ a α, w168457 ![1, r * (Φ.F a).coeff α] ≤ c * U ∧ ∀ b, w168457 ![1, (A a b).coeff α] ≤ c * U) ∧
    (∀ i t, z i t 0 = 1 ∧ ∃ e : K, e • z i t ∈ X) ∧ (∀ i, η * U < w168457 (w683382 (z i))) ∧
    ∀ t (G : v514832 K ν), G.IsHomogeneous m → (∀ i, eval (z i t) G = 0) → G = 0
def w825833 : Prop := w250134 → w526387 → v824674 → w554994 → w191830 → w896348 → w228005 → ∀ N, 1 ≤ N → w480905 N

end
end w456828.B
