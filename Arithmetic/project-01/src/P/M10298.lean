import P.M62711
set_option autoImplicit false

noncomputable section
namespace w249175
open Module Matrix
open Fintype (card)
section w395860
variable {ι κ T Z : Type}
def w466570 (e : ℕ) (y : Z → ι → Q) : Submodule Q (Z → Q) := .span Q (Set.range fun w z => v454453 e (y z) w)
def v857391 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : ℕ := finrank Q (w466570 e fun z : S => y z)
def w351761 (x : T → ι → Q) (s : Q ≃+* Q) (p : T × T) : ι × ι → Q := w401430 (x p.1) (s ∘ x p.2)
def w673381 {r : ℕ} (v : w294945) (A : Matrix (Fin r) (Fin r) Q) : ℝ := ∑ i, Real.log (v558972 v (A i)) - Real.log (v A.det)
def Ab (p : ℕ) (v : w294945) : Prop := p.Prime ∧ IsNonarchimedean v ∧ v p = (p : ℝ)⁻¹
def w385834 (k : w036667) (s : Q ≃+* Q) (Ω : ℝ) : Prop := ∃ P : Finset ℕ, Ω ≤ ∑ p ∈ P, Real.log p ∧ ∀ p ∈ P, ∃ (v : w294945) (s' : Q ≃+* Q), Ab p v ∧
  (∀ z, v z ≤ 1 → v (s' z - z) < 1) ∧ ∀ z ∈ k, s' z = s z
variable [Fintype ι] [Fintype κ]
def w034899 (e : ℕ) (y : Z → ι → Q) (S : Set Z) : Set Z := {b | ∀ p : w387038 e ι, (∀ a ∈ S, p ⬝ᵥ v454453 e (y a) = 0) → p ⬝ᵥ v454453 e (y b) = 0}
variable [AddCommGroup T]
omit [Fintype ι] in
def row (y : T → ι → Q) (n a b : ℕ) (z : T) := w401430 (v454453 a (y (n • z))) (v454453 b (y z))
omit [Fintype ι] in
def w379601 (y : T → ι → Q) (C : ℕ) : Prop := ∀ ν a b, C * 4 ^ ν ≤ b → ∃ c : T → Q, (∀ z, c z ≠ 0) ∧
  Submodule.span Q (Set.range fun J z => c z * row y (2 ^ ν) a b z J) = w466570 (a * 4 ^ ν + b) y
def v201174 (S : Set T) (b : T) : Set (T × T) := (fun a => (a, a + b)) '' S
def w261621 (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∀ b, (0, b) ∈ v510590 (w351761 x s) (v201174 Γ 0) → IsOfFinAddOrder b → b = 0
omit [AddCommGroup T] in
def w091114 (x : T → ι → Q) (s : Q ≃+* Q) (Γ : Set T) : Prop := ∃ M : Matrix ι ι Q, ∀ a ∈ Γ, w478944 (s ∘ x a) (M *ᵥ x a)
def w049370 (x : T → ι → Q) (R : ℕ) : Prop := (∀ K : AddSubgroup T, v510590 x K ⊆ K → (∀ b ∈ K, 2 • b = 0 → b = 0) → (K : Set T).Finite) ∧
  ∀ l : ℕ, 0 < l → {b : T | l • b = 0}.encard ≤ (l ^ R : ℕ)
def w943200 (k : w036667) (x : T → ι → Q) (S : Set T) (t U : ℝ) : Prop :=
  0 ≤ t ∧ 1 ≤ U ∧ (∀ a ∈ S, w878349 k (x a) ∧ w626589 (ht ∘ x) a ≤ t) ∧ ∀ a, ht (x a) ≤ w626589 (ht ∘ x) a + U
end w395860

def w818606 : Prop := ∀ (v : w294945) (r r' : ℕ) (A A' : Matrix (Fin r) (Fin r) Q) (S T : Matrix (Fin r) (Fin r') Q) (l l' : Fin r → Q) (α α' : ℝ),
  A.det ≠ 0 → A'.det ≠ 0 → Function.Injective T.mulVec → (∀ i, l i ≠ 0) → A * S = diagonal l * A * T → A' * S = diagonal l' * A' * T →
  0 < α → (∀ I : Finset (Fin r), I.card = r' → α ≤ ∏ i ∈ I, v (l i) ∧ ∏ i ∈ I, v (l' i) ≤ α') →
    Real.log α - Real.log α' ≤ w673381 v A + w673381 v A' + 2 * Real.log (wt v (r ^ (2 * r)))
def w025537 : Prop := ∀ (F : w036667) (r D : ℕ) (A : Matrix (Fin r) (Fin r) Q), FiniteDimensional ℚ F → finrank ℚ F ≤ D → A.det ≠ 0 →
  (∀ i, w878349 F (A i)) → (∀ (P : Finset ℕ) (v : ℕ → w294945), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, w673381 (v p) A ≤ D * (∑ i, ht (A i) + r * Real.log r)) ∧
    ∀ (φ : Q →+* ℂ) (v : w294945), (∀ z, v z = ‖φ z‖) → w673381 v A ≤ D * (∑ i, ht (A i) + r * Real.log r)
def w470326 : Prop := ∀ (Z J : Type) [Fintype J] (f : J → Z → Q) (A B : Set Z),
  (∀ p : J → Q, (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0) → ∃ (r : ℕ) (j : Fin r → J) (z z' : Fin r → Z),
    r = finrank Q (Submodule.span Q (Set.range fun j (b : B) => f j b)) ∧ (∀ i, z i ∈ A ∧ z' i ∈ B) ∧
    (of fun i l => f (j l) (z i)).det ≠ 0 ∧ (of fun i l => f (j l) (z' i)).det ≠ 0 ∧
    ∀ g ∈ Submodule.span Q (Set.range f), ∃ c : Fin r → Q, ∀ w ∈ A ∪ B, g w = ∑ l, c l * f (j l) w
def w371328 : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (k₀ m N J : ℕ), (∀ z, y z ≠ 0) → S.Nonempty →
  (∀ e, 0 < v857391 e y S ∧ v857391 e y S ≤ v857391 (e + 1) y S ∧ v857391 e y S ≤ (e + 1) ^ card ι) ∧
    (0 < N → (k₀ + J * N * m + 1) ^ card ι < 2 ^ J → ∃ i < J * N, N * v857391 (k₀ + i * m + m) y S ≤ (N + 1) * v857391 (k₀ + i * m) y S)
def w758992 : Prop := ∀ (ι Z : Type) [Fintype ι] (y : Z → ι → Q) (S : Set Z) (p : ℕ) (v : w294945) (r k a t : ℕ) (g : Fin r → Z → Q)
  (z z' : Fin r → Z) (P P' : Z → Fin 2 → Q) (ϖ : Q) (I : Finset (Fin r)), Ab p v → (∀ w, y w ≠ 0) → (∀ i, z i ∈ S ∧ z' i ∈ S) →
  (of fun i l => g l (z i)).det ≠ 0 → (of fun i l => g l (z' i)).det ≠ 0 →
  (∀ f ∈ w466570 (k + a * t) y, ∃ c : Fin r → Q, ∀ w ∈ S, f w = ∑ l, c l * g l w) → (∀ i j, (fun w => P w i * P' w j) ∈ w466570 t y) →
  ϖ ≠ 0 → v ϖ < 1 → (∀ i, v (P (z' i) 0 * P' (z' i) 1 - P (z' i) 1 * P' (z' i) 0) ≤ v ϖ * (v558972 v (P (z' i)) * v558972 v (P' (z' i)))) →
  (∀ i ∈ I, P (z i) ≠ 0 ∧ P' (z i) ≠ 0 ∧ ¬ w217070 v (P (z i)) (P' (z i))) →
    a * ((I.card : ℝ) + v857391 k y S - r) * -Real.log (v ϖ) ≤ w673381 v (of fun i l => g l (z i)) + w673381 v (of fun i l => g l (z' i))
def w026662 : Prop := ∀ (k : w036667) (D : ℕ), FiniteDimensional ℚ k → finrank ℚ k ≤ D → (∀ p v, Ab p v →
  (∀ z ∈ k, v z < 1 → v z ^ D ≤ (p : ℝ)⁻¹) ∧ ∃ π ∈ k, π ≠ 0 ∧ v π < 1 ∧ ∀ z ∈ k, z ≠ 0 → ∃ n : ℤ, v z = v π ^ n) ∧
    ∀ z ∈ k, z ≠ 0 → ∀ (P : Finset ℕ) (v : ℕ → w294945), (∀ p ∈ P, Ab p (v p)) → ∑ p ∈ P, |Real.log (v p z)| ≤ 2 * D * ht ![1, z]
def w697855 : Prop := ∀ (k : w036667) (Ω : ℝ), FiniteDimensional ℚ k → 0 ≤ Ω → ∃ (k₁ : w036667) (_ : NumberField k₁), k₁ ≤ k ∧
  (∀ z ∈ k, (∀ s, w385834 k s Ω → s z = z) → z ∈ k₁) ∧ Real.log |(NumberField.discr k₁ : ℝ)| ≤ 2 * finrank ℚ k ^ 3 * Ω
def w584708 : Prop := ∀ (ι Z : Type) [Fintype ι] (x : Z → ι → Q) (β e : ℕ) (K : Set Z), (∀ a, x a ≠ 0) → (∀ a b, w478944 (x a) (x b) → a = b) →
  v468098 β x → w034899 e x K ⊆ K → K.Finite → K.encard ≤ ((e + β + 2) ^ (2 ^ card ι) : ℕ)
def w357598 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L s, v176951 x L →
  (∃ L', v176951 (w351761 x s) L') ∧ ∀ C, w379601 x C → w379601 (w351761 x s) C
def w296086 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (y : T → ι → Q) L (Γ : AddSubgroup T) e, v176951 y L →
  ∃ H : AddSubgroup T, Γ ≤ H ∧ w034899 (4 * e) y H ⊆ H ∧ ∀ g ∈ H, ∀ n ≤ e, w034899 n y ((· + g) '' Γ) = w034899 n y Γ
def w488579 : Prop := ∀ (ι T : Type) [Fintype ι] [AddCommGroup T] (x : T → ι → Q) L (k : w036667) (l : ℕ) (b : T) (w183258 : Q), v176951 x L →
  (∀ a a', w478944 (x a) (x a') → a = a') → l.Prime → b ≠ 0 → l • b = 0 → IsPrimitiveRoot w183258 l → w183258 ∈ k → (∀ i, w231743 k (L i)) → w878349 k (x b) →
    ∃ (n : ℕ) (P : Fin n → Matrix (Fin 2) (Fin (2 * l) → ι) Q), n ≤ (l * card ι + 1) ^ 3 ∧ (∀ j i, w231743 k (P j i)) ∧ ∀ a, ∃ (j : Fin n) (c ζ : Q),
      c ≠ 0 ∧ IsPrimitiveRoot ζ l ∧ w478944 (P j *ᵥ v454453 _ (x a)) ![1, c] ∧ w478944 (P j *ᵥ v454453 _ (x (a + b))) ![1, ζ * c] ∧
      ∀ U : ℝ, (∀ m : ℕ, ht (x (a + m • b)) ≤ U) → ht ![1, c] ≤ l * (U + (l * card ι + 1) ^ 2)

def w275434 : Prop := w944105 fun _ R _ x _ => w379601 x (w731930 2 R)
def w994896 : Prop := w944105 fun {_ T _} _ _ _ k _ _ x _ => ∀ γ : Q ≃+* Q, (∀ z ∈ k, γ z = z) → ∃ ρ : T ≃+ T, ∀ a, w478944 (x (ρ a)) (γ ∘ x a)
def w522907 : Prop := w944105 fun k R _ x _ => ∀ (k' : w036667) s (l Z : ℕ) b (ζ : Q) S t U, k ≤ k' → FiniteDimensional ℚ k' → finrank ℚ k' + l ≤ Z →
  w943200 k' x S t U → Z ^ w731930 4 R * (t + 1) ≤ U → w385834 k' s (U / Z) → l.Prime → l • b = 0 → IsPrimitiveRoot ζ l → ζ ∈ k' → w878349 k' (x b) →
  (∀ n ≤ Z ^ w731930 3 R, w034899 n (w351761 x s) (v201174 (AddSubgroup.closure S) b) = w034899 n (w351761 x s) (v201174 (AddSubgroup.closure S) 0)) → b = 0
def w220639 : Prop := w944105 fun k R _ x _ => ∀ s (Z : ℕ) S t U, w049370 x R → finrank ℚ k + 1 ≤ Z → w943200 k x S t U → Z ^ w731930 6 R * (t + 1) ≤ U →
  w385834 k s (U / Z) → w261621 x s (AddSubgroup.closure S)
def w640954 : Prop := w944105 fun {ι _ _} _ _ _ k R _ x _ => ∀ S t U, w943200 k x S t U → (∀ b, b ∈ v510590 x (AddSubgroup.closure S)) →
  ∃ g : (ι → Q) ≃ₗ[Q] ι → Q, (∀ y, ht (g y) ≤ ht y + w731930 1 R * (t + U)) ∧ (∃ C, ∀ y, ht y ≤ ht (g y) + C) ∧ ∀ k₁ : w036667,
    (∀ z ∈ k, (∀ s, w091114 x s (AddSubgroup.closure S) → s z = z) → z ∈ k₁) → ∀ a ∈ AddSubgroup.closure S, w878349 k₁ (g (x a))
def w640528 : Prop := w944105 fun {ι _ _} _ _ _ _ R β x ξ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : w036667) Y (H : ℝ), (∀ b, b ∈ w034899 (2 * R) x Y) →
  (∀ a ∈ Y, ∀ m ∈ ({1, 2} : Set ℕ), w878349 k₁ (g (x (m • a))) ∧ ht (g (x (m • a))) ≤ H) → w773707 β ξ (w731930 2 R * (H + 1)) ∧
    ∃ F : Matrix ι (Fin 4 → ι) Q, (∀ i, w231743 k₁ (F i)) ∧ ∀ a, w478944 (F *ᵥ v454453 4 (g (x a))) (g (x (2 • a)))
def w951194 : Prop := w944105 fun k R _ x _ => ∀ (Z : ℕ) S t U, w943200 k x S t U → finrank ℚ k + U ≤ Z → (∀ b, b ∈ v510590 x (AddSubgroup.closure S)) →
  1 ≤ Z ^ w731930 4 R * t
def w949863 : Prop := w944105 fun {ι _ _} _ _ _ _ R _ x _ => ∀ (g : (ι → Q) ≃ₗ[Q] ι → Q) (k₁ : w036667) [NumberField k₁] (F : Matrix ι (Fin 4 → ι) Q)
  (κ : ℕ) (ω : ℝ), R ≤ κ → (∀ i, w231743 k₁ (F i)) → (∀ a, w478944 (F *ᵥ v454453 4 (g (x a))) (g (x (2 • a)))) →
  finrank ℚ k₁ + Real.log |(NumberField.discr k₁ : ℝ)| ≤ ω →
  (∀ b, b ∈ w034899 (ack 7 κ) x {a | w878349 k₁ (g (x a)) ∧ (ack 7 κ : ℕ) * w626589 (ht ∘ x) a ≤ ω}) →
  (∀ a, w626589 (ht ∘ x) a ≤ ω → ht (g (x a)) ≤ κ * ((ack 7 κ : ℕ) * ω)) → ∃ g' : (ι → Q) ≃ₗ[Q] ι → Q,
    ∀ a, w878349 k₁ (g (x a)) → w626589 (ht ∘ x) a ≤ ω → ht (g' (x a)) ≤ (ack 7 κ : ℕ) * ω / κ
def w944365 : Prop := w944105 fun k R _ x ξ => ∀ (d : ℕ) S (t : ℝ), finrank ℚ k ≤ d → 0 ≤ t → w049370 x R →
  (∀ a ∈ S, w878349 k (x a) ∧ w626589 (ht ∘ x) a ≤ t) → (∀ b, b ∈ v510590 x (AddSubgroup.closure S)) →
  (∀ s, w261621 x s (AddSubgroup.closure S) → w091114 x s (AddSubgroup.closure S)) →
    1 ≤ (2 * d) ^ ack 8 R * t ∧ w632181 ξ ((2 * d) ^ ack 8 R * t)

end w249175
