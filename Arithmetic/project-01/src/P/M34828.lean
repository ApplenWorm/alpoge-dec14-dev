import P.M58199
import P.M45727

set_option autoImplicit false
noncomputable section
namespace w056723.w437932
open MvPolynomial MeasureTheory Filter Topology w848704 w957154.A
open scoped ENNReal
section
variable {k ι κ α : Type} [Field k]
def w430761 (T : Set (ι → k)) : Set (ι → k) := {x | ∀ P : MvPolynomial ι k, (∀ y ∈ T, eval y P = 0) → eval x P = 0}
def w381933 (q : α → MvPolynomial ι k) (w : MvPolynomial ι k) : Set (ι → k) := {x | (∀ a, eval x (q a) = 0) ∧ eval x w ≠ 0}
def v644959 (s : κ → MvPolynomial ι k) (x : ι → k) : κ → k := fun j => eval x (s j)
def w488775 (C : ℕ) (T : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ C → (∀ y ∈ T, eval y A = 0) → eval x A = 0) → x ∈ w430761 T
def w346320 (T : Set (ι → k)) : Prop := T.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ T, eval x (A * B) = 0) → (∀ x ∈ T, eval x A = 0) ∨ ∀ x ∈ T, eval x B = 0
def w524790 (q : α → MvPolynomial ι k) : Prop := ∀ a, ∃ e, (q a).IsHomogeneous e
end
def w993087 : Prop := ∀ (O k σ : Type) [CommRing O] [IsNoetherianRing O] [Field k] [Finite σ] (m : MonomialOrder.{0, 0} σ) (J : Ideal (MvPolynomial σ O)), ∃ G : Finset (MvPolynomial σ O),
  ∀ (φ : O →+* k), ∀ p ∈ J, map φ p ≠ 0 → ∃ g ∈ G, g ∈ J ∧ map φ g ≠ 0 ∧ m.degree (map φ g) ≤ m.degree (map φ p)
def w675701 : Prop := ∀ (k ι κ : Type) [Field k] [IsAlgClosed k] [Fintype ι] [Fintype κ] (D : ℕ), ∃ C, ∀ (α : Type) (π : κ → ι) (q : α → MvPolynomial ι k) w,
  (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → w488775 C ((· ∘ π) '' w381933 q w)
def w478065 : Prop := ∀ (X : Type) [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (U : Ultrafilter ℕ), ↑U ≤ (atTop : Filter ℕ) →
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → ℕ → X), IsProbabilityMeasure μ ∧ ∀ f : ℕ → X → ℝ≥0∞, (∀ i, Measurable (f i)) →
    Measurable (fun ω => liminf (fun i => f i (τ ω i)) U) ∧ ∫⁻ ω, liminf (fun i => f i (τ ω i)) U ∂μ ≤ liminf (fun i => ∫⁻ x, f i x ∂P) U
def w767177 : Prop := ∀ (A : w289605) n (c : Fin (n + 1) → ℂ) (a : ℂ), c ≠ 0 → ∑ j, c j * a ^ (j : ℕ) = 0 → A.h ![1, a] ≤ A.h c + Real.log (n + 1)
def w686478 : Prop := ∃ (A : w289605) (j : w687479 →+* ℂ), ∀ (κ : Type) [Fintype κ] (x : κ → w687479), x ≠ 0 → v319926 x = A.h (j ∘ x)
structure w957991 where
  U : Ultrafilter ℕ
  r : ℕ → ℂ → w687479
  top : ↑U ≤ (atTop : Filter ℕ)
  hom : (∀ i, r i 0 = 0 ∧ r i 1 = 1) ∧ ∀ a b, ∀ᶠ i in U, r i (a + b) = r i a + r i b ∧ r i (a * b) = r i a * r i b
structure w559729 extends w957991 where
  w069986 : ∀ y : ℕ → w687479, (∃ B, ∀ᶠ i in U, v319926 ![1, y i] ≤ B) ↔ ∃ a, ∀ᶠ i in U, r i a = y i
structure w977758 extends w559729 where
  A : w289605
  ht : ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), x ≠ 0 → Tendsto (fun i => v319926 (r i ∘ x)) U (𝓝 (A.h x))
def w957991.v836415 (L : w957991) (i : ℕ) {ι : Type} (P : v921748 ι) : MvPolynomial ι w687479 := ∑ m ∈ P.support, monomial m (L.r i (P.coeff m))
def w663842 : Prop := Nonempty w559729
def w264092 : Prop := Nonempty w977758
def w199981 : Prop := w686478 → w370465 → w385401 → w478065 → w663842 → w264092
def w942037 : Prop := ∀ L : w957991, (∀ a ≠ 0, ∀ᶠ i in L.U, L.r i a ≠ 0) ∧ ∀ (ι : Type) (P : v921748 ι), (∀ i, (∀ m, (L.v836415 i P).coeff m = L.r i (P.coeff m)) ∧ (L.v836415 i P).totalDegree ≤ P.totalDegree ∧
    (∀ e, P.IsHomogeneous e → (L.v836415 i P).IsHomogeneous e) ∧ (∀ a, L.v836415 i (C a : v921748 ι) = C (L.r i a)) ∧ ∀ j, L.v836415 i (X j : v921748 ι) = X j) ∧
  (∀ Q, ∀ᶠ i in L.U, L.v836415 i (P + Q) = L.v836415 i P + L.v836415 i Q ∧ L.v836415 i (P - Q) = L.v836415 i P - L.v836415 i Q ∧ L.v836415 i (P * Q) = L.v836415 i P * L.v836415 i Q) ∧
  (∀ x, ∀ᶠ i in L.U, eval (L.r i ∘ x) (L.v836415 i P) = L.r i (eval x P)) ∧ ∀ (κ : Type) (s : ι → v921748 κ), ∀ᶠ i in L.U, L.v836415 i (bind₁ s P) = bind₁ (L.v836415 i ∘ s) (L.v836415 i P)
def w007594 : Prop := ∀ (L : w957991) (c : Finset ℂ), ∃ e : ℂ ≃+* Germ (L.U : Filter ℕ) w687479, ∀ a ∈ c, e a = (↑fun i => L.r i a : Germ (L.U : Filter ℕ) w687479)
def w924645 : Prop := ∀ (L : w957991) (ι α γ : Type) (κ β : γ → Type) [Finite ι] [Finite α] [Finite γ] [∀ c, Finite (κ c)] [∀ c, Finite (β c)] (P : α → v921748 ι) w (π : ∀ c, ι → κ c)
  (Q : ∀ c, β c → v921748 (κ c)) (v : ∀ c, v921748 (κ c)), w381933 P w ⊆ ⋃ c, (· ∘ π c) '' w381933 (Q c) (v c) →
    ∀ᶠ i in L.U, w381933 (L.v836415 i ∘ P) (L.v836415 i w) ⊆ ⋃ c, (· ∘ π c) '' w381933 (L.v836415 i ∘ Q c) (L.v836415 i (v c))
def w214240 : Prop := ∀ (L : w957991) (ι κ α β μ ν : Type) [Fintype ι] [Fintype κ] [Finite α] [Finite β] [Fintype μ] [Finite ν] (P : α → v921748 ι) w (Q : β → v921748 κ) v
  (a : μ → ι) (b : ν → ι) (a' : μ → κ) (b' : ν → κ), (∀ x ∈ w381933 P w, x ∘ a ∈ w430761 ((· ∘ a') '' {z ∈ w381933 Q v | z ∘ b' = x ∘ b})) →
    ∀ᶠ i in L.U, ∀ x ∈ w381933 (L.v836415 i ∘ P) (L.v836415 i w), x ∘ a ∈ w430761 ((· ∘ a') '' {z ∈ w381933 (L.v836415 i ∘ Q) (L.v836415 i v) | z ∘ b' = x ∘ b})
def w687109 : Prop := ∀ (L : w957991) (ι α : Type) [Fintype ι] [Finite α] (q : α → v921748 ι) w, w346320 (w381933 q w) → ∀ᶠ i in L.U, w346320 (w381933 (L.v836415 i ∘ q) (L.v836415 i w))
def w711017 : Prop := ∀ (L : w957991) (ι α : Type) [Fintype ι] [Finite α] (q : α → v921748 ι) w, ∀ᶠ i in L.U, dim (w381933 (L.v836415 i ∘ q) (L.v836415 i w)) = dim (w381933 q w)
def w864606 : Prop := ∀ (L : w957991) (ι α : Type) [Fintype ι] [Finite α] (q : α → v921748 ι) w (T : Set (ι → ℂ)) D, w381933 q w ⊆ w430761 T → ∃ S : Finset (ι → ℂ), ↑S ⊆ T ∧
  ∀ᶠ i in L.U, ∀ A : MvPolynomial ι w687479, A.totalDegree ≤ D → (∀ y ∈ S, eval (L.r i ∘ y) A = 0) → ∀ x ∈ w381933 (L.v836415 i ∘ q) (L.v836415 i w), eval x A = 0
def w231710 : Prop := ∀ (L : w559729) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → v921748 ι) (s : κ → v921748 ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∃ c : ℝ, ∀ᶠ i in L.U,
  ∀ x : ι → w687479, x ≠ 0 → (v644959 (L.v836415 i ∘ s) x ≠ 0 → v319926 (v644959 (L.v836415 i ∘ s) x) ≤ e * v319926 x + c) ∧ (w524790 q → (∀ y ∈ w381933 q 1, v644959 s y = 0 → y = 0) → x ∈ w381933 (L.v836415 i ∘ q) 1 →
    v644959 (L.v836415 i ∘ s) x ≠ 0 ∧ e * v319926 x ≤ v319926 (v644959 (L.v836415 i ∘ s) x) + c)
def v156560 {κ : Type} [Finite κ] (F : κ → MvPolynomial κ w687479) (d : ℕ) (x : κ → w687479) : ℝ := limUnder atTop fun l : ℕ => v319926 ((v644959 F)^[l] x) / (d : ℝ) ^ l
def w245643 : Prop := ∀ (L : w559729) (κ α : Type) [Fintype κ] [Finite α] d (q : α → v921748 κ) (F : κ → v921748 κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → w524790 q →
  (∀ y ∈ w381933 q 1, v644959 F y ∈ w381933 q 1 ∧ (v644959 F y = 0 → y = 0)) → ∃ c : ℝ, ∀ᶠ i in L.U, let G := L.v836415 i ∘ F; ∀ x ∈ w381933 (L.v836415 i ∘ q) 1, x ≠ 0 → v644959 G x ∈ w381933 (L.v836415 i ∘ q) 1 ∧ v644959 G x ≠ 0 ∧
    Tendsto (fun l : ℕ => v319926 ((v644959 G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (v156560 G d x)) ∧ |v319926 x - v156560 G d x| ≤ c ∧ 0 ≤ v156560 G d x ∧ v156560 G d (v644959 G x) = d * v156560 G d x ∧
      ∀ t : w687479, t ≠ 0 → v156560 G d (t • x) = v156560 G d x
def w510760 : Prop := ∀ (L : w957991) (ι κ α : Type) [Fintype ι] [Fintype κ] [Finite α] (q : α → v921748 ι) (s : κ → v921748 ι) (e : ℕ), (∀ j, (s j).IsHomogeneous e) → ∀ᶠ i in L.U, ∃ c : ℝ,
  ∀ x : ι → w687479, x ≠ 0 → (v644959 (L.v836415 i ∘ s) x ≠ 0 → v319926 (v644959 (L.v836415 i ∘ s) x) ≤ e * v319926 x + c) ∧ (w524790 q → (∀ y ∈ w381933 q 1, v644959 s y = 0 → y = 0) → x ∈ w381933 (L.v836415 i ∘ q) 1 →
    v644959 (L.v836415 i ∘ s) x ≠ 0 ∧ e * v319926 x ≤ v319926 (v644959 (L.v836415 i ∘ s) x) + c)
def w177168 : Prop := ∀ (L : w957991) (κ α : Type) [Fintype κ] [Finite α] d (q : α → v921748 κ) (F : κ → v921748 κ), 2 ≤ d → (∀ j, (F j).IsHomogeneous d) → w524790 q →
  (∀ y ∈ w381933 q 1, v644959 F y ∈ w381933 q 1 ∧ (v644959 F y = 0 → y = 0)) → ∀ᶠ i in L.U, ∃ c : ℝ, let G := L.v836415 i ∘ F; ∀ x ∈ w381933 (L.v836415 i ∘ q) 1, x ≠ 0 → v644959 G x ∈ w381933 (L.v836415 i ∘ q) 1 ∧ v644959 G x ≠ 0 ∧
    Tendsto (fun l : ℕ => v319926 ((v644959 G)^[l] x) / (d : ℝ) ^ l) atTop (𝓝 (v156560 G d x)) ∧ |v319926 x - v156560 G d x| ≤ c ∧ 0 ≤ v156560 G d x ∧ v156560 G d (v644959 G x) = d * v156560 G d x ∧
      ∀ t : w687479, t ≠ 0 → v156560 G d (t • x) = v156560 G d x
def w943200 (A : w289605) {N d : ℕ} (f : w201436 ℂ N d) (Z : Set (Fin (N + 1) → ℂ)) : Prop := ∀ ε > (0 : ℝ), w486858 {x | ∀ᶠ l in atTop, A.h (f.v987712^[l] x) ≤ ε * d ^ l} Z
def w701412 : Prop := ∀ (L : w957991) (A : w289605) N d (f : w201436 ℂ N d) n (q : Fin n → v921748 (Fin (N + 1))), 2 ≤ d → w524790 q → w667230 (w381933 q 1 \ {0}) →
  w943200 A f (w381933 q 1 \ {0}) → ∃ (w : _) (e : ℕ), 0 < e ∧ w.IsHomogeneous e ∧ (w381933 q w).Nonempty ∧ ∀ y ∈ w381933 q w, ∃ C : ℝ,
    ∀ᶠ i in L.U, ∀ δ > 0, w381933 (L.v836415 i ∘ q) (L.v836415 i w) ⊆ w430761 {z ∈ w381933 (L.v836415 i ∘ q) (L.v836415 i w) | v156560 (L.v836415 i ∘ f.F) d z ≤ C * v156560 (L.v836415 i ∘ f.F) d (L.r i ∘ y) + δ}
end w056723.w437932
