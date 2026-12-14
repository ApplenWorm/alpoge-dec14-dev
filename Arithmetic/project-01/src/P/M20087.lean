import P.M88588
import P.M45159

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev w892880 (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def w022064 {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def w693447 (S : Matrix (Fin r) (Fin r) ℚ) (m : w892880 r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def w886607 (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def w775760 (𝔲 : Sub r) (X : ℝ) (T T' : w300491 (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  w228282.w668408 𝔮 (w228578 T T') ∧ w117227 𝔮 N ∧
    ∀ T₀ ∈ w228282.v460018 (v482476 g 𝔲) T, ∀ T'' ∈ w982834 g r, w228282.w668408 𝔮 (w228578 T₀ T'') → T'' ∈ w228282.v460018 (w240665 𝔲 T') T'
def w903345 (𝔲 : Sub r) (B : ℕ) (T : w300491 (g + r)) : Prop := ∃ 𝔫, w228282.w496948 𝔫 T ∧ w228282.v460018 𝔫 T ⊆ w228282.v460018 (w240665 𝔲 T) T ∧
  ¬ w228282.v460018 𝔫 T ⊆ w228282.v460018 (v482476 g 𝔲) T ∧ w117227 𝔫 B
def v261831 (M : ℕ) (𝔲 : Sub r) (T : w300491 (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : w892880 r → ℤ) (c : Option (w892880 r) → w529675 g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * w693447 S m = 0) ∧
    (∀ o c', O.valuation (w228282.co M T (o, c')) ≤ O.valuation (w228282.co M T (o, c o))) ∧
    O.valuation (∏ m, (w228282.co M T (some m, c (some m)) / w228282.co M T (none, c none)) ^ χ m) ≠ 1
def w536022 (M : ℕ) (𝔲 : Sub r) (T : w300491 (g + r)) : Prop := ∃ (s : Finset (w892880 r)) (c : Option (w892880 r) → w529675 g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => w693447 S.1 m.1) ∧ w228282.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, w228282.co M T (some m, c (some m)) = w228282.co M T (none, c none)
def w740649 (𝔲 : Sub r) (V : Set (w300491 (g + r))) (p : w300491 (g + r)) : Prop := ∀ T : ℂ → w300491 (g + r), w481202 T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → w890648 1 (w536605 T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ w228282.v460018 (v482476 g 𝔲) p
def w703009 (M : ℕ) (T : w300491 (g + r)) (k : w870640) (y : w247873 g r M × w247873 g r M → k) : Prop :=
  T ∈ w982834 g r ∧ w882505 M ∈ k ∧ ∀ i, (y i : ℂ) = w022064 (w228282.co M T) i

def w976268 : Prop := w820043 fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ w982834 g r, ∃ T ∈ w228282.v460018 (v482476 g 𝔲) p, w536022 M 𝔲 T ∧
  ∀ k : w870640, w882505 M ∈ k → (∀ i, w022064 (D.θ p) i ∈ k) → F.w047238 k.toSubfield c (w228282.co M T)
def w248964 : Prop := w820043 fun g r M 𝔲 D => ∀ (E : w870640) [NumberField E] V, F.v556251 (w982834 g r) (F.w704162 D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : w870640) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → w882505 M ∈ k →
    (∀ i, w022064 (D.θ T) i ∈ k) → w703009 M T k₁ y → w536022 M 𝔲 T → w740649 𝔲 V T → w654877 k (v261831 M 𝔲 T) t →
      ht y ≤ C * (w909225 k + t + Module.finrank ℚ k)
def w860403 (g r M : ℕ) (P : w300491 (g + r) → w300491 (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : w300491 (g + r)) (k : w870640) [NumberField k] y y', w886607 𝔲 →
    w703009 M T k y → w703009 M T' k y' →
    (w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ w775760 𝔲 (A ^ c) T T') ∧
    (w654877 k (fun O => w337852 (w022064 (w228282.co M T)) (w022064 (w228282.co M T')) O ∧ P T T' O ∧
      (T' ∉ w059429 (w457624 g r M) (w228282.v460018 (v482476 g 𝔲) T) ∨ v261831 M 𝔲 T' O)) (ht y / A + A ^ c) ∨ w903345 𝔲 B T')
def w217989 : Prop := ∀ g, w143928 fun M => ∀ r, w860403 g r M fun _ _ _ => True
def w078665 : Prop := ∀ g, w143928 fun M => ∀ r, ∃ c : ℕ, ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] y, w703009 M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), w228282.w668408 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ w228282.v804134 T) ∧ w117227 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def w261701 : Prop := w820043 fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.v556251 (w982834 g r) (F.w704162 D.θ E) V → (∀ y ∈ E, σ y = y) → F.v089376 (w982834 g r) D.θ σ p p' →
    D.v383889 V p' → D.v383889 V p
def w393665 : Prop :=
  w496287 → w378522 → w183430 → w289549 → w584686 → w179945 → w261701 → w976268 → w771909 → w248964 → w217989 → w078665 → w228282.w506229 v783589

def w704813 (M : ℕ) (T : w300491 (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : w613553 g → ℤ, ∃ c : w529675 g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (w228282.co M T (none, c')) ≤ O.valuation (w228282.co M T (none, c))
def w962156 : Prop := ∀ g, w143928 fun M => ∀ r, w860403 g r M fun _ T' O => w704813 M T' O ∧ ¬ v261831 M ⊥ T' O
def w805654 : Prop := ∀ g, w143928 fun M => ∀ r, w860403 g r M fun _ T' O => w704813 M T' O

end w228282.w642562
