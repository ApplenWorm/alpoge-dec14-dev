import P.M43680
import P.M85226
import P.M24358

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138
open w228282.w642562 (w870640 w958879 w851393 w022064 v510590 w902915 w886607 w110939 w460226 v019152 w975152 w966260 w243048)
open w810138.w645496 (w231743 v489348 v212767)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w322564 (M : ℕ) (T : w300491 (g + r)) (k : w870640) (X : ℝ) : Prop := T ∈ w982834 g r ∧ FiniteDimensional ℚ k ∧ w642562.w882505 M ∈ k ∧
  w816339 k (co M T) ∧ Module.finrank ℚ k ≤ X ∧ w958879 (w022064 (co M T)) ≤ X
def w161593 (T : w300491 (g + r)) (x : w613553 g → ℝ) (m : Fin r → ℤ) : ℂ :=
  v269580 (v918804 T) x (w340883 T *ᵥ w230523.w011396 m) * ex (((fun j => (m j : ℂ)) ⬝ᵥ w833695 T *ᵥ fun j => (m j : ℂ)) / 2)
def w733864 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : Matrix m n ℚ := (q : ℚ)⁻¹ • z.map Int.cast
def v873229 (T : w300491 (g + r)) (v₀ : w228282.w772616 g r ℚ) : w300491 r := w833695 T + v708981 ((2 : ℝ)⁻¹ • w601501 (w343542 v₀) (w340883 T))
def w280460 (χ : w599178 r ℤ) (U : Submodule ℚ (w228282.w772616 g r ℚ)) : Prop :=
  χ.IsSymm ∧ ∀ w ∈ U, ∀ w' ∈ U, (χ.map Int.cast * w601501 w w').trace = 0
def w381577 (τ : w300491 g) (v : w228282.w772616 g r ℝ) (v₀ : w228282.w772616 g r ℚ) (U : Submodule ℚ (w228282.w772616 g r ℚ)) : Prop :=
  (∀ a ∈ w810138.v804134 τ, ∀ w ∈ U, a * w ∈ U) ∧ v + w343542 v₀ ∈ w821985 ℝ U ∧ ∀ φ : Fin r → v460876 g ℚ, (∀ j, φ j ∈ w230523.w707904 (-w040329 τ)) →
    (∃ b : w613553 g → ℚ, ∑ j, toR (φ j) *ᵥ vᵀ j = fun i => (b i : ℝ)) → ∀ w ∈ U, ∑ j, φ j *ᵥ wᵀ j = 0
def w838525 (s : w300491 r) (U : Submodule ℚ (w228282.w772616 g r ℚ)) (s₀ : w599178 r ℚ) (L : Sub r) : Prop := s₀.IsSymm ∧ w886607 L ∧
  (∀ w ∈ U, ∀ w' ∈ U, w601501 w w' ∈ L) ∧ s + v708981 (w343542 s₀) ∈ w821985 ℂ L ∧ ∀ χ, w280460 χ U →
    (∃ b : ℚ, (χ.map (Int.cast : ℤ → ℂ) * s).trace = (b : ℂ)) → ∀ S ∈ L, (χ.map Int.cast * S).trace = 0

def w664697 : Prop := ∀ g (c : ℝ), 0 < c → w143928 fun M => ∃ e : ℕ, ∀ (τ : w300491 g) k η, v354052 c τ → w231743 M k τ → v489348 M k τ η →
  let P := (Module.finrank ℚ k + η + 2) ^ e
  (∀ i j, |w040329 τ i j| ≤ P) ∧ w893002 τ ≤ P ∧ w230523.v721114 (w230523.w707904 (-w040329 τ)) P ∧ ∃ 𝔩, v212767 𝔩 τ ∧ w230523.v721114 (w645496.v512875 𝔩) P
def v508713 : Prop := ∀ g, w143928 fun M => ∃ C : ℕ, ∀ (τ : w300491 g) k, w231743 M k τ → ∃ k₁ : w870640, FiniteDimensional ℚ k₁ ∧ k ≤ k₁ ∧
  Module.finrank ℚ k₁ ≤ C * Module.finrank ℚ k ^ 2 ∧ ∀ r (v : w228282.w772616 g r ℝ) k', k₁ ≤ k' →
    (∀ j, w816339 k' (v510590 (-J (Fin g) ℤ) (w645496.w309952 τ) M (vᵀ j))) → w909457 (-J (Fin g) ℤ) (w645496.w309952 τ) k' v
def w502376 : Prop := ∀ g, ∃ e : ℕ, ∀ r M, 4 ∣ M → 0 < M → ∀ T ∈ w982834 g r, ∀ c₀, w814753 M (v918804 T) c₀ ≠ 0 →
  ∀ (N n : ℕ) (x : w613553 g → ℤ) (m : Fin r → ℤ), 0 < N → ∑ j, |m j| ≤ n → Le (e * (n ^ 2 + 1))
    ![w161593 T (w230523.v099498 N x) m / w814753 M (v918804 T) c₀] ((fun p : Fin 2 × _ => ![1, 1 / 2] p.1 * w022064 (co M T) p.2) ^ (e * (n ^ 2 + 1)))
def w171139 : Prop := ∀ g, w143928 fun M => ∀ r, 0 < r → ∀ T ∈ w982834 g r, ∀ (k : w870640) σ, w642562.w882505 M ∈ k → w816339 k (co M T) → w409063 k σ →
  ∃ u, w219914 σ T T u
def w362267 : Prop := ∀ g r M, 0 < M → ∃ c : ℕ, ∀ (T : w300491 (g + r)) (k : w870640) [NumberField k] (N : ℕ) (𝓜 : Finset (Fin r → ℤ)),
  0 < N → (∀ σ, w409063 k σ → ∃ u, w219914 σ T T u) → ∃ k' : w870640, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * (N + 2) ^ c ∧ ex (1 / (2 * N ^ 2 : ℕ)) ∈ k' ∧
    ∀ c₀ x, ∀ m ∈ 𝓜, w161593 T (w230523.v099498 N x) m / w814753 M (v918804 T) c₀ ∈ k'
def w707241 : Prop := ∀ g, w143928 fun M => ∀ r, ∃ c : ℕ, ∀ (T : w300491 (g + r)) k (X : ℝ) (Y q : ℕ) v₀ U, w322564 M T k X →
  0 < q → q ≤ Y → w591806 U Y → (∀ w ∈ U, w040329 (v918804 T) * w343542 w ∈ w821985 ℝ U) → w340883 T + w343542 (w733864 q v₀) ∈ w821985 ℝ U → ∃ n : ℕ, 0 < n ∧ n ≤ (Y + 2) ^ c ∧
  ∀ χ : w599178 r ℤ, w280460 χ U → (∀ i j, |χ i j| ≤ Y) → let β := ex (n * (χ.map Int.cast * v873229 T (w733864 q v₀)).trace)
  ∃ k' : w870640, FiniteDimensional ℚ k' ∧ k ≤ k' ∧ Module.finrank ℚ k' ≤ Module.finrank ℚ k * (Y + 2) ^ c ∧ β ∈ k' ∧
    w958879 ![1, β] ≤ (Y + 2) ^ c * (w958879 (w022064 (co M T)) + 1)
def v739701 : Prop := ∀ g r m, ∃ c : ℕ, ∀ τ ∈ w499241 g, ∀ (v : w228282.w772616 g r ℝ) (ψ : Fin m → v460876 g ℤ) (D : Fin m → ℕ) (X : ℕ),
  (∀ i j, |v i j| ≤ 1) → (∀ l, 0 < D l ∧ D l ≤ X ∧ v886128 (ψ l) ∈ w230523.w707904 (-w040329 τ) ∧ ∀ i j, |ψ l i j| ≤ X) →
  w230523.w707904 (-w040329 τ) ⊆ Submodule.span ℚ (Set.range fun l => v886128 (ψ l)) →
  v667774 (of fun p : Fin (m * r) => (D p.divNat : ℝ)⁻¹ • toR (v886128 (ψ p.divNat)) *ᵥ vᵀ p.modNat)ᵀ X →
  ∃ (q : ℕ) (v₀ : w228282.w772616 g r ℤ) (U : _), 0 < q ∧ q ≤ (X + 2) ^ c ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ c) ∧ w591806 U ((X + 2) ^ c) ∧
    w381577 τ v (w733864 q v₀) U
def w171972 : Prop := ∀ g r, ∃ c : ℕ, ∀ (U : Submodule ℚ (w228282.w772616 g r ℚ)) (X : ℕ), w591806 U X → ∃ χ : Fin (r * r) → w599178 r ℤ,
  (∀ l, w280460 (χ l) U ∧ ∀ i j, |χ l i j| ≤ (X + 2) ^ c) ∧ ∀ (s : w300491 r) (Y n : ℕ), 0 < n → n ≤ Y → s.IsSymm → X ≤ Y → (∀ i j, |(s i j).re| ≤ Y) →
    v667774 (replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) Y → ∃ (q : ℕ) (s₀ : w599178 r ℤ) (L : _), 0 < q ∧
      q ≤ (Y + 2) ^ c ∧ (∀ i j, |s₀ i j| ≤ (Y + 2) ^ c) ∧ w591806 L ((Y + 2) ^ c) ∧ w838525 s U (w733864 q s₀) L
def w344814 : Prop := ∀ g r, ∀ T ∈ w982834 g r, ∀ v₀ U s₀ L, w381577 (v918804 T) (w340883 T) v₀ U → w838525 (v873229 T v₀) U s₀ L →
  w773707 (v453658 1 v₀ s₀) (w228282.v804134 T) (mk true (w810138.v804134 (v918804 T)) U L)
def w505289 : Prop := ∀ g r (τ : w300491 g) 𝔩 (U : Submodule ℚ (w228282.w772616 g r ℚ)) L, v212767 𝔩 τ → w279396 (w810138.v804134 τ) U L → ∀ A,
  A ∈ (mk true (w810138.v804134 τ) U L).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | w155687 A} ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L,
    A = v602622 c a v S ∧ w238469 a ∧ (∃ b ∈ 𝔩, a - b ∈ w230523.w707904 (-w040329 τ)) ∧ ∀ w ∈ U, a * w ∈ U
def w802464 : Prop := ∀ g r, ∃ c : ℕ, ∀ (𝔩 𝔢 : Submodule ℚ (v460876 g ℚ)) (U : Submodule ℚ (w228282.w772616 g r ℚ)) (L : Sub r) (X q q' : ℕ)
  (v₀ : w228282.w772616 g r ℤ) (s₀ : w599178 r ℤ) (𝔥 : Lie (g + r)), w591806 𝔩 X → w591806 𝔢 X → w591806 U X → w591806 L X → 0 < q → q ≤ X → 0 < q' → q' ≤ X → (∀ i j, |v₀ i j| ≤ X) →
  (∀ i j, |s₀ i j| ≤ X) → s₀.IsSymm → (∀ A, A ∈ 𝔥 ↔ ∃ c a, ∃ v ∈ U, ∃ S ∈ L, v453658 1 (w733864 q v₀) (w733864 q' s₀) * A *
    (v453658 1 (w733864 q v₀) (w733864 q' s₀))⁻¹ = v602622 c a v S ∧ w238469 a ∧ (∃ b ∈ 𝔩, a - b ∈ 𝔢) ∧ ∀ w ∈ U, a * w ∈ U) →
  w591806 𝔥.toSubmodule ((X + 2) ^ c)
def w018871 : Prop := ∀ g (c : ℝ), 0 < c → w143928 fun M => ∀ r, ∃ e : ℕ, ∀ (T : w300491 (g + r)) k (X : ℕ), w869835 c T → w322564 M T k X →
  ∃ (𝔩 : Lie g) (q : ℕ) (v₀ : w228282.w772616 g r ℤ) (U : _), v212767 𝔩 (v918804 T) ∧ w230523.v721114 (w645496.v512875 𝔩) ((X + 2) ^ e) ∧
    w230523.v721114 (w230523.w707904 (-w040329 (v918804 T))) ((X + 2) ^ e) ∧ 0 < q ∧ q ≤ (X + 2) ^ e ∧ (∀ i j, |v₀ i j| ≤ (X + 2) ^ e) ∧
    w591806 U ((X + 2) ^ e) ∧ w381577 (v918804 T) (w340883 T) (w733864 q v₀) U

structure Ext : Prop where
  fr : w645496.Frame
  w207706 : w230523.w931733
  w142267 : w230523.w456837
  w222759 : w819929 ∧ w867821 ∧ w907858 ∧ w781981 ∧ w008834 ∧ w573018 ∧ w537219
  w811750 : w690693
  b : w811979 ∧ w971503 ∧ w687506 ∧ w101002 ∧ w701186 ∧ w475022
  w670872 : w378522 ∧ w445206 ∧ w183430
def w537250 : Prop := Ext → w664697
def w861625 : Prop := Ext → v508713
def w868029 : Prop := Ext → w975152 → w375444 → w502376
def w781431 : Prop := Ext → w171139
def w365941 : Prop := Ext → w362267
def w087860 : Prop := Ext → v019152 → v998734 → w524528 → w689938 → w502376 → w171139 → w362267 → w707241
def w031581 : Prop := Ext → v019152 → v998734 → w966260 → w524528 → w554999 → v441779 → w705812 → w909851 → w664697 → v508713 → v739701 → w018871
def w746711 : Prop := Ext → v019152 → v998734 → w715018 → w707241 → w171972 → w344814 → w505289 → w802464 → w018871 → w110939
def w418072 : Prop := Ext → w505289 → w460226

end w228282.w205746
