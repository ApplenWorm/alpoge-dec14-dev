import P.M20087
import P.M58032
import P.M15912

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex w810138 NumberField Filter Topology IsDedekindDomain
open Real (posLog)

structure w334845 where
  𝒰 : Ultrafilter ℕ
  k : ℕ → w870640
  w086941 : ∀ m, NumberField (k m)
  h : ℕ → ℝ
  pos : ∀ m, 0 < h m
  w641148 : Tendsto (fun m => (@w909225 (k m) (w086941 m) + Module.finrank ℚ (k m)) / h m) 𝒰 (𝓝 0)
abbrev w334845.G (S : w334845) := Germ (S.𝒰 : Filter ℕ) ℂ
def w334845.ht (S : w334845) (x : ∀ m, S.k m) (m : ℕ) : ℝ :=
  haveI := S.w086941 m; Height.logHeight₁ (x m) / Module.finrank ℚ (S.k m) / S.h m
def w334845.w656176 (S : w334845) (x : ∀ m, S.k m) : S.G := (fun m => (x m : ℂ) : ℕ → ℂ)
def w334845.o (S : w334845) : Set S.G := {a | ∃ x, a = S.w656176 x ∧ Tendsto (S.ht x) S.𝒰 (𝓝 0)}
def w334845.v129527 (S : w334845) : Set S.G := {a | ∃ x C, a = S.w656176 x ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ), S.ht x m ≤ C}
def w383021 : Prop := ∀ S : w334845, ∃ k₀ k₁ : Subfield S.G, ↑k₀ = S.o ∧ ↑k₁ = S.v129527 ∧ k₀ ≤ k₁ ∧
  ∀ x, IsAlgebraic k₀ (S.w656176 x) → S.w656176 x ∈ k₀
def w661951 : Prop := ∀ (S : w334845) (k₀ : Subfield S.G) (ν β : Type) [Fintype ν] [Fintype β] (κ : β → Type) [∀ b, Fintype (κ b)]
  (ρ a n : ℕ) (ξ : ν → ∀ m, S.k m) (δ : Fin ρ → Derivation k₀ S.G S.G) (w173161 : Fin ρ → ν → ∀ m, S.k m)
  (x : ∀ m b, κ b → S.k m) (e : β → ℤ) (w757149 : ℕ → ValuationSubring ℂ → Prop) (w : ℕ → ℝ), ↑k₀ ⊆ S.o →
  (∀ j, S.w656176 (ξ j) ∈ S.v129527) → Algebra.trdeg k₀ (IntermediateField.adjoin k₀ (Set.range fun j => S.w656176 (ξ j))) = ρ →
  (∀ i j, δ i (S.w656176 (ξ j)) = S.w656176 (w173161 i j)) → (∀ m, @w654877 (S.k m) (S.w086941 m) (w757149 m) (w m)) →
  Tendsto (fun m => w m / S.h m) S.𝒰 (𝓝 0) →
  (∀ᶠ m in (S.𝒰 : Filter ℕ), (∀ b, x m b ≠ 0) ∧ ∀ (v : AbsoluteValue (S.k m) ℝ) (s : ℝ), 0 ≤ s →
    (∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) → ∃ (I : Fin ρ → ν) (w553964 : Fin ρ → Bool),
      (Matrix.of fun i j => w173161 i (I j) m).det ≠ 0 ∧ (∀ j, w553964 j = true → ξ (I j) m ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : S.k m, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ w757149 m O → v (ξ (I j) m) = 1) ∧
      ∑ b, e b * Real.log (⨆ i, v (x m b i)) ≤ a * (Real.log (v (Matrix.of fun i j => w173161 i (I j) m).det) -
        ∑ j, if w553964 j then Real.log (v (ξ (I j) m)) else 2 * posLog (v (ξ (I j) m))) + n * s) →
  ∀ ε > 0, ∀ᶠ m in (S.𝒰 : Filter ℕ), ∑ b, e b * w958879 (fun i => (x m b i : ℂ)) ≤ ε * S.h m
def w513712 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (ν : Type) [Fintype ν] (ξ w173161 : ℕ → ν → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (c : Set ν) (𝓔 : Finset (MvPolynomial ν ℤ)),
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => w173161 m j : ℕ → ℂ)) → (∀ j ∈ c, ∀ m, w173161 m j = 0) →
  (∀ f ∈ 𝓔, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 ∧
    x 0 = ξ m ∧ HasDerivAt x (w173161 m) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ j ∈ c, x s j = ξ m j) ∧ ∀ f ∈ 𝓔, MvPolynomial.aeval (x s) f = 0
def w499508 : Prop := ∀ (𝒰 : Ultrafilter ℕ) (K : Subfield ℂ) (ν : Type) [Fintype ν] (ξ : ℕ → ν → ℂ) (𝒟 : ν → MvPolynomial ν K)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (𝒢 : Set (MvPolynomial ν K)),
  (∀ a ∈ K, δ (fun _ => a : ℕ → ℂ) = 0) →
  (∀ j, δ (fun m => ξ m j : ℕ → ℂ) = (fun m => MvPolynomial.aeval (ξ m) (𝒟 j) : ℕ → ℂ)) →
  (∀ f ∈ 𝒢, ∀ m, MvPolynomial.aeval (ξ m) f = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∀ x : ℂ → ν → ℂ, AnalyticAt ℂ x 0 → x 0 = ξ m →
    (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt x (fun j => MvPolynomial.aeval (x s) (𝒟 j)) s) →
      ∀ f ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.aeval (x s) f = 0

variable {g : ℕ}
def w317680 (M : ℕ) (τ : w300491 g) (c : w529675 g M) (z : Fin g → ℂ) : ℂ := w151571 τ (fun i => ((c i : ℕ) : ℚ) / M) z
def v974390 (M : ℕ) (τ : w300491 g) (c₁ : w529675 g M) (z v : Fin g → ℂ) (c : w529675 g M) : ℂ :=
  deriv (fun s : ℂ => w317680 M τ c (z + s • v) / w317680 M τ c₁ (z + s • v)) 0
def v720774 (M : ℕ) (τ : w300491 g) (c : w529675 g M) (z v : Fin g → ℂ) : ℂ := deriv (logDeriv fun s : ℂ => w317680 M τ c (z + s • v)) 0
def w957165 (M : ℕ) (τ : w300491 g) (c₀ : w529675 g M) (p q : w529675 g M → ℂ) : Option (Fin 4 × w529675 g M) → ℂ :=
  fun o => o.elim (w882505 M) fun i => ![v455516 M c₀ τ, fun c => (v455516 M c₀ τ c)⁻¹, p, q] i.1 i.2
def w760297 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ a b c c' : w529675 g M, (∀ i, 2 ∣ (a i : ℕ) + b i + c i + c' i) →
  ∃ (n : (w613553 g → Fin 2) → ℕ) (p : (w613553 g → Fin 2) → Fin 4 → w529675 g M), ∀ τ ∈ w499241 g, ∀ z w,
    2 ^ g * (w317680 M τ a (z + w) * w317680 M τ b (z - w) * w814753 M τ c * w814753 M τ c') = ∑ η, w882505 M ^ n η *
      (w317680 M τ (p η 0) z * w317680 M τ (p η 1) z * w317680 M τ (p η 2) w * w317680 M τ (p η 3) w)
def w078078 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∀ (Z : Set (w529675 g M)) (c₀ c₁ : w529675 g M),
  ∃ (𝒟 : w529675 g M → w529675 g M → MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ) (W : MvPolynomial (Option (Fin 4 × w529675 g M)) ℚ),
    ∀ τ ∈ w499241 g, {c | w814753 M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, w317680 M τ c₁ z ≠ 0 →
      (∀ c, v974390 M τ c₁ z v c = ∑ b, MvPolynomial.aeval (w957165 M τ c₀ 0 fun e => w317680 M τ e z / w317680 M τ c₁ z) (𝒟 c b) *
        v974390 M τ c₀ 0 v b) ∧ v720774 M τ c₁ z v - v720774 M τ c₀ 0 v =
        MvPolynomial.aeval (w957165 M τ c₀ (v974390 M τ c₀ 0 v) fun e => w317680 M τ e z / w317680 M τ c₁ z) W
def w564309 : Prop := ∀ g (M : ℕ), 4 ∣ M → 0 < M → ∃ n : ℕ, ∀ τ ∈ w499241 g, ∀ (k : w870640) (c₀ c₁ : w529675 g M) (z : Fin g → ℂ)
  (u x : w529675 g M → k) (v : AbsoluteValue k ℝ) (κ : ℝ), w882505 M ∈ k → w814753 M τ c₀ ≠ 0 → w317680 M τ c₁ z ≠ 0 →
  (∀ c, (u c : ℂ) = v455516 M c₀ τ c ∧ (x c : ℂ) = w317680 M τ c z / w317680 M τ c₁ z ∧ v (x c) ≤ 1) → 0 ≤ κ →
  (∀ p q, v (p + q) ≤ Real.exp κ * max (v p) (v q)) → ∃ A : Matrix (w529675 g M) (w529675 g M) k,
    (∀ b c, v (A b c) ≤ Real.exp (n * (κ + posLog (v 2⁻¹) + ∑ e, (posLog (v (u e)) + posLog (v (u e)⁻¹))))) ∧
    ∀ w b, v974390 M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * v974390 M τ c₁ z w c
def w856818 : Prop := ∀ g, w143928 fun M => ∀ r (𝒰 : Ultrafilter ℕ) (T : ℕ → w300491 (g + r)) (w173161 : ℕ → w247873 g r M × w247873 g r M → ℂ)
  (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)), (∀ m, T m ∈ w982834 g r) →
  (∀ j, δ (fun m => w022064 (w228282.co M (T m)) j : ℕ → ℂ) = (fun m => w173161 m j : ℕ → ℂ)) →
  (∀ c c' m, w173161 m ((none, c), (none, c')) = 0) → ∀ᶠ m in (𝒰 : Filter ℕ), ∃ Δ : w300491 (g + r), Δ.IsSymm ∧ v918804 Δ = 0 ∧
    ∀ j, w228282.co M (T m) j.2 ≠ 0 → HasDerivAt (fun s : ℂ => w022064 (w228282.co M (T m + s • Δ)) j) (w173161 m j) 0
def w315270 : Prop := w820043 fun g r M 𝔲 D => (∀ T ∈ w982834 g r, ∀ (k : w870640) (e : w247873 g r M → ℤ), w882505 M ∈ k →
    (∀ i, w022064 (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (w693447 S) = 0) →
      ∏ j, w228282.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ w982834 g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (w693447 S) = 0
def w590347 : Prop := ∀ (F : Type) [Field F] (k₀ : Subfield F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ k₀) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ k₀) ∨ ∃ (X : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * X = 1 ∧ ∀ b j, (Matrix.of Ω * X) b j ∈ k₀
def w794211 (N : ℕ) (τ : w300491 g) (z : Fin g → ℂ) (I : Option (Fin g) → w529675 g N) : ℂ :=
  (Matrix.of fun i j : Option (Fin g) => j.elim (w317680 N τ (I i) z) fun l =>
    deriv (fun s : ℂ => w317680 N τ (I i) (z + s • Pi.single l 1)) 0).det
def w784479 : Prop := ∀ g, ∃ N : ℕ, 0 < N ∧ 8 ∣ N ∧ (∀ τ ∈ w499241 g, ∀ z, w794211 N τ z ≠ 0) ∧
  (∀ M, 0 < M → N ∣ M → ∃ c : ℝ, ∀ τ ∈ w499241 g, ∀ l : w613553 g → ℤ, w851393 (w814753 M τ) → w851393 (w794211 N τ (w443008 τ fun i => l i / M)) →
    (g + 2) * w958879 (w814753 M τ) ≤ w958879 (w794211 N τ (w443008 τ fun i => l i / M)) + c) ∧
  ∀ (M k r : ℕ) (𝒮 : Finset (MvPolynomial (Fin r × w529675 g N) ℂ)), ∀ τ ∈ w499241 g, 0 < M → N * k.factorial ∣ M →
    ∑ H ∈ 𝒮, H.totalDegree ≤ k → (∀ H ∈ 𝒮, (∃ d : Fin r → ℕ, H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) ∧
      ∃ p : Fin r → w613553 g → ℝ, MvPolynomial.eval (fun v => w972207 N τ (p v.1) v.2) H ≠ 0) →
    ∃ l : Fin r → w613553 g → ℤ, ∀ H ∈ 𝒮, MvPolynomial.eval (fun v => w972207 N τ (fun i => l v.1 i / M) v.2) H ≠ 0
def w058315 : Prop := v019152 → w966260 → w383021 → w661951 → w856818 → w784479 → w092648
def w298588 : Prop := v019152 → w092648 → w383021 → w661951 → w499508 → w078078 → w564309 → w856818 → w315270 → w590347 → w008834 → w248964

end w228282.w642562
