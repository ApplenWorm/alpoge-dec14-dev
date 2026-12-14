import P.M28939
import P.M65024
import P.M76950
import P.M78806
set_option autoImplicit false
noncomputable section
namespace w056784.H
open Matrix Complex w810138 w228282 Filter Topology
open MvPolynomial (aeval pderiv X rename)
open w299695 (w524132 E w731930)
open w228282.w642562 (w870640 ht w909225 w654877 w022064 w703009 w536022 w740649 v261831 w317680 v974390 v720774)
open w228282.w642562.w231710
open w228282.w642562.K (w477691 w473002 v511422 w338389)

def w558988 {σ : Type} (N : ℕ) (f : MvPolynomial σ ℚ) : Prop :=
  ∃ P : MvPolynomial σ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = 2 ^ N * f ∧ w250134.w418758 P N (4 ^ N)
section
variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]
def w287700 (N : ℕ) (x : ι → K) : Set (MvPolynomial ι ℚ) := {f | w558988 N f ∧ aeval x f = 0}
def w269440 (y v : ι → K) (f : MvPolynomial ι ℚ) : K := ∑ l, v l * aeval y (pderiv l f)
def w611102 (𝓡 : Set (MvPolynomial ι ℚ)) (c : Finset ι) (y : ι → K) : Submodule K (ι → K) where
  carrier := {v | (∀ i ∈ c, v i = 0) ∧ ∀ f ∈ 𝓡, w269440 y v f = 0}
  add_mem' a b := ⟨fun i h => by rw [Pi.add_apply, a.1 i h, b.1 i h, add_zero], fun f h => by
    rw [← add_zero (0 : K)]
    refine Eq.trans ?_ (congrArg₂ (· + ·) (a.2 f h) (b.2 f h))
    simp only [w269440, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun f _ => by simp [w269440]⟩
  smul_mem' r v a := ⟨fun i h => by rw [Pi.smul_apply, a.1 i h, smul_zero], fun f h => by
    rw [← mul_zero r, ← a.2 f h]
    simp only [w269440, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩
abbrev w059462 (N : ℕ) (x : ι → K) (c : Finset ι) : Submodule K (ι → K) := w611102 (w287700 N x) c x
structure w558391 (x : ι → K) (c b : Finset ι) (σ Z : ℕ) (I : Finset ι) (p : ι → MvPolynomial (Option I) ℤ) : Prop where
  ind : w250134.Indep (fun i : I => x i) Z
  sz : ∀ j, w250134.w418758 (p j) σ (2 ^ σ)
  root : ∀ j, aeval (fun o : Option I => o.elim (x j) fun i => x i) (p j) = 0 ∧
    aeval (fun o : Option I => o.elim (x j) fun i => x i) (pderiv none (p j)) ≠ 0
  bas : ∀ i : I, p i = X none - X (some i)
  flag : ∀ j (i : I), (j ∈ c ∧ i.1 ∉ c) ∨ (j ∈ b ∧ i.1 ∉ b) → pderiv (some i) (p j) = 0
end
section
variable {ι : Type} [Fintype ι] {k : w870640}
def v337716 (x : ι → k) : ι → ℂ := fun i => x i
def w710924 (N : ℕ) (x : ι → k) (c : Finset ι) (v : ι → k) : Prop := ∃ y : ℂ → ι → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = v337716 x ∧
  HasDerivAt y (v337716 v) 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i ∈ c, y s i = x i) ∧ ∀ f ∈ w287700 N x, aeval (y s) f = 0
def w167650 (N : ℕ) (x : ι → k) (c : Finset ι) : Prop := (∀ v ∈ w059462 N x c, w710924 N x c v) ∧ ∃ 𝓕 : Filter (ι → ℂ),
  pure (v337716 x) ≤ 𝓕 ∧ 𝓕 ≤ 𝓝 (v337716 x) ∧ (∀ᶠ y in 𝓕, (∀ f ∈ w287700 N x, aeval y f = 0) ∧
    Module.finrank k (w059462 N x c) ≤ Module.finrank ℂ (w611102 (w287700 N x) c y)) ∧
  ∀ f : MvPolynomial ι ℚ, (∀ᶠ y in 𝓕, aeval y f = 0) → ∀ᶠ y in 𝓕, ∀ v ∈ w611102 (w287700 N x) c y, w269440 y v f = 0
variable [NumberField k]
def v840495 (x : ι → k) (c : Finset ι) : ℝ := ∑ i ∈ c, w877789 (x i)
def w146287 (N : ℕ) (x : ι → k) (c : Finset ι) (w757149 : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop :=
  ∀ (ν τ : Type) [Fintype ν] [Fintype τ] (ρ a n : ℕ) (m : ν → ι) (d : Fin ρ → ι → k) (w553964 : ν → Bool) (t : τ → k) (y y' : k),
    0 < a → ρ = Module.finrank k (w059462 N x c) → (∀ i, d i ∈ w059462 N x c) → y' ≠ 0 →
    (∀ v : AbsoluteValue k ℝ, ∃ Q : Set ν, (∀ j ∈ Q, w553964 j = true → x (m j) ≠ 0 ∧ ∀ O : ValuationSubring ℂ,
        (∀ p : k, (p : ℂ) ∈ O ↔ v p ≤ 1) → ¬ w757149 O → v (x (m j)) = 1) ∧ ∀ E R, w650785 v E → (∀ z, v (t z) ≤ E) → 0 ≤ R →
        w988684 v (w641249 w553964 (x ∘ m) fun i j => d i (m j)) (w895879 v w553964 (x ∘ m)) Q R → v y ≤ E ^ n * R ^ a ∧ v y' ≤ E ^ n * R ^ a) →
      w877789 (y / y') ≤ a * Y + n * (ht t + 1)
structure w161820 (N : ℕ) (x : ι → k) (c : Finset ι) (w757149 : ValuationSubring ℂ → Prop) (Y : ℝ) : Prop where
  w347583 : w167650 N x c
  fr : w146287 N x c w757149 Y
  zero : w059462 N x c = ⊥ → ht x ≤ w731930 5 N * Y
end
structure w451435 (G : ℕ → ℕ) : Prop where
  mono : Monotone G
  w731930 : ∀ X, w731930 9 X ≤ G X
def w776904 (G : ℕ → ℕ) : Prop := ∀ (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (Z : ℕ), w524132 Z → Fintype.card (σ ⊕ ν) ≤ Z → (∀ i, w250134.w418758 (ρ i) Z (2 ^ Z)) →
  ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), w477691 ρ x v → w250134.Indep (x ∘ .inl) (G Z) →
    ∀ (a : NumberField.InfinitePlace F → σ → (σ ⊕ ν) × Fin 3) (b : NumberField.FinitePlace F → σ → (σ ⊕ ν) × Fin 3),
      (∀ w, v511422 x v (a w) ≠ 0) → (∀ w, v511422 x v (b w) ≠ 0) →
      w473002 (v511422 x v) (fun I s => w338389 (x (I s).1) (I s).2) a b ≤ (∑ l, Height.logHeight₁ (x l)) / Z + Module.finrank ℚ F *
        (G Z * (Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + Module.finrank ℚ F))

def w716885 : Prop := ∀ (σ : Type) (a b : ℕ) (f f' : MvPolynomial σ ℚ), (w558988 a f → a ≤ b → w558988 b f) ∧
  (w558988 a f → w558988 b f' → w558988 (a + b) (f * f')) ∧ (w558988 a f → w558988 a f' → w558988 (a + 1) (f + f') ∧ w558988 (a + 1) (f - f')) ∧
  (∀ i, w558988 1 (X i : MvPolynomial σ ℚ) ∧ (w558988 a f → w558988 (2 * a) (pderiv i f))) ∧
  (∀ n : ℤ, n.natAbs ≤ a → w558988 a (n : MvPolynomial σ ℚ)) ∧ w558988 1 (MvPolynomial.C 2⁻¹ : MvPolynomial σ ℚ) ∧
  (∀ (τ : Type) (e : σ → τ), w558988 a f → w558988 a (rename e f)) ∧
  (∀ (κ : Type) (t : Finset κ) (F : κ → MvPolynomial σ ℚ), (∀ i ∈ t, w558988 a (F i)) → w558988 (a + t.card) (∑ i ∈ t, F i) ∧
    w558988 (a * t.card) (∏ i ∈ t, F i)) ∧
  ∀ P : MvPolynomial σ ℤ, w250134.w418758 P a (2 ^ a) → w558988 a (MvPolynomial.map (Int.castRingHom ℚ) P)
def w334640 : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (k : w870640) (x : ι → k) (x' : ι' → k) (c : Finset ι) (c' : Finset ι')
  (N N' : ℕ), (∀ v, w710924 N x c v → v ∈ w059462 N x c) ∧
  (∀ (κ : Type) [Fintype κ] (m : κ → ι) (n : κ → ℤ), ∑ i, (n i).natAbs < N → (∀ i, x (m i) ≠ 0) → ∏ i, x (m i) ^ n i = 1 →
    ∀ v ∈ w059462 N x c, ∑ i, n i * ((x (m i))⁻¹ * v (m i)) = 0) ∧
  ∀ e : ι → ι', x' ∘ e = x → (∀ i ∈ c, e i ∈ c') → N ≤ N' → (∀ v ∈ w059462 N' x' c', v ∘ e ∈ w059462 N x c) ∧
    (∀ v, w710924 N' x' c' v → w710924 N x c (v ∘ e)) ∧ ∀ e' : ι → ι', x' ∘ e' ∈ w059462 N x c → 2 * N + 1 + Fintype.card ι ≤ N' →
      ∀ v ∈ w059462 N' x' c', v ∘ e = 0 → v ∘ e' ∈ w059462 N x c
def w355539 : Prop := ∀ (ι K : Type) [Fintype ι] [Field K] [CharZero K] (x : ι → K) (c b : Finset ι) (f : ℕ → ℕ) (s : ℕ),
  w524132 s → c ⊆ b → (∀ n, w731930 3 n ≤ f n) → ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, w558391 x c b (w731930 1 (f^[i] s)) (f^[i + 1] s) I p
def w250492 : Prop := ∀ (ι : Type) [Fintype ι] (k : w870640) (x : ι → k) c b (σ Z : ℕ) I p, w524132 σ → Fintype.card ι ≤ σ →
  w731930 6 σ ≤ Z → w558391 x c b σ Z I p → ∃ η : (I → ℂ) → ι → ℂ, AnalyticAt ℂ η (fun i => x i) ∧ η (fun i => x i) = v337716 x ∧
    ∀ᶠ t in 𝓝 fun i : I => (x i : ℂ), (∀ i : I, η t i = t i) ∧ ∀ f ∈ w287700 σ x, aeval (η t) f = 0
def w448447 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (k : w870640) (x : ι → k) c b (σ Z : ℕ) I p, w524132 σ →
  Fintype.card ι ≤ σ → w731930 6 σ ≤ Z → w558391 x c b σ Z I p → w167650 σ x c ∧ Module.finrank k (w059462 σ x c) = (I \ c).card ∧
    (∀ v ∈ w059462 σ x ∅, (∀ i ∈ I, v i = 0) → v = 0) ∧ ∀ a ∈ I, ∃ v ∈ w059462 σ x ∅, (∀ i ∈ I, v i = if i = a then 1 else 0) ∧
      (a ∉ c → ∀ i ∈ c, v i = 0) ∧ (a ∉ b → ∀ i ∈ b, v i = 0)
def w462379 : Prop := ∀ (ι : Type) [Fintype ι] (k : w870640) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p, w524132 σ →
  Fintype.card ι ≤ σ → w558391 x c b σ Z I p → ht x ≤ w731930 4 σ * (v840495 x I + 1)
def w667959 : Prop := ∀ G, w451435 G → w776904 G → ∀ (ι : Type) [Fintype ι] (k : w870640) [NumberField k] (x : ι → k) c b (σ Z : ℕ) I p w757149
  (t : ℝ), w524132 σ → 2 * Fintype.card ι ≤ σ → σ ≤ Z → w558391 x c b σ (G Z) I p → w654877 k w757149 t →
    w146287 σ x c w757149 (2 * ht x / Z + G Z * (w909225 k + Module.finrank ℚ k) + t + 2 * v840495 x c + σ)
def w772303 : Prop := ∀ G, w451435 G → w776904 G → ∀ (ι : Type) [Fintype ι] (k : w870640) [NumberField k] (x : ι → k) (c b : Finset ι)
  (s n K : ℕ) w757149 (t h : ℝ), w524132 s → Fintype.card ι ≤ n → n ≤ s → c ⊆ b → w654877 k w757149 t → v840495 x b ≤ h + v840495 x c →
  (∀ v ∈ w059462 s x c, (∀ i ∈ b, v i = 0) → v = 0) →
  (∀ σ (Y : ℝ), s ≤ σ → v840495 x c + (w909225 k + t + Module.finrank ℚ k) ≤ Y → w161820 σ x c w757149 Y → h ≤ G^[K] σ * Y) →
    h ≤ G^[(K + 7) * (2 ^ n + 1)] s * (v840495 x c + (w909225 k + t + Module.finrank ℚ k))
def w663842 : Prop := ∀ (ι ι' ν : Type) [Fintype ι] [Fintype ι'] [Fintype ν] (k : w870640) (x : ι → k) (x' : ι' → k) (c : Finset ι)
  (c' : Finset ι') (N N' : ℕ) (e e' : ι → ι') (m : ν → ι') (𝒟 : ν → MvPolynomial ν ℚ), w167650 N' x' c' → x' ∘ e = x →
  (∀ i ∈ c, e i ∈ c') → x' ∘ e' ∈ w059462 N x c → 2 * N + 2 + Fintype.card ι ≤ N' → (∀ v ∈ w059462 N' x' c', v ∘ e = 0 → v = 0) →
  Module.finrank k (w059462 N x c) ≤ Module.finrank k (w059462 N' x' c') →
  (∀ j, (m j ∈ c' ∧ 𝒟 j = 0) ∨ ∃ i, m j = e i ∧ w558988 N (𝒟 j) ∧ x' (e' i) = aeval (x' ∘ m) (𝒟 j)) →
  ∀ z : ℂ → ν → ℂ, z 0 = v337716 (x' ∘ m) → (∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt z (fun j => aeval (z s) (𝒟 j)) s) →
    ∀ f ∈ w287700 N (x' ∘ m), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (z s) f = 0
def w721792 : Prop := ∀ (σ k : Type) [Fintype σ] [Field k] [CharZero k] (v : AbsoluteValue k ℝ) (E : ℝ) (N : ℕ) (x : σ → k) f,
  w524132 N → Fintype.card σ ≤ N → w558988 N f → w650785 v E → v 2⁻¹ ≤ E → (∀ i, v (x i) ≤ E) → v (aeval x f) ≤ E ^ w731930 3 N
def w485410 : Prop := ∀ (F : Type) [Field F] (S : Set F) (ρ a : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (Ω : α → Fin ρ → F) (l : β → Fin ρ → F), (Matrix.of Ω).rank = a → (Matrix.of (Sum.elim Ω l)).rank = ρ → 0 < ρ →
  (∀ I I' : Fin ρ → α ⊕ β, (∀ j, ((I j).isLeft = true ↔ (j : ℕ) < a) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < a)) →
    (Matrix.of fun j => Sum.elim Ω l (I j)).det / (Matrix.of fun j => Sum.elim Ω l (I' j)).det ∈ S) →
  (∃ x : Fin ρ → F, x ≠ 0 ∧ (∀ b, Ω b ⬝ᵥ x = 0) ∧ ∀ b, l b ⬝ᵥ x ∈ S) ∨ ∃ (Y : Matrix (Fin ρ) (Fin ρ) F) (I : Fin ρ → α),
    Matrix.of (fun j => Ω (I j)) * Y = 1 ∧ ∀ b j, (Matrix.of Ω * Y) b j ∈ S

def w445875 : Prop := ∀ g M R, 4 ∣ M → 0 < M → w524132 R → g ≤ R → M ≤ R → ∀ (Z : Set (w529675 g M)) (c₀ : w529675 g M),
  ∃ (𝒟 : w529675 g M → w529675 g M → w529675 g M → w785210 g M) (W : w529675 g M → w785210 g M), (∀ c, w558988 (w731930 5 R) (W c) ∧ ∀ a b, w558988 (w731930 5 R) (𝒟 c a b)) ∧
    ∀ τ ∈ w499241 g, {c | w814753 M τ c = 0} = Z → c₀ ∉ Z → w632181 τ c₀ 𝒟 W
def w808888 : Prop := ∀ g M R, 4 ∣ M → 0 < M → w524132 R → g ≤ R → M ≤ R → ∀ τ ∈ w499241 g, ∀ (k : w870640) (c₀ c₁ : w529675 g M)
  (z : Fin g → ℂ) (u x : w529675 g M → k) (v : AbsoluteValue k ℝ) (E : ℝ), w642562.w882505 M ∈ k → w814753 M τ c₀ ≠ 0 → w317680 M τ c₁ z ≠ 0 →
  w650785 v E → v 2⁻¹ ≤ E → (∀ c, (u c : ℂ) = v455516 M c₀ τ c ∧ (x c : ℂ) = w317680 M τ c z / w317680 M τ c₁ z ∧ v (x c) ≤ 1 ∧
    v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) → ∃ A : w529675 g M → w529675 g M → k, (∀ b c, v (A b c) ≤ E ^ w731930 5 R) ∧
      ∀ w b, v974390 M τ c₀ 0 w b = ∑ c, (A b c : ℂ) * v974390 M τ c₁ z w c
def w067418 : Prop := ∀ g M, v080436 7 g M → ∀ r R, w863139 g r M R → ∀ T ∈ w982834 g r, ∀ (c₀ : w570889 r → w529675 g M) (k : w870640)
  (x v : Option (w247873 g r M) → k) (c : Finset (Option (w247873 g r M))), (∀ o, w228282.co M T (o, c₀ o) ≠ 0) → (x none : ℂ) = w642562.w882505 M →
  (∀ p, (x (some p) : ℂ) = w228282.co M T p / w228282.co M T (p.1, c₀ p.1)) → none ∈ c → (∀ a, some (none, a) ∈ c) →
  w710924 (E 10 R) x c v → ∃ Δ : w300491 (g + r), Δ.IsSymm ∧ v918804 Δ = 0 ∧
    ∀ p, (v (some p) : ℂ) = v974390 M (v918804 T) (c₀ p.1) (w226452 T p.1) (w226452 Δ p.1) p.2
def w165809 : Prop := ∀ r R (𝔲 : w228282.Sub r) (s : Finset (w642562.w892880 r)), w524132 R → r ≤ R → w591806 𝔲 R →
  Function.Bijective (fun (S : 𝔲) (m : s) => w642562.w693447 S.1 m.1) → ∃ (n : ℤ) (e : w642562.w892880 r → w570889 r → ℤ), n ≠ 0 ∧ n.natAbs ≤ w731930 5 R ∧
    (∀ μ, w728383 𝔲 (e μ) ∧ (∀ o, (e μ o).natAbs ≤ w731930 5 R) ∧ ∀ μ' ∉ s, e μ (some μ') = if μ' = μ then n else 0) ∧
    ∀ χ, w728383 𝔲 χ → (∀ μ ∉ s, χ (some μ) = 0) → χ = 0
def w238945 : Prop := ∀ g r M (𝔲 : w228282.Sub r) (D : v974137 g r M 𝔲) R, w524132 R → w323743 D R → ∀ μ (𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ))
  (c₀ : w570889 r → w529675 g M), w294455 R 𝒢 → ∃ e : Fin D.n → w570889 r → ℤ, (∀ i, w728383 𝔲 (e i) ∧ ∀ o, (e i o).natAbs ≤ R) ∧
    ∀ a : Fin μ → ℂ, ∀ T ∈ v996760 (w982834 g r) D.θ 𝒢 a, (∀ o, w228282.co M T (o, c₀ o) ≠ 0) → ∀ (Δ : w300491 (g + r)) (S : w300491 r),
      Δ.IsSymm → v918804 Δ = 0 → S.IsSymm → w740649 𝔲 (v996760 (w982834 g r) D.θ 𝒢 a) T →
      (∀ f ∈ w287700 (w731930 2 R) (Sum.elim a (w902116 c₀ e T)), ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (w902116 c₀ e (w754461 T Δ S s))) f = 0) →
      ∀ (X : Type) (e' : X → w570889 r → ℤ), (∀ χ, w728383 𝔲 (e' χ)) → ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), w902116 c₀ e' (w754461 T Δ S s) j = w902116 c₀ e' T j
def w457733 : Prop := ∀ g M, v080436 7 g M → ∀ R, w863139 g 0 M R → ∀ τ ∈ w499241 g, ∀ (k : w870640) [NumberField k] (y : w529675 g M × w529675 g M → k),
  w642562.w882505 M ∈ k → (∀ c, (y c : ℂ) = w022064 (w814753 M τ) c) → ht y ≤ E 20 R * (w909225 k + Module.finrank ℚ k)
def w763814 : Prop := w656811 7 fun g r M 𝔲 D _ => ∀ T ∈ w982834 g r, ∀ (k : w870640) (e : w247873 g r M → ℤ), w642562.w882505 M ∈ k →
  (∀ i, w022064 (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (w642562.w693447 S) = 0) → ∏ j, w228282.co M T j ^ e j ∈ k

end w056784.H
