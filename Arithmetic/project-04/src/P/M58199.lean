import P.M33801

set_option autoImplicit false
noncomputable section
namespace w957154.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
abbrev v298013 := ℂ ≃+* ℂ
instance : MeasurableSpace v298013 := .comap (fun τ a => τ a) (inferInstance : MeasurableSpace (ℂ → ℂ))
abbrev v921748 (ι : Type) := MvPolynomial ι ℂ
def ht {κ : Type} [Fintype κ] (P : Measure v298013) (H : Submodule ℤ ℂ → ℝ) (x : κ → ℂ) : ℝ :=
  H (.span ℤ (Set.range x)) + ∫ τ : v298013, Real.log ‖τ ∘ x‖ ∂P
structure w289605 where
  P : Measure v298013
  w987722 : IsProbabilityMeasure P
  H : Submodule ℤ ℂ → ℝ
  int : ∀ a, Integrable (fun τ : v298013 => Real.log ‖τ a‖) P
  mono : ∀ M N, M ≠ ⊥ → N.FG → M ≤ N → H M ≤ H N
  mul : ∀ M N, M ≠ ⊥ → N ≠ ⊥ → M.FG → N.FG → H (M * N) = H M + H N
  pf : ∀ a ≠ 0, ht P H ![a] = 0
abbrev w289605.h (A : w289605) {κ : Type} [Fintype κ] (x : κ → ℂ) : ℝ := ht A.P A.H x
def w289605.w496948 (A : w289605) : Prop := ∀ (c : Finset ℂ) (B : ℝ), {a ∈ Subfield.closure (c : Set ℂ) | A.h ![1, a] ≤ B}.Finite
structure w574571 extends w289605 where
  w831843 : tow289605.w496948

section w395860
variable {ι κ κ' : Type}
def w142202 (p : Ideal (v921748 ι)) : Set (ι → ℂ) := {x | p ≤ w955610.w001567 ℂ x}
def ev (s : κ → v921748 ι) (x : ι → ℂ) : κ → ℂ := fun k => eval x (s k)
def w731930 (τ : v298013) (s : κ → v921748 ι) : κ → v921748 ι := fun k => map (τ : ℂ →+* ℂ) (s k)
def w317241 (τ : v298013) (p : Ideal (v921748 ι)) : Ideal (v921748 ι) := p.map (MvPolynomial.map (τ : ℂ →+* ℂ) : v921748 ι →+* v921748 ι)
def gen (p : Ideal (v921748 ι)) : Filter (ι → ℂ) := ⨅ g ∉ p, 𝓟 {x ∈ w142202 p | eval x g ≠ 0}
def v973332 (p : Ideal (v921748 ι)) (r : ℕ) : Prop := p.IsPrime ∧ Algebra.trdeg ℂ (v921748 ι ⧸ p) = r
abbrev w508236 (p : Ideal (v921748 ι)) := Submodule ℂ (v921748 ι ⧸ p)
def v657442 (p : Ideal (v921748 ι)) (s : κ → v921748 ι) : w508236 p := .span ℂ (Set.range fun k => Ideal.Quotient.mk p (s k))
def Sub {p : Ideal (v921748 ι)} (B L : w508236 p) : Prop := ∃ (g : v921748 ι ⧸ p) (N : w508236 p), g ≠ 0 ∧ N ≠ ⊥ ∧ N.FG ∧ .span ℂ {g} * B * N ≤ L * N
def w255389 (ι : Type) : Option ι → v921748 ι := fun o => o.elim 1 X
def w524132 (p : Ideal (v921748 ι)) (s : κ → v921748 ι) : Prop := ∃ m, Sub (v657442 p (w255389 ι)) (v657442 p s ^ (m + 1))
def w748890 {p : Ideal (v921748 ι)} (L : w508236 p) (r δ : ℕ) : Prop := 0 < δ ∧ ∃ b₀ : w508236 p, b₀.FG ∧ ∀ b : w508236 p, b.FG → b₀ ≤ b →
  Tendsto (fun e : ℕ => (Module.finrank ℂ ↥(L ^ e * b) : ℝ) * r.factorial / e ^ r) atTop (𝓝 δ)
def v795964 {r : ℕ} (p : Ideal (v921748 ι)) (q : Fin (r + 1) → v921748 ι) (t : Fin r → ℂ) : Set (ι → ℂ) :=
  {z ∈ w142202 p | ev q z 0 ≠ 0 ∧ ∀ i, ev q z i.succ = t i * ev q z 0}
def w583508 {r : ℕ} (ν : Measure (Fin r → ℂ)) (c : ℝ) : Prop := IsProbabilityMeasure ν ∧ ν ≪ volume ∧
  (∀ θ : Fin r → ℂ, (∀ i, ‖θ i‖ = 1) → ν.map (θ * ·) = ν) ∧ ∫⁻ t, .ofReal (∑ i, |Real.log ‖t i‖|) ∂ν ≤ .ofReal c ∧ 0 ≤ c
def w995071 {r : ℕ} (p : Ideal (v921748 ι)) (q : Fin (r + 1) → v921748 ι) (ν : Measure (Fin r → ℂ)) (δ : ℕ) (m : Measure (ι → ℂ)) : Prop :=
  IsProbabilityMeasure m ∧ ∀ S, MeasurableSet S → δ * m S = ∫⁻ t, (S ∩ v795964 p q t).encard ∂ν
structure w043594 (ι : Type) where
  n : ℕ
  a : Fin n → v921748 ι
  b : Fin n → v921748 ι
  t : NNReal
def w043594.at (ψ : w043594 ι) (τ : v298013) (z : ι → ℂ) : ℝ := Real.log (max ‖ev (w731930 τ ψ.a) z‖ ‖ev (w731930 τ ψ.b) z‖) -
  Real.log (max (Real.exp (-ψ.t) * ‖ev (w731930 τ ψ.a) z‖) ‖ev (w731930 τ ψ.b) z‖)
def w654877 (χ : v298013 → ℝ) : Prop := Measurable χ ∧ ∃ C, ∀ τ, |χ τ| ≤ C
abbrev w630910 (ι : Type) := v298013 → Measure (ι → ℂ)
variable (A : w574571)
def w630910.v364617 (p : Ideal (v921748 ι)) (m : w630910 ι) : Prop := (∀ᵐ τ ∂A.P, IsProbabilityMeasure (m τ) ∧ m τ (w142202 (w317241 τ p))ᶜ = 0) ∧
  (∀ ψ : w043594 ι, AEMeasurable (fun τ => ∫ z, ψ.at τ z ∂m τ) A.P) ∧ ∀ g ∉ p, ∀ᵐ τ ∂A.P, m τ {z | eval z (map (τ : ℂ →+* ℂ) g) = 0} = 0
def w938749 (m : w630910 ι) (χ : v298013 → ℝ) (ψ : w043594 ι) (y : ι → ℂ) : ℝ := ∫ τ, χ τ * (ψ.at τ (τ ∘ y) - ∫ z, ψ.at τ z ∂m τ) ∂A.P
def w448512 [Fintype κ] (p : Ideal (v921748 ι)) (s : κ → v921748 ι) (η : ℝ) (m : w630910 ι) : Prop := m.v364617 A p ∧
  ∀ n (χ : Fin n → v298013 → ℝ) (ψ : Fin n → w043594 ι), (∀ i, w654877 (χ i)) → ∀ δ > 0, ∃ᶠ y in gen p, A.h (ev s y) - η - δ ≤ ∑ i, w938749 A m (χ i) (ψ i) y
def w085283 (p : Ideal (v921748 ι)) (𝓕 : Filter (ι → ℂ)) (μ : w630910 ι) : Prop := μ.v364617 A p ∧ ∀ χ ψ, w654877 χ → Tendsto (w938749 A μ χ ψ) 𝓕 (𝓝 0)
end w395860

structure w915899 (d : ℕ) where
  κ : Type
  [fin : Fintype κ]
  J : Ideal (v921748 κ)
  F : κ → v921748 κ
  hom : ∀ k, (F k).IsHomogeneous d
  cone : ∀ x ∈ w142202 J, ∀ c : ℂ, c • x ∈ w142202 J
  maps : Set.MapsTo (ev F) (w142202 J) (w142202 J)
  nz : ∀ x ∈ w142202 J, ev F x = 0 → x = 0
attribute [instance] w915899.fin
section dyn
variable {ι I : Type} [Fintype I] {d : ℕ} (A : w574571)
def v674267 (C : w915899 d) (x : C.κ → ℂ) : ℝ := limUnder atTop fun l => A.h ((ev C.F)^[l] x) / d ^ l
def w779923 {κ : Type} [Fintype κ] (F : κ → v921748 κ) (d : ℕ) (z : κ → ℂ) : ℝ := limUnder atTop fun l => Real.log ‖(ev F)^[l] z‖ / d ^ l
def w915899.v930451 (C : w915899 d) (x : C.κ → ℂ) : Prop := ∃ a b, a < b ∧ ∃ c : ℂ, (ev C.F)^[b] x = c • (ev C.F)^[a] x
variable (p : Ideal (v921748 ι)) (C : I → w915899 d) (s : ∀ i, (C i).κ → v921748 ι)
def w662836 : Prop := 2 ≤ d ∧ ∀ i, Set.MapsTo (ev (s i)) (w142202 p) (w142202 (C i).J) ∧ ∃ k, s i k ∉ p
def w942729 : Filter (ι → ℂ) := gen p ⊓ ⨅ i, comap (fun x => v674267 A (C i) (ev (s i) x)) (𝓝 0)
def w401430 (l : ℕ) : (∀ i, (C i).κ) → v921748 ι := fun k => ∏ i, bind₁ (s i) ((bind₁ (C i).F)^[l] (X (k i)))
def w878729 [Fintype ι] (τ : v298013) {r : ℕ} (ν : Measure (Fin r → ℂ)) (δ : ℕ) (μ : Measure (ι → ℂ)) : Prop :=
  (∀ g ∉ w317241 τ p, μ {z | eval z g = 0} = 0) ∧ ∀ (D : Set (Fin r → ℂ)) (γ : (Fin r → ℂ) → ι → ℂ) L, IsCompact D → LipschitzOnWith L γ D →
    (∀ z ∈ D, γ z ∈ w142202 (w317241 τ p) ∧ ∀ i, ev (w731930 τ (s i)) (γ z) ≠ 0) → ∃ (q : ℕ → Fin (r + 1) → v921748 ι) (m : ℕ → Measure (ι → ℂ)),
      (∀ l, w995071 (w317241 τ p) (q l) ν (d ^ (l * r) * δ) (m l) ∧ w524132 (w317241 τ p) (q l) ∧ ∃ c : ℝ, ∀ z ∈ w142202 (w317241 τ p),
        ‖ev (w731930 τ (w401430 C s l)) z‖ ≤ c * ‖ev (q l) z‖ ∧ ‖ev (q l) z‖ ≤ c * ‖ev (w731930 τ (w401430 C s l)) z‖) ∧
      (∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))) ∧
      TendstoUniformlyOn (fun l z => Real.log ‖ev (q l) (γ z)‖ / d ^ l) (fun z => ∑ i, w779923 (w731930 τ (C i).F) d (ev (w731930 τ (s i)) (γ z))) atTop D
def v721114 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (y : ∀ i, (C i).κ → Ω) : Prop :=
  w662836 (w955610.w001567 ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C (fun i k => X ⟨i, k⟩) ∧
    (w942729 A (w955610.w001567 ℂ fun k : Σ i, (C i).κ => y k.1 k.2) C fun i k => X ⟨i, k⟩).NeBot
end dyn
def v642739 (S : Set ℕ) : Prop := Tendsto (fun n : ℕ => ((S ∩ Set.Iio n).ncard : ℝ) / n) atTop (𝓝 0)
def v463997 (N : ℕ) (a : ℕ → ℝ) : ℝ := (∑ n ∈ Finset.range N, a n) / N
def w833928 {ι : Type} (c : Finset ℂ) (p : Ideal (v921748 ι)) : Prop := p ≤ .span {g ∈ p | ∀ m, g.coeff m ∈ Subfield.closure (c : Set ℂ)}
def w572055 (P : ∀ (ι : Type) [Fintype ι], Ideal (v921748 ι) → ℕ → Prop) : Prop := ∀ (ι : Type) [Fintype ι] p r, v973332 p r → P ι p r

def w704916 : Prop := ∀ (B : Type) (P : v921748 B), P ≠ 0 → let μ := Measure.infinitePi fun _ : B => (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  let f := fun θ : B → ℝ => ‖eval (fun b => Complex.exp (2 * Real.pi * Complex.I * θ b)) P‖
  (∀ᵐ θ ∂μ, f θ ≠ 0) ∧ Integrable (fun θ => Real.log (f θ)) μ ∧ ∀ m ∈ P.support, Real.log ‖P.coeff m‖ ≤ ∫ θ, Real.log (f θ) ∂μ + Real.log 2 * ∑ b ∈ P.vars, (P.degreeOf b : ℝ)
def w745613 : Prop := ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] (v : AbsoluteValue F ℝ), IsNonarchimedean v →
  ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap F L a) = v a
def w299358 {F Ω : Type} [Field F] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ) : Prop := (∀ a, Measurable (σ a)) ∧ σ 1 =ᵐ[μ] 1 ∧
  ∀ a b, σ (a + b) =ᵐ[μ] σ a + σ b ∧ σ (a * b) =ᵐ[μ] σ a * σ b
def w976268 : Prop := ∀ (F L Ω : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [MeasurableSpace Ω] (μ : Measure Ω) (σ : F → Ω → ℂ),
  w299358 μ σ → ∃ σ' : L → Ω → ℂ, w299358 μ σ' ∧ ∀ a, σ' (algebraMap F L a) =ᵐ[μ] σ a
def w385401 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (σ : ℂ → Ω → ℂ), w299358 μ σ →
  ∃ P : Measure v298013, P.map (fun τ a => τ a) = μ.map fun ω a => σ a ω
def w370465 : Prop := ∀ (A : w289605) (κ κ' : Type) [Fintype κ] [Fintype κ'] (x : κ → ℂ), x ≠ 0 → Integrable (fun τ : v298013 => Real.log ‖τ ∘ x‖) A.P ∧ 0 ≤ A.h x ∧
  (∀ c : ℂ, c ≠ 0 → A.h (c • x) = A.h x) ∧ (∀ n : ℕ, A.h (x ^ n) = n * A.h x) ∧ (∀ y : κ' → ℂ, y ≠ 0 → A.h (fun k : κ × κ' => x k.1 * y k.2) = A.h x + A.h y) ∧
  (∀ y : κ' → ℂ, y ≠ 0 → Set.range y ⊆ insert 0 (Set.range x) → A.h y ≤ A.h x) ∧
  (∀ a : Matrix κ' κ ℂ, a.mulVec x ≠ 0 → A.h (a.mulVec x) ≤ A.h (fun k : κ' × κ => a k.1 k.2) + A.h x + Real.log (Fintype.card κ)) ∧
  (∀ k, x k ≠ 0 → ∫ τ : v298013, (Real.log ‖τ ∘ x‖ - Real.log ‖τ (x k)‖) ∂A.P ≤ A.h x ∧ A.h x ≤ ∑ j, A.h ![x k, x j]) ∧
  ∀ R : ℝ, (∀ k, IsIntegral ℤ (x k) ∧ ∀ τ : v298013, ‖τ (x k)‖ ≤ R) → A.h x ≤ Real.log R
def w793557 {F I : Type} [Field F] (v : I → AbsoluteValue F ℝ) : Prop := (∀ i, IsNonarchimedean (v i)) ∧ ∀ a ≠ 0, {i | v i a ≠ 1}.Finite
def w435401 : Prop := ∀ (B F : Type) [Field F] [Algebra (MvPolynomial B ℤ) F] [IsFractionRing (MvPolynomial B ℤ) F] (m : MvPolynomial B ℤ → ℝ),
  (∀ P Q, P ≠ 0 → Q ≠ 0 → m (P * Q) = m P + m Q) → (∀ P ≠ 0, 0 ≤ m P + ∑ᶠ b, (P.degreeOf b : ℝ)) → ∃ (I : Type) (v : I → AbsoluteValue F ℝ), w793557 v ∧
    ∀ P ≠ 0, ∑ᶠ i, Real.log (v i (algebraMap _ F P)) = - m P ∧ ∀ Q, IsRelPrime P Q →
      ∑ᶠ i, Real.log (max (v i (algebraMap _ F P)) (v i (algebraMap _ F Q))) = ∑ᶠ b, (max (P.degreeOf b) (Q.degreeOf b) : ℕ)
structure Base where
  F : IntermediateField ℚ ℂ
  alg : Algebra.IsAlgebraic F ℂ
  rat : ∀ a ∈ F, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ ℂ)
  I : Type
  v : I → AbsoluteValue F ℝ
  w031609 : w793557 v
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  w987722 : IsProbabilityMeasure μ
  σ : F → Ω → ℂ
  hom : w299358 μ σ
  pf : ∀ a ≠ 0, Integrable (fun ω => Real.log ‖σ a ω‖) μ ∧ ∑ᶠ i, Real.log (v i a) + ∫ ω, Real.log ‖σ a ω‖ ∂μ = 0
  w831843 : ∀ (c : Finset ℂ) (B : ℝ), {a : F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) (a : ℂ) ∧
    ∑ᶠ i, Real.log (max 1 (v i a)) + ∫ ω, Real.log (max 1 ‖σ a ω‖) ∂μ ≤ B}.Finite
attribute [instance] Base.ms
def w505447 : Prop := ∀ (B : Type) (t : B → ℂ) (S : Set B) (P Q : MvPolynomial B ℤ), AlgebraicIndependent ℚ t → P ≠ 0 → IsRelPrime P Q →
  IsAlgebraic (IntermediateField.adjoin ℚ (t '' S)) (aeval t Q / aeval t P) → ↑P.vars ⊆ S ∧ ↑Q.vars ⊆ S
def w006228 : Prop := w704916 → w435401 → w505447 → Nonempty Base
def w664723 : Prop := ∀ (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], ∃ ν : Measure v298013, IsProbabilityMeasure ν ∧ (∀ a ∈ F, ∀ᵐ g ∂ν, g a = a) ∧
  (∀ g : ℂ ≃ₐ[F] ℂ, ν.map g.toRingEquiv.trans = ν) ∧ ∀ (a : ℂ) (f : ℂ → ℝ), ∫ g, f (g a) ∂ν = (((minpoly F a).aroots ℂ).map f).sum / (minpoly F a).natDegree
def w759603 : Prop := w745613 → w664723 → ∀ b : Base, ∃ H : Submodule ℤ ℂ → ℝ, (∀ M N, M ≠ ⊥ → N.FG → (M ≤ N → H M ≤ H N) ∧ (N ≠ ⊥ → M.FG → H (M * N) = H M + H N)) ∧
  (∀ (g : ℂ ≃ₐ[b.F] ℂ) (S : Set ℂ), S.Finite → H (.span ℤ (g '' S)) = H (.span ℤ S)) ∧
  (∀ a ≠ 0, H (.span ℤ {a}) = (∑ᶠ i, Real.log (b.v i ((minpoly b.F a).coeff 0))) / (minpoly b.F a).natDegree) ∧
  ∀ a : b.F, H (.span ℤ {1, (a : ℂ)}) = ∑ᶠ i, Real.log (max 1 (b.v i a))
def w168087 : Prop := w976268 → w385401 → w664723 → ∀ b : Base, ∃ P : Measure v298013, IsProbabilityMeasure P ∧ (∀ g : ℂ ≃ₐ[b.F] ℂ, P.map g.toRingEquiv.trans = P) ∧
  (∀ a : b.F, P.map (fun τ => τ a) = b.μ.map (b.σ a)) ∧ ∀ a, Integrable (fun τ : v298013 => Real.log ‖τ a‖) P
def w681898 : Prop := w370465 → ∀ (A : w289605) (K : Type) [Field K] [NumberField K] (j : K →+* ℂ), (∀ j' : K →+* ℂ, ∃ g : v298013, g ∘ j = j' ∧ A.P.map g.trans = A.P) →
  ∀ n (x : Fin n → K), x ≠ 0 → A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def w515168 : Prop := w370465 → ∀ (A : w289605) (F : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic F ℂ], (∀ (g : ℂ ≃ₐ[F] ℂ) a, A.h ![1, g a] = A.h ![1, a]) →
  (∀ (c : Finset ℂ) (B : ℝ), {a ∈ F | IsAlgebraic (IntermediateField.adjoin ℚ (c : Set ℂ)) a ∧ A.h ![1, a] ≤ B}.Finite) → A.w496948
def w140175 : Prop := ∃ A : w574571, ∀ (K : Type) [Field K] [NumberField K] (j : K →+* ℂ) n (x : Fin n → K), x ≠ 0 →
  A.h (j ∘ x) = Height.logHeight x / Module.finrank ℚ K
def w737341 : Prop := Nonempty Base → w745613 → w976268 → w385401 → w664723 → w370465 → w759603 → w168087 → w681898 → w515168 → w140175
def w325813 : Prop := ∀ (A : w574571) (τ : v298013), ∃ A' : w574571, ∀ (κ : Type) [Fintype κ] (x : κ → ℂ), A'.h (τ ∘ x) = A.h x

def w390190 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (a : κ → v921748 ι) (g : v921748 ι), aeval y g ≠ 0 →
  (gen (w955610.w001567 ℂ y)).NeBot ∧ Filter.map (fun x => (eval x g)⁻¹ • ev a x) (gen (w955610.w001567 ℂ y)) = gen (w955610.w001567 ℂ fun k => aeval y (a k) / aeval y g)
def w710439 : Prop := w572055 fun ι _ p r => (∀ B L M : w508236 p, (Sub B L → Sub L M → Sub B M) ∧ (Sub B L → Sub (B * M) (L * M))) ∧
  ∀ (κ Ω : Type) [Fintype κ] [Field Ω] [Algebra ℂ Ω] (y : ι → Ω) (s : κ → v921748 ι), w955610.w001567 ℂ y = p → (∃ k, s k ∉ p) →
    (w524132 p s ↔ w955610.v159054 ℂ (w955610.v343061 fun k => aeval y (s k)) = r) ∧ (w524132 p s → ∀ B : w508236 p, B.FG → ∃ m, Sub B (v657442 p s ^ (m + 1))) ∧
    ∀ n (s' : Fin n → v921748 ι) (j : ℕ), w524132 p s' → w955610.v159054 ℂ (w955610.v343061 fun k => aeval y (s k)) = j → ∃ c > (0 : ℝ), ∀ b δ : ℕ, w748890 (v657442 p s' * v657442 p s ^ b) r δ → c * b ^ j ≤ δ
def w768082 : Prop := w572055 fun ι _ p r => ∀ (κ : Type) [Fintype κ] (s : κ → v921748 ι) (a : Fin (r + 1) → κ → ℂ), (∃ k, s k ∉ p) →
  ∃ ζ : Fin (r + 1) → κ → ℂ, (∀ i k, IsOfFinOrder (ζ i k)) ∧ ∃ n, v657442 p s ^ (n + 1) ≤ (v657442 p fun i => ∑ k, (a i k + ζ i k) • s k) * v657442 p s ^ n
def w329354 : Prop := w572055 fun ι _ p r => (∀ (κ : Type) [Fintype κ] (s : κ → v921748 ι), w524132 p s → ∃ δ, w748890 (v657442 p s) r δ) ∧ ∀ (L L' : w508236 p) δ, L.FG → L'.FG →
  w748890 L r δ → (∀ a > 0, w748890 (L ^ a) r (a ^ r * δ)) ∧ (Sub L L' → Sub L' L → w748890 L' r δ) ∧ ∀ δ', w748890 L' r δ' → Sub L L' → δ ≤ δ'
def w410146 : Prop := w572055 fun ι _ p r => ∀ (q : Fin (r + 1) → v921748 ι) δ, w524132 p q → w748890 (v657442 p q) r δ →
  (∀ g ∉ p, ∃ w : v921748 (Fin r), w ≠ 0 ∧ ∀ t, eval t w ≠ 0 → ∃ σ : Fin δ → (Fin r → ℂ) → ι → ℂ, (∀ j, ContinuousAt (σ j) t) ∧
    ∀ᶠ t' in 𝓝 t, Function.Injective (σ · t') ∧ Set.range (σ · t') = v795964 p q t' ∧ ∀ j, eval (σ j t') g ≠ 0) ∧ ∀ ν c, w583508 ν c → ∃! m, w995071 p q ν δ m
def w896220 : Prop := w572055 fun ι _ p r => ∀ τ, v973332 (w317241 τ p) r ∧ (∀ g : v921748 ι, map (τ : ℂ →+* ℂ) g ∈ w317241 τ p ↔ g ∈ p) ∧ w142202 (w317241 τ p) = (τ ∘ ·) '' w142202 p ∧
  ∀ (κ : Type) [Fintype κ] (s : κ → v921748 ι) δ, (w524132 p s → w524132 (w317241 τ p) (w731930 τ s)) ∧ (w748890 (v657442 p s) r δ → w748890 (v657442 (w317241 τ p) (w731930 τ s)) r δ)
def w220669 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → v921748 ι) (p I : Ideal (v921748 ι)), p.IsPrime → I.IsPrime →
  (∀ a, ∀ b > 0, ⨅ j, (Ideal.comap (bind₁ F))^[a + b * j] p = I) → ∀ g ∉ I, v642739 {n | g ∈ (Ideal.comap (bind₁ F))^[n] p}

def w527224 : Prop := ∀ (A : w574571) (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (v921748 ι)) (b : κ → v921748 ι) (s : κ' → v921748 ι), p.IsPrime → (∃ k, b k ∉ p) →
  Sub (v657442 p b) (v657442 p s) → ∃ c, ∀ᶠ y in gen p, A.h (ev b y) ≤ A.h (ev s y) + c
def v549765 : Prop := ∀ d (C : w915899 d), 2 ≤ d → (∀ A : w574571, ∃ c, ∀ x ∈ w142202 C.J, x ≠ 0 → (∀ l, |A.h ((ev C.F)^[l] x) - d ^ l * v674267 A C x| ≤ c) ∧
    (v674267 A C x = 0 ↔ C.v930451 x)) ∧ (∃ c, ∀ x ∈ w142202 C.J, x ≠ 0 → ∀ l, |Real.log ‖(ev C.F)^[l] x‖ - d ^ l * w779923 C.F d x| ≤ c) ∧
  ∀ (ι : Type) (p : Ideal (v921748 ι)) (s : C.κ → v921748 ι), p.IsPrime → Set.MapsTo (ev s) (w142202 p) (w142202 C.J) → Finite ι →
    Sub (v657442 p s ^ d) (v657442 p fun k => bind₁ s (C.F k))
def w222084 : Prop := ∀ r, ∃ c > (0 : ℝ), ∀ (A : w574571) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (v921748 ι)) (s : κ → v921748 ι) (l : Fin 2 → v921748 ι) (u v : ℕ) (η H : ℝ),
  v973332 p r → w524132 p s → l 0 ∉ p → 0 < u → 0 < v → Sub (v657442 p l ^ v) (v657442 p s ^ u) → (∃ᶠ x in gen p, A.h (ev s x) ≤ η ∧ A.h (ev l x) ≤ H) →
    ∀ δ > 0, ∀ᶠ y in gen p, A.h (ev l y) ≤ 3 * H + c * u / v * (η + A.h (ev s y)) + δ
def w011811 : Prop := ∀ (ρ k : ℕ) (M₁ M₂ M₃ M₄ : Matrix (Fin ρ) (Fin ρ) ℂ) (ε : ℝ), 0 < ε → ε ≤ 1 → (Matrix.fromBlocks M₁ M₂ M₃ M₄).rank ≤ ρ + k →
  ‖M₁.det * M₄.det‖ * ε ^ k ≤ 4 ^ ρ * (2 * ρ).factorial * ∏ i, max (ε * ‖fun j => M₁ i j‖) ‖fun j => M₂ i j‖ * max ‖fun j => M₃ i j‖ ‖fun j => M₄ i j‖
def w025473 : Prop := ∀ (ι : Type) (p : Ideal (v921748 ι)) (ρ k J : ℕ) (β : Fin ρ → v921748 ι) (ψ : w043594 ι) (x y : Fin ρ → ι → ℂ) (τ : v298013),
  (∀ i, x i ∈ w142202 p ∧ y i ∈ w142202 p ∧ ev (Sum.elim ψ.a ψ.b) (x i) ≠ 0 ∧ ev (Sum.elim ψ.a ψ.b) (y i) ≠ 0) →
  Module.finrank ℂ ↥(v657442 p (Sum.elim ψ.a ψ.b) ^ J * v657442 p β) ≤ ρ + k → let D := fun x : Fin ρ → ι → ℂ => (Matrix.of fun i => ev β (x i)).det
  D x ≠ 0 → D y ≠ 0 → let w309973 := fun x : Fin ρ → ι → ℂ => ∑ i, Real.log ‖τ ∘ ev β (x i)‖ - Real.log ‖τ (D x)‖
    J * ∑ i, (ψ.at τ (τ ∘ x i) - ψ.at τ (τ ∘ y i)) ≤ k * J * ψ.t + w309973 x + w309973 y + ρ * (8 * ψ.n + 2 + 2 * Real.log (2 * ρ))
def w739728 : Prop := w572055 fun ι _ p r => ∀ (A : w574571) (κ : Type) [Fintype κ] (s : κ → v921748 ι) n (ψ : Fin n → w043594 ι) (u v : Fin n → ℕ) (ε : Fin n → ℝ) (B δ : ℝ), w524132 p s → 0 < δ →
  (∀ i, 0 < u i ∧ 0 < v i ∧ ε i ∈ Set.Ioc (0 : ℝ) 1 ∧ Sub (v657442 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (v657442 p s ^ u i)) →
  ∃ (ρ : ℕ) (β : Fin ρ → v921748 ι) (g : v921748 ι), g ∉ p ∧ (∀ a : Fin ρ → ℂ, ∑ i, a i • β i ∈ p → a = 0) ∧ ∀ (χ : Fin n → v298013 → ℝ) (S : Fin 2 → Set (ι → ℂ)),
    (∀ i, Measurable (χ i)) → (∀ τ, ∑ i, |χ i τ| * u i / (v i * ε i) ≤ 1) → (∀ k, (∀ x ∈ S k, x ∈ w142202 p ∧ eval x g ≠ 0 ∧ A.h (ev s x) ≤ B) ∧
      ∀ a : Fin ρ → ℂ, (∀ x ∈ S k, eval x (∑ i, a i • β i) = 0) → a = 0) → ∃ x ∈ S 0, ∃ y ∈ S 1,
      ∑ i, ∫ τ, (χ i τ * ((ψ i).at τ (τ ∘ x) - (ψ i).at τ (τ ∘ y)) - |χ i τ| * (2 ^ r * ε i * (ψ i).t)) ∂A.P ≤ A.h (ev s x) + A.h (ev s y) + δ
def w720146 : Prop := w572055 fun ι _ p r => ∀ (A : w574571) (κ : Type) [Fintype κ] (s : κ → v921748 ι) η η' m m' (ψ : ℕ → w043594 ι) (u v : ℕ → ℕ), w524132 p s →
  w448512 A p s η m → w448512 A p s η' m' → (∀ i, 0 < u i ∧ 0 < v i ∧ Sub (v657442 p (Sum.elim (ψ i).a (ψ i).b) ^ v i) (v657442 p s ^ u i)) →
    ∃ D : v298013 → ℝ, Integrable D A.P ∧ 0 ≤ D ∧ ∫ τ, D τ ∂A.P ≤ η + η' ∧ ∀ᵐ τ ∂A.P, ∀ i, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      |∫ z, (ψ i).at τ z ∂m τ - ∫ z, (ψ i).at τ z ∂m' τ| ≤ 2 ^ r * ε * (ψ i).t + u i / v i * D τ / ε
def w670595 : Prop := w572055 fun ι _ p r => ∀ (A : w574571) (κ : Type) [Fintype κ] (s : κ → v921748 ι) (q : Fin (r + 1) → v921748 ι) δ ν c (α β : ℝ) (m : w630910 ι), w524132 p q →
  w748890 (v657442 p q) r δ → w583508 ν c → 0 ≤ β → (∃ k, s k ∉ p) → (∀ τ, w995071 (w317241 τ p) (w731930 τ q) ν δ (m τ)) →
    (∀ᶠ y in gen p, A.h (ev s y) ≤ α + β * A.h (ev q y)) → w448512 A p s (α + β * c) m
def v269580 {ι : Type} [Fintype ι] (a : Option ι → GaussianInt) (b : ℕ) (t : NNRat) (z : ι → ℂ) : ℝ :=
  let f := ‖(a none : ℂ) + ∑ i, (a (some i) : ℂ) * z i‖; Real.log (max f (b + 1)) - Real.log (max (Real.exp (-t) * f) (b + 1))
def w874812 : Prop := ∀ (ι : Type) [Fintype ι], (∀ m m' : ProbabilityMeasure (ι → ℂ), 
    (∀ a b t, ∫ z, v269580 a b t z ∂(m : Measure (ι → ℂ)) = ∫ z, v269580 a b t z ∂(m' : Measure (ι → ℂ))) → m = m') ∧
  ∀ (m : ℕ → ProbabilityMeasure (ι → ℂ)) (Λ : (Option ι → GaussianInt) → ℕ → NNRat → ℝ),
    (∀ a b t, Tendsto (fun n => ∫ z, v269580 a b t z ∂(m n : Measure (ι → ℂ))) atTop (𝓝 (Λ a b t))) →
    (∀ a, Tendsto (Λ a · 1) atTop (𝓝 0)) → ∃ m', Tendsto m atTop (𝓝 m')
def w044606 : Prop := ∀ r n (D : Set (Fin r → ℂ)), IsCompact D → ∃ c : ℝ, ∀ (γ : (Fin r → ℂ) → Fin n → ℂ) (L : NNReal) (Q : ℕ), 1 ≤ L → 0 < Q → LipschitzOnWith L γ D →
  (∀ z ∈ D, ‖γ z‖ = 1) → ({a : Fin (r + 1) → Fin n → Fin Q × Fin Q | ∃ z ∈ D, ‖fun i => ∑ k, (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) * γ z k‖ < 1 / 4}.ncard : ℝ)
    * Q ^ 2 ≤ c * L ^ (2 * r) * Q ^ (2 * n * (r + 1))

end w957154.A
