import P.M50520
import P.M13943

set_option autoImplicit false
noncomputable section
namespace w957154.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal

structure w599178 (A : w574571) {ι κ : Type} [Fintype κ] (p : Ideal (v921748 ι)) (d : ℕ) (S : ℕ → κ → v921748 ι) (η : (ι → ℂ) → ℝ) (g : v921748 ι) (c : ℝ) : Prop where
  two : 2 ≤ d ∧ g ∉ p
  sub : ∀ l, Sub (v657442 p (S 0) ^ d ^ l) (v657442 p (S l)) ∧ v657442 p (S l) ≤ v657442 p (S 0) ^ d ^ l
  ht : ∀ x ∈ w142202 p, eval x g ≠ 0 → 0 ≤ η x ∧ ∀ l, ev (S l) x ≠ 0 ∧ |A.h (ev (S l) x) - d ^ l * η x| ≤ c
def w357598 : Prop := ∀ (A : w574571) (ι I : Type) [Fintype ι] [Fintype I] d (C : I → w915899 d) (s : ∀ i, (C i).κ → v921748 ι),
  (∀ (τ : v298013) l z k, ev (w731930 τ (w401430 C s l)) z k = ∏ i, (ev (w731930 τ (C i).F))^[l] (ev (w731930 τ (s i)) z) (k i)) ∧ ∀ p : Ideal (v921748 ι), p.IsPrime → w662836 p C s →
    let η := fun x => ∑ i, v674267 A (C i) (ev (s i) x); ∃ g c, w599178 A p d (w401430 C s) η g c ∧ ∀ p' : Ideal (v921748 ι), p ≤ p' → g ∉ p' → w942729 A p' C s = gen p' ⊓ comap η (𝓝 0)
def w599279 : Prop := w261321 → w370465 → v549765 → w648548 → w710439 → w357598 → w222084 → w383877
def w829697 : Prop := ∀ (κ : Type) [Fintype κ] d (F : κ → v921748 κ) (K : Set (κ → ℂ)), 2 ≤ d → (∀ k, (F k).IsHomogeneous d) → IsClosed K → (∀ x ∈ K, ev F x ∈ K ∧ (ev F x = 0 → x = 0) ∧ ∀ c : ℂ, c • x ∈ K) →
  ContinuousOn (w779923 F d) (K \ {0}) ∧ ∃ c : NNReal, ∀ l, LipschitzOnWith (c ^ l) (fun x => ‖(ev F)^[l] x‖⁻¹ • (ev F)^[l] x) (K ∩ Metric.sphere 0 1) ∧
    ∀ x ∈ K, x ≠ 0 → |Real.log ‖(ev F)^[l] x‖ - d ^ l * w779923 F d x| ≤ c ∧ w779923 F d (ev F x) = d * w779923 F d x ∧ ∀ a : ℂ, a ≠ 0 → w779923 F d (a • x) = w779923 F d x + Real.log ‖a‖
abbrev w720778 (r : ℕ) (κ : Type) (l : ℕ) := Fin (r + 1) → κ → Fin (2 ^ l ^ 2) × Fin (2 ^ l ^ 2)
def w309057 (P : ∀ (_ : w574571) {ι κ : Type} [Fintype ι] [Fintype κ], Ideal (v921748 ι) → ℕ → ℕ → (ℕ → κ → v921748 ι) → ((ι → ℂ) → ℝ) → Prop) : Prop :=
  ∀ (A : w574571) (ι κ : Type) [Fintype ι] [Fintype κ] (p : Ideal (v921748 ι)) r d (S : ℕ → κ → v921748 ι) η g c, v973332 p r → w599178 A p d S η g c → w524132 p (S 0) → P A p r d S η
def w716885 : Prop := w309057 fun _ _ _ _ _ p r d S _ => (∀ j, w524132 p (S j) ∧ ∀ δ, w748890 (v657442 p (S 0)) r δ → w748890 (v657442 p (S j)) r (d ^ (j * r) * δ)) ∧
  ∀ B : w508236 p, B.FG → ∃ u > 0, ∀ j, Sub (B ^ d ^ j) (v657442 p (S j) ^ u)
def w569768 : Prop := (∀ (ι : Type) [Fintype ι] u, ∃ (f : Fin 2 → v921748 ι) (c : v298013 → Fin 2), Measurable c ∧ (∀ k, (f k).totalDegree ≤ 1) ∧
    ∀ (b : ℕ) (t : NNRat) τ, w043594.at ⟨1, ![f (c τ)], ![b + 1], t⟩ τ = v269580 u b t) ∧ (∀ S T, v642739 S → v642739 T → v642739 (S ∪ T)) ∧ (∀ S T, S ⊆ T → v642739 T → v642739 S) ∧
  ∀ (a : ℕ → ℝ) c, (∀ n, a n ∈ Set.Icc 0 c) → (∀ δ > 0, v642739 {n | δ < a n}) → Tendsto (v463997 · a) atTop (𝓝 0)
def w483134 : Prop := (∀ (ι κ κ' : Type) [Fintype ι] [Fintype κ] [Fintype κ'] (p : Ideal (v921748 ι)) (s : κ → v921748 ι) (q : κ' → v921748 ι) n (τ : v298013), v657442 p s ^ (n + 1) ≤ v657442 p q * v657442 p s ^ n →
    ∃ c : ℝ, ∀ z ∈ w142202 (w317241 τ p), ‖ev (w731930 τ s) z‖ ≤ c * ‖ev (w731930 τ q) z‖) ∧ ∀ (X I : Type) [MetricSpace X] [Fintype I] (μ : I → Type) [∀ i, Fintype (μ i)] (D : Set X)
  (γ : ∀ i, X → μ i → ℂ) (L : NNReal), let Γ := fun x (k : ∀ i, μ i) => ∏ i, γ i x (k i)
    (∀ x, ‖Γ x‖ = ∏ i, ‖γ i x‖) ∧ ((∀ i, LipschitzOnWith L (fun x => ‖γ i x‖⁻¹ • γ i x) D) → LipschitzOnWith (Fintype.card I * L) (fun x => ‖Γ x‖⁻¹ • Γ x) D)
def w935941 : Prop := w309057 fun A ι κ _ _ p r d S η => ∀ δ (ν : Measure (Fin r → ℂ)) c, (gen p ⊓ comap η (𝓝 0)).NeBot → w748890 (v657442 p (S 0)) r δ → w583508 ν c → ∃ b : ℝ, ∀ l (a : w720778 r κ l),
  ∃ (ζ : Fin (r + 1) → κ → ℂ) (m : w630910 ι), let q := fun i => ∑ k, (8 * Fintype.card κ * (((a i k).1 : ℕ) + ((a i k).2 : ℕ) * Complex.I) + ζ i k) • S l k
    (∀ i k, IsOfFinOrder (ζ i k)) ∧ w524132 p q ∧ (∃ n, v657442 p (S l) ^ (n + 1) ≤ v657442 p q * v657442 p (S l) ^ n) ∧ (∀ τ, w995071 (w317241 τ p) (w731930 τ q) ν (d ^ (l * r) * δ) (m τ) ∧
      ∀ g ∉ w317241 τ p, m τ {z | eval z g = 0} = 0) ∧
      ∀ j ≤ l, w448512 A p (S j) (b + b * l ^ 2 * d ^ j / d ^ l) m
def w371044 {ι : Type} (m : ℕ → Measure (ι → ℂ)) (μ : Measure (ι → ℂ)) : Prop := ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ))
def w143348 : Prop := ∀ (ι : Type) [Fintype ι] (m : ℕ → Measure (ι → ℂ)) μ (φ : (ι → ℂ) → ℝ) (Z : Set (ι → ℂ)), (∀ l, IsProbabilityMeasure (m l)) → IsProbabilityMeasure μ → w371044 m μ → IsClosed Z →
  ((∀ l, m l Zᶜ = 0) → μ Zᶜ = 0) ∧ (μ Z = 0 → Measurable φ → (∃ c, ∀ z, |φ z| ≤ c) → ContinuousOn φ Zᶜ → Tendsto (fun l => ∫ z, φ z ∂m l) atTop (𝓝 (∫ z, φ z ∂μ)))
def w934975 : Prop := w309057 fun A ι _ _ _ p _ d S _ => (∀ ψ : w043594 ι, ∃ c : ℝ, ∀ j η m m', w448512 A p (S j) η m → w448512 A p (S j) η m' →
    ∫ τ, |∫ z, ψ.at τ z ∂m τ - ∫ z, ψ.at τ z ∂m' τ| ∂A.P ≤ c * Real.sqrt (η / d ^ j)) ∧
  ∀ f : v921748 ι, ∃ c : ℝ, ∀ η m (b : ℕ), w448512 A p (S 0) η m → (∫ τ, ∫ z, w043594.at ⟨1, ![f], ![b + 1], 1⟩ τ z ∂m τ ∂A.P) * Real.log (b + 1) ≤ c * (η + 1)
def w986377 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Type) [∀ l, Fintype (B l)] (a₀ : ∀ l, B l)
  (m : ∀ l, B l → Ω → Measure (ι → ℂ)) (ε : ℕ → ℝ), Summable ε → (∀ l a ω, IsProbabilityMeasure (m l a ω)) → let I := fun l a u b t ω => ∫ z, v269580 u b t z ∂m l a ω
  (∀ u b t, ∃ c : ℝ, ∀ l a, AEMeasurable (I l a u b t) P ∧ ∀ a', ∫ ω, |I l a u b t ω - I (l + 1) a' u b t ω| ∂P ≤ c * ε l) →
  (∀ u, ∃ c : ℝ, ∀ l a b, (∫ ω, I l a u b 1 ω ∂P) * Real.log (b + 1) ≤ c) → ∀ᵐ ω ∂P, ∃ μ, IsProbabilityMeasure μ ∧ w371044 (fun l => m l (a₀ l) ω) μ ∧
    ∀ G : ∀ l, Set (B l), (∀ᶠ l in atTop, Fintype.card (B l) ≤ 2 * (G l).ncard) → ∃ a : ∀ l, B l, (∀ᶠ l in atTop, a l ∈ G l) ∧ w371044 (fun l => m l (a l) ω) μ
def w732127 : Prop := w572055 fun ι _ p _ => ∀ (A : w574571) (κ : Type) [Fintype κ] (s : κ → v921748 ι) η (m : ℕ → w630910 ι) (μ : w630910 ι), w524132 p s → (∀ l, w448512 A p s η (m l)) →
  (∀ᵐ τ ∂A.P, IsProbabilityMeasure (μ τ) ∧ w371044 (m · τ) (μ τ) ∧ ∀ g ∉ w317241 τ p, m 0 τ {z | eval z g = 0} = 0) →
    w448512 A p s η μ ∧ ∀ᵐ τ ∂A.P, ∀ g ∉ w317241 τ p, μ τ {z | eval z g = 0} = 0
def w954456 : Prop := w309057 fun A ι _ _ _ p _ _ S η => ∀ c μ, (∀ j, w448512 A p (S j) c μ) → ∀ (ψ : w043594 ι), ∀ δ > 0, ∃ (ρ : ℕ) (β : Fin ρ → v921748 ι) (g : v921748 ι), g ∉ p ∧ v658437 β (w142202 p) ∧
  ∃ ε > 0, ∀ χ, Measurable χ → (∀ τ, |χ τ| ≤ 1) → ∀ T, v658437 β T → (∀ x ∈ T, x ∈ w142202 p ∧ eval x g ≠ 0 ∧ η x < ε) → ∃ x ∈ T, w938749 A μ χ ψ x ≤ δ
def w218297 : Prop := w044606 → ∀ r (κ : Type) [Fintype κ] d (D : Set (Fin r → ℂ)) (γ : ℕ → (Fin r → ℂ) → κ → ℂ) (u : (Fin r → ℂ) → ℝ) (c : NNReal) (i : ℂ), 2 ≤ d → IsCompact D → i ^ 2 = -1 →
  (∀ l, LipschitzOnWith (c ^ (l + 1)) (fun z => ‖γ l z‖⁻¹ • γ l z) D ∧ ∀ z ∈ D, γ l z ≠ 0 ∧ |Real.log ‖γ l z‖ - (d : ℕ) ^ l * u z| ≤ c) →
  ∃ G : ∀ l, Set (w720778 r κ l), (∀ᶠ l in atTop, Fintype.card (w720778 r κ l) ≤ 2 * (G l).ncard) ∧ ∀ (a : ∀ l, w720778 r κ l) (ζ : ℕ → Fin (r + 1) → κ → ℂ), (∀ᶠ l in atTop, a l ∈ G l) → (∀ l j k, ‖ζ l j k‖ = 1) →
    TendstoUniformlyOn (fun l z => Real.log ‖fun j => ∑ k, (8 * Fintype.card κ * (((a l j k).1 : ℕ) + ((a l j k).2 : ℕ) * i) + ζ l j k) * γ l z k‖ / d ^ l) u atTop D
def w901087 : Prop := w261321 → w648548 → w716885 → w569768 → w483134 → w896220 → w044606 → w357598 → w829697 → w935941 → w934975 → w986377 → w732127 → w954456 → w218297 → w832396
def w685315 : Prop := w261321 → w569768 → w874812 → w121271
def w426476 : Prop := w261321 → w370465 → w905015
def w797650 : Prop := ∀ (Ω ι : Type) [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ → Ω → Measure (ι → ℂ)) (μ : Ω → Measure (ι → ℂ)) (S : Set ℕ)
  (D : ℕ → Ω → ℝ≥0∞) (B : ℝ), (∀ n ω, IsProbabilityMeasure (m n ω)) → (∀ᵐ ω ∂P, IsProbabilityMeasure (μ ω)) → v642739 Sᶜ → (∀ n, AEMeasurable (D n) P ∧ ∫⁻ ω, D n ω ∂P ≤ .ofReal B) →
  (∀ u b t, let e := fun n ω => |∫ z, v269580 u b t z ∂m n ω - ∫ z, v269580 u b t z ∂μ ω|; (∀ n ∈ S, AEMeasurable (e n) P) ∧ ∀ δ > 0, v642739 {n ∈ S | δ < ∫ ω, e n ω ∂P}) →
  ∀ᵐ ω ∂P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, v463997 (N j) (fun n => (D n ω).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => v463997 (N j) fun n => |∫ z, φ z ∂m n ω - ∫ z, φ z ∂μ ω|) atTop (𝓝 0)
def w164586 : Prop := w261321 → w569768 → w370465 → w527224 → w648548 → w357598 → w121271 → w954456 → w905015 → w797650 → w943397

def w095298 (P : ∀ (_ : w574571) {I Ω : Type} [Fintype I] [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → w915899 d), (∀ i, (C i).κ → Ω) → Prop) : Prop :=
  ∀ (A : w574571) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → w915899 d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d → (∀ i, y i ≠ 0 ∧ (C i).J ≤ w955610.w001567 ℂ (y i)) → P A C y
def w334258 : Prop := w095298 fun A _ Ω _ _ _ _ C y => ∀ (ι : Type) [Fintype ι] (x : ι → Ω) (s : ∀ i, (C i).κ → v921748 ι) (c : _ → Ω), (∀ i, c i ≠ 0 ∧ (fun k => aeval x (s i k)) = c i • y i) →
  w662836 (w955610.w001567 ℂ x) C s ∧ ((w942729 A (w955610.w001567 ℂ x) C s).NeBot ↔ v721114 A C y)
def w028297 : Prop := w572055 fun ι _ p _ => ∀ A : w574571, ∃ c, ∃ᶠ x in gen p, A.h (ev (w255389 ι) x) ≤ c
def w021657 : Prop := ∀ (ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [Algebra ℂ Ω] (x : ι → Ω) (y : κ → Ω),
  w955610.v159054 ℂ (Set.range x ∪ Set.range y) = w955610.v159054 ℂ (Set.range x) + w955610.v159054 ℂ (Set.range y) → ∀ (S : Set (ι → ℂ)) (T : Set (κ → ℂ)), (∃ᶠ a in gen (w955610.w001567 ℂ x), a ∈ S) → (∃ᶠ b in gen (w955610.w001567 ℂ y), b ∈ T) →
    ∃ᶠ z in gen (w955610.w001567 ℂ (Sum.elim x y)), z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T
def w605349 : Prop := w261321 → w370465 → w527224 → v549765 → w390190 → w710439 → w892165 → w648548 → w383877 → w334258 → w028297 → w021657 → w166299
end w957154.A
