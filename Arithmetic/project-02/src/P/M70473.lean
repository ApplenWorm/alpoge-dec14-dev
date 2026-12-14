import P.M97927

noncomputable section

namespace w439130.w034418.v610620

open w902588 IntermediateField Module Set
open scoped NNReal

def v056680 : Prop := ∀ m : ℕ, ∃ q : Fin m → ℝ≥0, (∀ i, q i ≠ 0) ∧ ∀ β : Fin m → ℤ, ∏ i, q i ^ β i = 1 → β = 0

def v359527 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M)
  (v : Valuation M ℝ≥0), Algebra.IsAlgebraic (adjoin F (range x)) M → w072862 F v → (∀ i, x i ≠ 0) →
    (∀ β : Fin m → ℤ, ∏ i, v (x i) ^ β i = 1 → β = 0) → (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) ∧
      ∀ u, u ≠ 0 → ∃ (e : ℕ) (β : Fin m → ℤ), 0 < e ∧ v u ^ e = ∏ i, v (x i) ^ β i

def v295377 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (v : Valuation M ℝ≥0), w072862 F v →
  (∀ u, v u = 1 → ∃ c, v (u - algebraMap F M c) < 1) → ∀ (d : ℕ) (f : Fin d → M), LinearIndependent F f →
    ∃ g : Fin d → M, (∀ i, g i ∈ Submodule.span F (range f)) ∧ (∀ i, g i ≠ 0) ∧ Function.Injective fun i => v (g i)

def w329431 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [IsAlgClosed F] (m : ℕ) (x : Fin m → M),
  w870640 F x → ∃ X : Finset M, w898903 F X ∧ w923689 F m X

def w660451 : Prop := ∀ m d α : ℕ, (∀ p₀ : ℕ, ∃ p ≥ p₀, d * p ^ m ≤ α * (p + m).choose m) → m.factorial * d ≤ α

def w135899 : Prop := ∀ (r c : ℕ) (α β θ : ℝ), 0 ≤ α → 0 ≤ β → θ < α - (r + 1) * β → ∀ n₀ : ℕ, ∃ n ≥ n₀,
  θ * (n + c : ℕ) ^ (r + 1) <
    (r + 1).factorial * (α * (n + (r + 1)).choose (r + 1) - (n + c : ℕ) * (β * (n + c + r).choose r))

def v124966 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  w647463 F I → ∀ A B, w898903 F A → w898903 F B → ∃ c : ℕ, ∀ n : ℕ, ∃ d : ℕ,
    v753664 F (w950745 F ((n + c) • (v510590 id A - v510590 id B))) d ∧ I (fun _ => A) * (n + (r + 1)).choose (r + 1) ≤
      d + (n + c) * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)

def w748890 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] (r : ℕ) (I : (Fin (r + 1) → Finset M) → ℕ),
  w647463 F I → ∀ X A B, w898903 F X → w923689 F (r + 1) X → w898903 F A → w898903 F B → ∀ θ : ℝ, 0 ≤ θ →
    θ < I (fun _ => A) - (r + 1) * (I (Fin.cons B fun _ => A) : ℝ) → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      n • (v510590 id A - v510590 id B) ∈ w618655 F ∧ ∃ A', w898903 F A' ∧ n • (v510590 id A - v510590 id B) + v510590 id X - v510590 id A' ∈ w618655 F ∧
        ∀ A'', w898903 F A'' → v510590 id A'' = v510590 id A' → θ * n ^ (r + 1) ≤ I fun _ => A''

def w320783 : Prop := ∀ (G : Type) [AddCommGroup G] (C w351783 : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C w351783 I → w571574 C w351783 I

def v152670 : Prop := ∀ (G : Type) [AddCommGroup G] (C w351783 : Set G) (r : ℕ) (I : (Fin (r + 1) → G) → ℝ),
  Inter C w351783 I → Pair C w351783 r fun A B => I (Fin.cons B fun _ => A)

def w350724 : Prop := ∀ (G : Type) [AddCommGroup G] (C w351783 : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), w178017 C w351783 r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ w351783 → ∃ ω : ℝ, 0 < ω ∧
    (∀ η > 0, ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ w351783 ∧ (ω - η) * k ^ (r + 1) ≤ l A A) ∧
      ∀ A ∈ C, ∀ B ∈ C, ∀ k : ℕ, 0 < k → k • (P - N) - (A - B) ∈ w351783 → l A A - (r + 1) * l A B ≤ ω * k ^ (r + 1)

def w693728 : Prop := ∀ r : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ (G : Type) [AddCommGroup G] (C w351783 : Set G) (l : G → G → ℝ) (X : G),
  w178017 C w351783 r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ w351783 →
    ∃ A ∈ C, ∃ k : ℕ, 0 < k ∧ k • (P - N) - A ∈ w351783 ∧ k * (l A P - l A N) ≤ κ * l A A

def v870906 : Prop := ∀ r : ℕ, ∃ τ : ℝ, 0 < τ ∧ ∀ (G : Type) [AddCommGroup G] (C w351783 : Set G) (l : G → G → ℝ) (X : G),
  w178017 C w351783 r l X → ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ c : ℕ, 0 < c → c • (P - N) - X ∈ w351783 →
    (∀ A ∈ C, τ * l A H ≤ l A P - l A N) → ∃ n : ℕ, 0 < n ∧ n • (P - N - H) ∈ w351783

def v946474 : Prop := ∀ (G : Type) [AddCommGroup G] (C w351783 : Set G) (r : ℕ) (l : G → G → ℝ) (X : G), w178017 C w351783 r l X →
  ∀ P ∈ C, ∀ N ∈ C, ∀ H ∈ C, ∀ ε : ℝ, 0 < ε → (∀ A ∈ C, ε * l A H ≤ l A P - l A N) → ∃ n : ℕ, n • (P - N) - H ∈ w351783

def w806347 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F] (r : ℕ)
  (x : Fin (r + 1) → M), w870640 F x → ∃ l X, w178017 (Cone F (M := M)) (w618655 F) r l X ∧ ∀ φ ∈ Cone F (M := M),
    ∃ (η : Finset M → ℝ) (γ : ℝ), w705495 F η ∧ 0 < γ ∧ ∀ B, w898903 F B → l φ (v510590 id B) = γ * η B

def v061018 : Prop := ∀ (F M : Type) [Field F] [Field M] [Algebra F M] [CharZero F] [IsAlgClosed F],
  (⊤ : IntermediateField F M).FG → ∀ (P N H Z : Finset M) (ε : ℝ), 0 < ε → w898903 F H →
    (∀ η, w705495 F η → ε * η H ≤ η P - η N) → ∃ n : ℕ, n • (v510590 id P - v510590 id N) - v510590 id Z ∈ w618655 F

def w938365 : Prop := w693082
def w720595 : Prop := v406768
def w210432 : Prop := w984841.w682758 → v406768 → w358346
def w288436 : Prop := v818032
def w296238 : Prop := v441415
def w127593 : Prop := w900823 → w646630
def w115443 : Prop := v406768 → w777685
def w946554 : Prop := w777685 → v155653
def w019471 : Prop := v155653 → w849650
def w846351 : Prop := w358346 → w348177
def w506178 : Prop := Lift
def w604876 : Prop := w727860
def w269567 : Prop := w727860 → w196431
def w707204 : Prop := w637327
def w579405 : Prop := Lift → v981940
def w583284 : Prop := w727860 → w637327 → v981940 → v810589
def w827898 : Prop := w196431 → w637327 → v810589 → Indep
def w466008 : Prop := Lift → v652425
def w868326 : Prop := w333016
def w644897 : Prop := w678096
def w136144 : Prop := v441415 → w333016 → w678096 → w135607
def w310076 : Prop := w984841.w682758 → w693082 → w206673
def w021541 : Prop := w727860 → v580141
def w808237 : Prop := w206673 → v580141 → w515102
def w311435 : Prop := w900823 → w325526 → w498513
def w346146 : Prop := w861387
def w388450 : Prop := w973171
def w672904 : Prop := w446596
def w140933 : Prop := w861387 → w973171 → w446596 → v185394
def w222226 : Prop := w498513 → v185394 → w346737
def w729678 : Prop := Indep → w515102 → w346737 → w721538
def w351401 : Prop := w849650 → w348177 → Lift → Indep → v652425 → w135607 → w721538 → v622112
def w216550 : Prop := v056680
def w471721 : Prop := w693082 → v359527
def w513198 : Prop := w693082 → v295377
def w364090 : Prop := w693082 → w358346 → v818032 → v056680 → v359527 → v295377 → w329431
def w175367 : Prop := w660451
def w321273 : Prop := w135899
def w385347 : Prop := v124966
def w943601 : Prop := v818032 → w660451 → w135899 → v124966 → w748890
def w138202 : Prop := w320783
def w634674 : Prop := w320783 → v152670
def w254041 : Prop := w350724
def w751329 : Prop := w350724 → w693728
def w052174 : Prop := w693728 → v870906
def w287023 : Prop := v870906 → v946474
def w017910 : Prop := v818032 → v441415 → w646630 → v622112 → w329431 → w748890 → v152670 → w806347
def w042531 : Prop := w693082 → v818032 → v441415 → w646630 → w196431 → v946474 → w806347 → v061018
def w069302 : Prop := w693082 → v061018 → Dual

end w439130.w034418.v610620
