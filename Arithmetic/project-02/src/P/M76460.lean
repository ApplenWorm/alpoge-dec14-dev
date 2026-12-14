import P.M94060

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

def w091646 (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (r : ℕ),
    (w267866 L t → (Fin r → Ω) → ℝ≥0) → Prop) : Prop := w106247 fun L Ω _ _ _ t => ∀ (r : ℕ)
  (ν : w267866 L t → (Fin r → Ω) → ℝ≥0), w092911 ν (⊤ : Submodule Ω (Fin r → Ω)) → p L Ω t r ν

def w987889 : Prop := w106247 fun L Ω _ _ _ t => ∀ (F : Type) (ρ : ℕ) (d : Finset (w702225 Ω F ρ)),
  (∃ i ∈ d, i.c ≠ 0) → Submodule.span Ω (w410163 d : Set (Fin ρ → Ω)) = ⊤ → ∃ ν : w267866 L t → (Fin ρ → Ω) → ℝ≥0,
    w092911 ν (⊤ : Submodule Ω (Fin ρ → Ω)) ∧ ∀ b v, ν b v ≤ 1 ↔ v ∈ v142819 b.1 d

def w766327 : Prop := w091646 fun L Ω _ _ _ t r ν => ∀ κ : Fin r → Ω,
  (∀ b, ∃ c : L, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1) → w258027 ν κ

def w882203 : Prop := w091646 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  w092911 (fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω)) ∧
  v114827 (w630835 ν Ξ) ∧ ∀ b (m m' : Matrix (Fin r) (Fin r) Ω),
    (∀ v, ν b v ≤ 1 → v ∈ Submodule.span b.1.integer (Set.range m)) →
    (∀ j, ν b (m' j) ≤ 1 ∧ ∀ a, b.1 ((Ξ *ᵥ m' j) a) ≤ 1) → m'.det ≠ 0 →
      w630835 ν Ξ b ≤ w553964 (b.1 m'.det) - w553964 (b.1 m.det)

def w724239 : Prop := w091646 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω),
  ∀ U ≤ (⊤ : Submodule Ω (Fin r → Ω)).map Ξ.mulVecLin, w180682 (fun b => v687809 (ν b) Ξ.mulVecLin ⊤) U ≤ v463997 (w630835 ν Ξ)

def w998314 : Prop := w106247 fun L Ω _ _ _ t => ∀ (V : Type) [AddCommGroup V] [Module Ω V]
  (ν : w267866 L t → V → ℝ≥0) (W : Submodule Ω V) (k ε : ℝ), w092911 ν W → (∀ U ≤ W, w180682 ν U ≤ k) → 0 < ε →
    ∃ (n : ℕ) (e : Fin n → V), LinearIndependent Ω e ∧ Submodule.span Ω (Set.range e) = W ∧
      ∑ i, max 0 (v791119 (Ω := Ω) ν e i) ≤ k + ε

def w241845 : Prop := w091646 fun L Ω _ _ _ t r ν => ∀ ε : Matrix (Fin r) (Fin r) Ω, ε.det ≠ 0 →
  (∃ m, w279396 ν ε m) ∧ ∑ i, v791119 (Ω := Ω) ν ε i = w180682 ν (⊤ : Submodule Ω (Fin r → Ω)) ∧ ∀ m, w279396 ν ε m → ∀ i,
    (∀ b, m b i i ≠ 0) ∧ v114827 (fun b => -w553964 (b.1 (m b i i))) ∧
      v463997 (fun b => -w553964 (b.1 (m b i i))) = v791119 (Ω := Ω) ν ε i

def w637327 : Prop := w091646 fun L Ω _ _ _ t r ν => ∀ (κ : Fin r → Ω) (ε : ℝ), w258027 ν κ → 0 < ε →
  ∃ ν' : w267866 L t → (Fin r → Ω) → ℝ≥0, w092911 ν' (⊤ : Submodule Ω (Fin r → Ω)) ∧ ν' ≤ ν ∧ w258027 ν' κ ∧
    (∀ i, 0 ≤ v791119 (Ω := Ω) ν' (1 : Matrix (Fin r) (Fin r) Ω) i) ∧
    w180682 ν' (⊤ : Submodule Ω (Fin r → Ω)) ≤ ∑ i, max 0 (v791119 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε

def w662055 : Prop := w091646 fun L Ω _ _ _ t r ν => ∀ (s : ℕ) (Ξ : Matrix (Fin s) (Fin r) Ω) (κ : Fin r → Ω) (ε : ℝ),
  (∀ v, Ξ *ᵥ v = 0 → κ ⬝ᵥ v = 0) → w258027 ν κ → 0 < ε → ∃ (n : ℕ) (π : Matrix (Fin (n + 1)) (Fin r) Ω)
    (κ' : Fin (n + 1) → Ω) (ν' : w267866 L t → (Fin (n + 1) → Ω) → ℝ≥0), w092911 ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ∧
      (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) ∧ κ' ᵥ* π = κ ∧ w258027 ν' κ' ∧
      (∀ i, 0 ≤ v791119 (Ω := Ω) ν' (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Ω) i) ∧
      w180682 ν' (⊤ : Submodule Ω (Fin (n + 1) → Ω)) ≤ v463997 (w630835 ν Ξ) + ε

def w459188 : Prop := w106247 fun L Ω _ _ _ t => ∀ (r : ℕ) (ν : w267866 L t → (Fin (r + 1) → Ω) → ℝ≥0)
  (P : Finset (Fin (r + 1) → Ω)) (a : Ω), w092911 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) → a ≠ 0 →
    ∃ ε, ε.det ≠ 0 ∧ w206673 ν P a ε

def w737261 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (V : ValuationSubring K), (∀ D, ∃ u, v893965 D V u) ∧
  (∀ D u, v893965 D V u → u ≠ 0 ∧ v893965 (-D) V u⁻¹ ∧ (∀ u', v893965 D V u' ↔ V.valuation u' = V.valuation u) ∧
    ∀ D' u', v893965 D' V u' → v893965 (D + D') V (u * u') ∧ v893965 (D - D') V (u / u')) ∧
  (∀ D u (n : ℕ), (v893965 D V u → v893965 ((n : ℚ) • D) V (u ^ n)) ∧ (0 < n → v893965 ((n : ℚ) • D) V (u ^ n) → v893965 D V u)) ∧
  ∀ (ι : Type) [Fintype ι] (s : ι → K) u, s ≠ 0 →
    (v893965 (v500975 s) V u ↔ V.valuation u = Finset.univ.sup fun i => V.valuation (s i))

def w540232 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) (H N : v445937 K)
  (c : w267866 L t → Ω), w081366 L Ω B H → (∀ b, c b ≠ 0) → v114827 (fun b => -w553964 (b.1 (c b))) →
  (∀ b V, w165908 b.1 V → ∀ u, v893965 N V u → algebraMap Ω K (c b) / u ∈ V) →
    v463997 (fun b => -w553964 (b.1 (c b))) * B H (v892529 K t) ≤ B H N

def w813894 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ B, w706670 L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (r : ℕ) (G : Finset W) (e : Basis (Fin (r + 2)) K W) (M : Fin (r + 2) → v445937 K), w175802 L Ω G e M →
    w081366 L Ω B (M (.last _)) ∧ w081366 L Ω B (M (.last _) + M (Fin.last r).castSucc)

def w266270 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t x : K),
  Algebra.IsAlgebraic k⟮t, x⟯ K → Submodule.span K {KaehlerDifferential.D k K t, KaehlerDifferential.D k K x} = ⊤

def w802385 : Prop := ∀ (K₀ K : Type) [Field K₀] [Field K] [Algebra K₀ K] (V₀ : ValuationSubring K₀),
  ∃ V : ValuationSubring K, V.comap (algebraMap K₀ K) = V₀ ∧ ∀ (Ψ : Finset (K₀ × K₀)) (ω : K₀ × K₀) (c : K),
    ω ≠ 0 → c ≠ 0 → c⁻¹ • Prod.map (algebraMap K₀ K) (algebraMap K₀ K) ω ∈
      Submodule.span V (Prod.map (algebraMap K₀ K) (algebraMap K₀ K) '' Ψ) →
        ∃ c₀ : K₀, c₀ ≠ 0 ∧ algebraMap K₀ K c₀ / c ∈ V ∧ c₀⁻¹ • ω ∈ Submodule.span V₀ (Ψ : Set (K₀ × K₀))

def w922525 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ A A', w053146 L t x A A' → ∀ (Ψ : Finset K) (ω : K × K)
  (m : ℕ) (s : K), ω ≠ 0 → 0 < m → s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c : K, c ≠ 0 ∧
    c⁻¹ • ω ∈ Submodule.span V (v231836 A A' '' Ψ) ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

def w743254 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (_ : K) (r : ℕ),
    (w267866 L t → (Fin (r + 1) → Ω) → ℝ≥0) → Finset (Fin (r + 1) → Ω) → Finset (w467740 K (r + 1)) → v445937 K → v445937 K → v445937 K →
      Prop) : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ A A', w053146 L t x A A' → ∀ r κ ν P G D w859874 w418122,
  w681938 A A' κ ν P G D w859874 w418122 → p L Ω K t x r ν P G D w859874 w418122

def w618290 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ A A', w053146 L t x A A' → ∀ (r n : ℕ) κ
  (ν : w267866 L t → (Fin r → Ω) → ℝ≥0) P G (ι : Type) [Fintype ι] (s : ι → K) w859874 w418122, s ≠ 0 →
  w681938 A A' κ ν P G (v500975 s) w859874 w418122 → ∀ (π : Matrix (Fin n) (Fin r) Ω) κ' (ν' : w267866 L t → (Fin n → Ω) → ℝ≥0),
  w092911 ν' (⊤ : Submodule Ω (Fin n → Ω)) → (∀ b v, ν' b (π *ᵥ v) ≤ ν b v) → κ' ᵥ* π = κ → w258027 ν' κ' →
    ∃ (P' : _) (G' : _) (k : ℕ), w681938 A A' κ' ν' P' G' (v500975 s + (k : ℚ) • v892529 K t) w859874 w418122

def w615236 : Prop := w743254 fun L Ω K _ _ _ _ _ t x r ν P G D w859874 w418122 => v820467 L t x G D

def w147634 : Prop := w743254 fun L Ω K _ _ _ _ _ t x r ν P G D w859874 w418122 =>
  Submodule.span K (G : Set (w467740 K (r + 1))) = ⊤ ∧ ∀ ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω, ε.det ≠ 0 →
    ∃ e : Basis (Fin (r + 2)) K (w467740 K (r + 1)), w916388 ε e

def w239289 : Prop := w743254 fun L Ω K _ _ _ _ _ t x r ν P G D w859874 w418122 => ∀ ε e m M, w916388 ε e → w279396 ν ε m →
  w175802 L Ω G e M → ∀ b V, w165908 b.1 V → (∀ u, v893965 (M (.last _) - D) V u ↔ v893965 (w859874 - w418122) V u) ∧
    (∀ (i : Fin (r + 1)) u, (v893965 (M i.castSucc - D) V u → algebraMap Ω K (m b i i) / u ∈ V) ∧
      (v893965 (w418122 - (M i.castSucc - D)) V u → algebraMap Ω K (m b i i)⁻¹ / u ∈ V)) ∧
    ∀ a, w206673 ν P a ε → (b.1 a = 1 → v893965 w418122 V 1) → ∀ i : Fin r,
      v893965 (M i.castSucc.castSucc - D) V (algebraMap Ω K (m b i.castSucc i.castSucc))

def w514921 : Prop := w743254 fun L Ω K _ _ _ _ _ t x r ν P G D w859874 w418122 => ∀ B z, w706670 L t x B → w306008 L t B D w859874 w418122 z →
  ∀ ε e M, ε.det ≠ 0 → w916388 ε e → w175802 L Ω G e M →
    B w859874 (M (.last _) - D) = B w859874 w859874 ∧ B (v892529 K t) (M (.last _) - D) = B (v892529 K t) w859874 ∧
    (∀ i : Fin (r + 1), B w859874 (M i.castSucc - D) = v791119 (Ω := Ω) ν ε i * B (v892529 K t) w859874 ∧
      B (v892529 K t) (M i.castSucc - D) = 0) ∧
    ∀ a, w206673 ν P a ε → (∀ b : w267866 L t, b.1 a = 1 → ∀ V, w165908 b.1 V → v893965 w418122 V 1) →
      B w859874 w859874 - 2 * z ≤ ∑ i, B (M i - D) (M i - D)

def w545467 : Prop := w743254 fun L Ω K _ _ _ _ _ t x r ν P G D w859874 w418122 => ∀ B z, w706670 L t x B → w306008 L t B D w859874 w418122 z →
  (∀ i, 0 ≤ v791119 (Ω := Ω) ν (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) i) →
    B w859874 w859874 ≤ w180682 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω)) * B (v892529 K t) w859874 + 3 * z

def w859002 : Prop := w032377 → w987889
def w755815 : Prop := w032377 → w766327
def w180496 : Prop := w032377 → w882203
def w690350 : Prop := w032377 → w882203 → w724239
def w768000 : Prop := w032377 → w998314
def w205275 : Prop := w032377 → w241845
def w707204 : Prop := w032377 → w606030 → w241845 → w637327
def w369144 : Prop := w032377 → w724239 → w998314 → w637327 → w662055
def w233117 : Prop := w032377 → w606030 → w459188
def w925876 : Prop := w737261
def w785793 : Prop := w032377 → w606030 → w737261 → w540232
def w897440 : Prop := w032377 → w606030 → w737261 → w813894
def w531949 : Prop := w266270
def w431506 : Prop := w802385
def w395961 : Prop := w440473.w420940 → w266270 → w802385 → w922525
def w467659 : Prop := w032377 → w606030 → w737261 → w618290
def w356976 : Prop := w032377 → w606030 → w737261 → w922525 → w615236
def w929955 : Prop := w032377 → w606030 → w737261 → w147634
def w645892 : Prop := w032377 → w606030 → w737261 → w239289
def w463332 : Prop := w032377 → w606030 → w737261 → w241845 → w540232 → w813894 → w239289 → w514921
def w934357 : Prop := w032377 → w606030 → w737261 → w324180 → w904736 → w241845 → w459188 → w615236 → w147634 →
  w514921 → w545467

end w439130.w893729.v024315
