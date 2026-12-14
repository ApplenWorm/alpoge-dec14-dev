import P.M58199
import P.M45727

set_option autoImplicit false
noncomputable section
namespace w957154.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
def w159674 (P : ∀ (_ : w574571) {ι I : Type} [Fintype ι] [Fintype I] {d : ℕ}, Ideal (v921748 ι) → ℕ → ∀ C : I → w915899 d, (∀ i, (C i).κ → v921748 ι) → Prop) : Prop :=
  ∀ (A : w574571) (ι I : Type) [Fintype ι] [Fintype I] d (p : Ideal (v921748 ι)) r (C : I → w915899 d) s, v973332 p r → w662836 p C s → (w942729 A p C s).NeBot → P A p r C s
def w383877 : Prop := w159674 fun A _ I _ _ _ p _ C s => ∀ (I' : Type) [Fintype I'] (f : I' → I), w524132 p (w401430 (C ∘ f) (fun i => s (f i)) 0) →
  w942729 A p (C ∘ f) (fun i => s (f i)) = w942729 A p C s
def w832396 : Prop := w159674 fun A _ _ _ _ _ p r C s => ∀ δ (ν : Measure (Fin r → ℂ)) c, w524132 p (w401430 C s 0) → w748890 (v657442 p (w401430 C s 0)) r δ → w583508 ν c →
  ∃ μ, w085283 A p (w942729 A p C s) μ ∧ ∀ᵐ τ ∂A.P, w878729 p C s τ ν δ (μ τ)
def w121271 : Prop := w572055 fun ι _ p _ => ∀ (A : w574571) 𝓕 μ, 𝓕 ≤ gen p → 𝓕.NeBot → w085283 A p 𝓕 μ → ∀ (κ : Type) [Fintype κ] (a : κ → v921748 ι),
  (∀ η, (∀ᶠ y in 𝓕, A.h (ev a y) ≤ η) → w448512 A p a η μ) ∧ ∀ g p' 𝓕' μ', g ∉ p → w085283 A p' 𝓕' μ' → Tendsto (fun x => (eval x g)⁻¹ • ev a x) 𝓕 𝓕' →
    ∀ᵐ τ ∂A.P, (μ τ).map (fun z => (eval z (map (τ : ℂ →+* ℂ) g))⁻¹ • ev (w731930 τ a) z) = μ' τ
def w905015 : Prop := ∀ (A : w574571) (ι : Type) [Fintype ι] (c : Finset ℂ) (B : ℝ) n (β : Fin n → v921748 ι), ∃ G : Finset (Fin n → ℂ), 0 ∉ G ∧ ∀ p : Ideal (v921748 ι), p.IsPrime →
  w833928 c p → (∃ᶠ y in gen p, A.h (ev (w255389 ι) y) ≤ B) → (∃ a : Fin n → ℂ, a ≠ 0 ∧ ∑ i, a i • β i ∈ p) → ∃ a ∈ G, ∑ i, a i • β i ∈ p
def w943397 : Prop := w159674 fun A ι _ _ _ _ p _ C s => ∀ μ (c : Finset ℂ) (B : ℝ) (S : Set ℕ) (p' : ℕ → Ideal (v921748 ι)) (μ' : ℕ → w630910 ι) (D : ℕ → v298013 → ℝ≥0∞),
  w524132 p (w401430 C s 0) → w085283 A p (w942729 A p C s) μ → v642739 Sᶜ → (∀ g ∉ p, v642739 {n | g ∈ p' n}) → (∀ n τ, IsProbabilityMeasure (μ' n τ)) →
  (∀ n ∈ S, (p' n).IsPrime ∧ p ≤ p' n ∧ w833928 c (p' n) ∧ (w942729 A (p' n) C s).NeBot ∧ w085283 A (p' n) (w942729 A (p' n) C s) (μ' n)) →
  (∀ n, AEMeasurable (D n) A.P ∧ ∫⁻ τ, D n τ ∂A.P ≤ .ofReal B) → ∀ᵐ τ ∂A.P, ∃ N : ℕ → ℕ, StrictMono N ∧ (∃ b, ∀ j, v463997 (N j) (fun n => (D n τ).toReal) ≤ b) ∧
    ∀ φ : (ι → ℂ) →ᵇ ℝ, Tendsto (fun j => v463997 (N j) fun n => |∫ z, φ z ∂μ' n τ - ∫ z, φ z ∂μ τ|) atTop (𝓝 0)
def w851393 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S T : Set Ω) : Prop := ∀ x ∈ T, IsAlgebraic (IntermediateField.adjoin ℂ S) x
def w166299 : Prop := ∀ (A : w574571) (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → w915899 d) (y : ∀ i, (C i).κ → Ω), 2 ≤ d →
  (∀ i, y i ≠ 0 ∧ (C i).J ≤ w955610.w001567 ℂ (y i)) → let w943200 := fun S : Set I => v721114 A (fun i : S => C i) fun i => y i
  let R := fun S : Set I => ⋃ i ∈ S, w955610.v343061 (y i)
  let F := fun (n : ℕ) (z : ∀ i, (C i).κ → Ω) i => (fun w k => aeval w ((C i).F k))^[n] (z i)
  let J := fun z : ∀ i, (C i).κ → Ω => {P : v921748 (Σ i, (C i).κ) | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
  (∀ (I' : Type) [Fintype I'] (f : I' → I), v721114 A C y → v721114 A (C ∘ f) fun i => y (f i)) ∧
  (∀ z, (∀ i, z i ≠ 0) → J z = J y → v721114 A C y → v721114 A C z) ∧ (∀ i, v721114 A C y ↔ v721114 A C (Function.update y i (F 1 y i))) ∧
  (∀ S T, w943200 S → w943200 T → w851393 (R (S ∩ T)) (R S) → w943200 (S ∪ T)) ∧ (∀ S T, w943200 S → w943200 T → w955610.v159054 ℂ (R (S ∪ T)) = w955610.v159054 ℂ (R S) + w955610.v159054 ℂ (R T) → w943200 (S ∪ T)) ∧
  (∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (v721114 A C y ↔ ∀ i, (C i).v930451 (x i))) ∧ (∀ n > 0, J (F n y) = J y → v721114 A C y) ∧
  ∀ S (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, J (F (a + n) y) = J z) → w851393 (⋃ i ∈ S, w955610.v343061 (z i)) (⋃ i, w955610.v343061 (z i)) → w943200 S → v721114 A C y
open w848704
abbrev v990159 {M D : ℕ} (θ : w201436 ℂ M D) : w915899 D :=
  ⟨Fin (M + 1), ⊥, θ.F, θ.homogeneous, fun _ _ _ => (bot_le : ⊥ ≤ w955610.w001567 ℂ _), fun _ _ => (bot_le : ⊥ ≤ w955610.w001567 ℂ _), fun x _ h => θ.w721993 x (congrFun h)⟩
def w581559 (A : w574571) {M D : ℕ} (θ : w201436 ℂ M D) (S : Set (Fin (M + 1) → ℂ)) : Prop := ∀ ε > 0, w486858 {x : Fin (M + 1) → ℂ | v674267 A (v990159 θ) x < ε} S
def w511348 : Prop := ∀ N d (f : w201436 ℂ N d) Y, 2 ≤ d → w667230 Y → w527364 f Y → w486858 f.w946676 Y
def w035105 : Prop := ∀ (ι : Type) [Fintype ι] (F : ι → v921748 ι) (p : Ideal (v921748 ι)), p.IsPrime → ∃ (a b : ℕ) (I : Ideal (v921748 ι)), 0 < b ∧ I.IsPrime ∧
  ∀ a' b', 0 < b' → ⨅ j, (Ideal.comap (bind₁ F))^[a + b * (a' + b' * j)] p = I
def w521412 : Prop := ∀ d (C : w915899 d) M (e : Fin (M + 1) ≃ C.κ), 2 ≤ d → ∀ᶠ j in atTop, ∃ θ : w201436 ℂ M (d ^ j), ∀ x ∈ w142202 C.J, θ.v987712 (x ∘ e) = (ev C.F)^[j] x ∘ e
def w747705 : Prop := ∀ A N d (f : w201436 ℂ N d) Y, 2 ≤ d → w667230 Y → w581559 A f Y → w527364 f Y
def w424917 : Prop := w140175 → v549765 → w747705 → w511348 → w828744 ∧ w691679

end w957154.A
