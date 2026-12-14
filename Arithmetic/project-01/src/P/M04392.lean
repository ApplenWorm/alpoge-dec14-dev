import P.M43741

set_option autoImplicit false
noncomputable section
namespace w957154.A
open MvPolynomial MeasureTheory Filter Topology Classical
open scoped BoundedContinuousFunction ENNReal
open w848704
def w473444 {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → w915899 d) (z : ∀ i, (C i).κ → Ω) : Set (v921748 (Σ i, (C i).κ)) :=
  {P | (∃ m, P.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m) ∧ aeval (fun k => z k.1 k.2) P = 0}
def w523590 {I Ω : Type} [Field Ω] [Algebra ℂ Ω] {d : ℕ} (C : I → w915899 d) (n : ℕ) (z : ∀ i, (C i).κ → Ω) (i : I) : (C i).κ → Ω := (fun w k => aeval w ((C i).F k))^[n] (z i)
def w667423 : Prop := ∀ (I Ω : Type) [Fintype I] [Field Ω] [Algebra ℂ Ω] d (C : I → w915899 d) (o : ∀ i, (C i).κ) (g : v921748 (Σ i, (C i).κ)), ∃ (g' : v921748 (Σ i, (C i).κ)) (m : I → ℕ),
  g'.IsWeightedHomogeneous (fun k => (Pi.single k.1 1 : I → ℕ)) m ∧ ∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i (o i) ≠ 0) →
    aeval (fun k : Σ i, (C i).κ => z k.1 k.2) g' = aeval (fun k : Σ i, (C i).κ => z k.1 k.2 / z k.1 (o k.1)) g * ∏ i, z i (o i) ^ m i
def w010295 : Prop := w095298 fun A I Ω _ _ _ _ C y => (∀ (I' : Type) [Fintype I'] (f : I' → I), v721114 A C y → v721114 A (C ∘ f) fun i => y (f i)) ∧
  (∀ z : ∀ i, (C i).κ → Ω, (∀ i, z i ≠ 0) → w473444 C z = w473444 C y → v721114 A C y → v721114 A C z) ∧ (∀ i, v721114 A C y ↔ v721114 A C (Function.update y i (w523590 C 1 y i))) ∧
  ∀ x : ∀ i, (C i).κ → ℂ, (∀ i, y i = algebraMap ℂ Ω ∘ x i) → (v721114 A C y ↔ ∀ i, (C i).v930451 (x i))
def w086231 : Prop := w095298 fun A I _ _ _ _ _ C y => let w943200 := fun S : Set I => v721114 A (fun i : S => C i) fun i => y i; let R := fun S : Set I => ⋃ i ∈ S, w955610.v343061 (y i)
  ∀ S T, w943200 S → w943200 T → (w851393 (R (S ∩ T)) (R S) ∨ w955610.v159054 ℂ (R (S ∪ T)) = w955610.v159054 ℂ (R S) + w955610.v159054 ℂ (R T)) → w943200 (S ∪ T)
def w577939 : Prop := w095298 fun A _ _ _ _ _ _ C y => ∀ n > 0, w473444 C (w523590 C n y) = w473444 C y → v721114 A C y
def w792231 : Prop := w095298 fun A I Ω _ _ _ _ C y => ∀ (S : Set I) (z : ∀ i, (C i).κ → Ω), (∀ i, z i ≠ 0) → (∀ a, ⋂ n, w473444 C (w523590 C (a + n) y) = w473444 C z) →
  w851393 (⋃ i ∈ S, w955610.v343061 (z i)) (⋃ i, w955610.v343061 (z i)) → (v721114 A (fun i : S => C i) fun i => y i) → v721114 A C y
theorem w753873 (a : w010295) (b : w086231) (c : w577939) (e : w792231) : w166299 := fun A I Ω _ _ _ d C y h k =>
  have a := a A I Ω d C y h k
  ⟨a.1, a.2.1, a.2.2.1, fun S T s t u => b A I Ω d C y h k S T s t (.inl u), fun S T s t u => b A I Ω d C y h k S T s t (.inr u), a.2.2.2,
    c A I Ω d C y h k, e A I Ω d C y h k⟩
def w424432 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (j : k →+* ℂ) N d (f : w201436 k N d) Y, w667230 Y → ∃ (f' : w201436 ℂ N d) (Y' : Set (Fin (N + 1) → ℂ)),
  (∀ x, f'.v987712 (j ∘ x) = j ∘ f.v987712 x) ∧ w667230 Y' ∧ (∀ P, w486858 P Y → w486858 ((j ∘ ·) '' P) Y') ∧ (w486858 f'.w946676 Y' → w486858 f.w946676 Y)
def w238603 : Prop := w424432 → w424917
end w957154.A
