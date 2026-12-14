import P.M38380

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w367924
open Matrix Polynomial Module

variable {ι k K F : Type} [Fintype ι] [DecidableEq ι] [Field k] [Field K] [Field F] [Algebra F K] {c : ι → Matrix ι ι ℤ}
  {U : Submodule F (ι → F)}
theorem w830404 {ω : Matrix ι ι F} (a : ∀ x, ω * w196419 c F x = w196419 c F x * ω) (x) :
    ω.map (algebraMap F K) * w196419 c K x = w196419 c K x * ω.map (algebraMap F K) :=
  w222813 (K := F) (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft K (ω.map _) ∘ₗ w031982 c K) (LinearMap.mulRight K (ω.map _) ∘ₗ w031982 c K))
    (fun x _ => show _ * w196419 c K _ = w196419 c K _ * _ by
      simpa only [Matrix.map_mul, w600122] using congrArg (Matrix.map · (algebraMap F K)) (a x)) (w466064.2 fun _ => trivial)
theorem w133147 (h : ⊤ ≤ w273997 {ω | ∀ x, ω * w196419 c F x = w196419 c F x * ω} U) : ⊤ ≤ w273997 {ω | ∀ x, ω * w196419 c K x = w196419 c K x * ω} (ex K U) := by
  refine fun v _ => w222813 (K := F) (U := ⊤) (fun x a => ?_) (w466064.2 fun _ => trivial)
  exact w595332 (W := ((w273997 {ω | ∀ x, ω * w196419 c K x = w196419 c K x * ω} (ex K U)).restrictScalars F).comap ((Algebra.linearMap F K).compLeft ι))
    (fun ω a x b => Submodule.subset_span ⟨_, w830404 a, _, w659246 b, w026011 _ ω x⟩) (h a)
theorem w612853 {A : Matrix ι ι K} (h : ∀ x ∈ U, A *ᵥ (algebraMap F K ∘ x) ∈ ex K U) : ∀ x ∈ ex K U, A *ᵥ x ∈ ex K U :=
  w222813 (W := (ex K U).comap A.mulVecLin) h
theorem w670450.w641148 (h : w670450 c) [CharZero k] [CharZero K] [Algebra K k] [IsAlgClosed k] [IsGalois K k]
    (sp : ⊤ ≤ w273997 {ω | ∀ x, ω * w196419 c F x = w196419 c F x * ω} U) (sub : ∀ x ∈ U, ∀ y ∈ U, w196419 c F x *ᵥ y ∈ U) {ω : Matrix ι ι F}
    (cm : ∀ x, ω * w196419 c F x = w196419 c F x * ω) {m : F[X]} (m1 : m.Separable) (w066881 : aeval ω m = 0)
    (w883369 : ∀ (μ : k) (v : ι → k), v ≠ 0 → (ω.map (algebraMap F K)).map (algebraMap K k) *ᵥ v = μ • v → ∀ f : K[X], f.Monic →
      f.natDegree ≤ finrank F U → ∀ α, aeval α f = 0 → ∃ p : K[X], aeval μ p = α)
    (a : ι → K) (s : (minpoly K (w196419 c K a)).Separable) (st : ∀ x ∈ U, w196419 c K a *ᵥ (algebraMap F K ∘ x) ∈ ex K U) :
    ∃ y y', (∃ s : Finset ℤ, aeval (w196419 c K y) (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧
      (∃ s : Finset ℤ, aeval (w196419 c K y') (∏ i ∈ s, (X - C i : ℤ[X])) = 0) ∧ w196419 c K y *ᵥ a = 0 ∧
      (∀ b b', w196419 c K y *ᵥ b = 0 → w196419 c K y *ᵥ b' = 0 → w196419 c K b *ᵥ b' = 0) ∧ ∀ b, w196419 c K a *ᵥ b = 0 ↔ w196419 c K y' *ᵥ b = 0 := by
  have q := fun a (st : ∀ x ∈ ex K U, w196419 c K a *ᵥ x ∈ ex K U) (s : w496833 ((w196419 c K a).map (algebraMap K k))) =>
    (w181772 (w133147 sp) (fun _ c => c a) st).elim fun f hf => h.w217862 (w830404 cm)
      (w082310 ((m1.map (f := algebraMap F K)).map (f := algebraMap K k)) (by
        rw [← w149089, ← w149089, w066881, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _)])) s hf.2.2
      fun μ α v v0 e => w883369 μ v v0 e f hf.1 (hf.2.1.trans_le (w678819 U)) α
  obtain ⟨x, x1, w838305, w862646, w023185⟩ := h.w159613 (k := k) (w133147 sp) (fun _ => id) (fun x p => w612853 fun y r => by
    rw [h.alt]
    exact neg_mem (w612853 (fun x p => by rw [← w600122, ← w026011]; exact w659246 (sub y r x p)) x p)) (w646350 (RingHom.id _) s) (w612853 st)
  obtain ⟨y, h1, h2⟩ := q x x1 w862646
  obtain ⟨y', h3, h4⟩ := q a (w612853 st) (w646350 _ s)
  exact ⟨y, y', h1, h3, (h2 a).1 w838305, fun b b' c c' => w023185 b b' ((h2 b).2 c) ((h2 b').2 c'), h4⟩

end w581521.w367924
