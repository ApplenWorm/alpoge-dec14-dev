module
public import P.M09629
public import P.M95344

@[expose] public section

noncomputable section
namespace w387988.w897473
namespace w895777
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061

section w459132
variable {L F : Type} [Field L] [Field F] (z : v294081 L F)

lemma w732165 {a : L} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [v294081.val, h]

lemma w827428 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [w732165 z (mul_mem ha hb), w732165 z ha, w732165 z hb, ← map_mul]
  rfl

lemma w189465 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [w732165 z (add_mem ha hb), w732165 z ha, w732165 z hb, ← map_add]
  rfl

lemma w550124 {a b : L} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [w732165 z (sub_mem ha hb), w732165 z ha, w732165 z hb, ← map_sub]
  rfl

lemma w502828 : z.val 0 = 0 := by
  rw [w732165 z (zero_mem z.A)]
  exact map_zero z.φ

lemma w053301 : z.val 1 = 1 := by
  rw [w732165 z (one_mem z.A)]
  exact map_one z.φ

lemma w767479 {ι : Type} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ z.A) :
    (∑ i ∈ s, f i) ∈ z.A ∧ z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w502828, (zero_mem z.A)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w189465 z h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma w303431 {a : L} (h : z.val a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, w502828])

lemma w376533 {a : L} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have h1 : z.val a * z.val a⁻¹ = 1 := by
    rw [← w827428 z ha hi, mul_inv_cancel₀ (w303431 z h0), w053301]
  exact eq_inv_of_mul_eq_one_right h1
lemma w662532 {a : L} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => simp [w053301]
  | succ n ih => rw [pow_succ, w827428 z (pow_mem ha n) ha, ih, pow_succ]
end w459132

section w048710
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : v566686 F K}
  {φ : O.1 →+* F} (hφ : ∀ f : O.1, φ f = v080867 O f)
include hφ

lemma w469884 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    v080867 O (a * b) = v080867 O a * v080867 O b := by
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

lemma w802709 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    v080867 O (a + b) = v080867 O a + v080867 O b := by
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

lemma w949383 {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1) :
    v080867 O (a - b) = v080867 O a - v080867 O b := by
  rw [← hφ ⟨a - b, sub_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_sub]
  rfl

lemma w317053 : v080867 O 0 = 0 := by
  rw [← hφ ⟨0, (zero_mem O.1)⟩]
  exact map_zero φ

lemma w551521 : v080867 O 1 = 1 := by
  rw [← hφ ⟨1, (one_mem O.1)⟩]
  exact map_one φ

lemma w393473 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ v080867 O (∑ i ∈ s, f i) = ∑ i ∈ s, v080867 O (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w317053 hφ, (zero_mem O.1)]
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, w802709 hφ h1 h2, h3]
    exact ⟨add_mem h1 h2, rfl⟩

lemma w608315 {a : K} (h : v080867 O a ≠ 0) : a ≠ 0 :=
  fun h0 => h (by rw [h0, w317053 hφ])

lemma w259337 {a : K} (ha : a ∈ O.1) (hi : a⁻¹ ∈ O.1) (h0 : v080867 O a ≠ 0) :
    v080867 O a⁻¹ = (v080867 O a)⁻¹ := by
  have h1 : v080867 O a * v080867 O a⁻¹ = 1 := by
    rw [← w469884 hφ ha hi, mul_inv_cancel₀ (w608315 hφ h0), w551521 hφ]
  exact eq_inv_of_mul_eq_one_right h1

lemma w538640 (hc : ∀ c : F, v080867 O (algebraMap F K c) = c) (G : F[X][X]) {a b : K}
    (ha : a ∈ O.1) (hb : b ∈ O.1) (h : G.eval₂ (aeval a : F[X] →ₐ[F] K).toRingHom b = 0) :
    G.evalEval (v080867 O a) (v080867 O b) = 0 := by
  let ι : F →+* O.1 :=
    { toFun := fun c => ⟨algebraMap F K c, O.2.1 c⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun c d => Subtype.ext (map_mul _ c d)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun c d => Subtype.ext (map_add _ c d) }
  let h₁ : F[X] →+* O.1 := eval₂RingHom ι ⟨a, ha⟩
  have hK : O.1.subtype.comp h₁ = (aeval a : F[X] →ₐ[F] K).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp [h₁, ι]
    · simp [h₁]
  have hF : φ.comp h₁ = (aeval (v080867 O a) : F[X] →ₐ[F] F).toRingHom := by
    refine ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hφ]
      exact hc c
    · simp only [RingHom.comp_apply, h₁, coe_eval₂RingHom, eval₂_X, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, aeval_X]
      exact hφ _
  have h0 : G.eval₂ h₁ ⟨b, hb⟩ = 0 := by
    apply Subtype.ext
    have := hom_eval₂ G h₁ O.1.subtype ⟨b, hb⟩
    rw [hK] at this
    simpa using this.trans h
  have := hom_eval₂ G h₁ φ ⟨b, hb⟩
  rw [h0, map_zero, hF, hφ] at this
  rw [w772305.w435120]
  exact this.symm
lemma w925038 {a : K} (ha : a ∈ O.1) (n : ℕ) : v080867 O (a ^ n) = v080867 O a ^ n := by
  induction n with
  | zero => simp [w551521 hφ]
  | succ n ih => rw [pow_succ, w469884 hφ (pow_mem ha n) ha, ih, pow_succ]
end w048710

end w895777
end w387988.w897473
