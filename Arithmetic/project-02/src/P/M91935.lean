import P.M14448

noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential w285463 TopologicalSpace
open scoped TensorProduct

namespace w309371
open IntermediateField

variable {E : Type} [Field E] [NumberField E] {C : w285463 E} {𝒳 : Scheme.{0}} {f : 𝒳 ⟶ Spec (.of (𝓞 E))}
  {i : C.X ⟶ 𝒳} {d : Derivation E C.field C.field} {t : C.field}

theorem v754893 (w537204 : w032377) (ht : Transcendental E t) (m : ℕ) :
    Function.Bijective fun s : C.field => s • v440608 E m (D E _ t) := by
  have hf : w199692 E C.field := (w537204.w395860 E C).1
  have : FiniteDimensional E⟮t⟯ C.field := (w537204.w346957 E C.field hf.1).1 t ht
  exact (w537204.powers E C.field hf.1 t m ⟨ht, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩).1

omit [NumberField E] in
theorem w193802 (m : ℕ) (c : C.field) (ω : Ω[C.field⁄E]) : v440608 E m (c • ω) = c ^ m • v440608 E m ω := by
  simpa [v440608] using (PiTensorProduct.tprod C.field).map_smul_univ (fun _ : Fin m => c) fun _ => ω

theorem w630204 (hI : Integral) (hM : w887255 C f i) {U : 𝒳.Opens} {y : 𝒳} (hy : y ∈ U) :
    genericPoint C.X ∈ i ⁻¹ᵁ U := by
  obtain ⟨_, e, hg, -⟩ := hI E (𝓞 E) C 𝒳 f i hM
  change i (genericPoint C.X) ∈ U
  rw [hg]
  exact ((genericPoint_spec 𝒳).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩

theorem w667821 (hP : w558414) (hM : w887255 C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U δ} (h)
    (hU : w449565 f U δ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (v243971 C i U h) ∧ w014824 d B θ ∧ ∀ ϑ : Ω[C.field⁄E],
        (∀ a, D E C.field (v243971 C i U h a) = v243971 C i U h (δ a) • ϑ) ↔ ϑ = θ • D E _ t := by
  have hd : d ≠ 0 := by
    rintro rfl
    simp at h1
  obtain ⟨B, θ, hB, hp, hθ⟩ := hP E (𝓞 E) C 𝒳 f i hM d hd U δ h hU
  refine ⟨B, θ, hB, hp, fun ϑ => ⟨fun w370961 => ?_, ?_⟩⟩
  · obtain ⟨z, hz, w333658, -⟩ := hp.gen ⊤ (fun _ => trivial) fun _ _ => trivial
    have hz' : z ∈ (B : Set C.field) := hz
    rw [hB] at hz'
    obtain ⟨a, rfl⟩ := hz'
    have h2 := w370961 a
    rw [hθ] at w333658
    rw [hD, hθ, mul_smul] at h2
    exact (smul_right_injective _ (left_ne_zero_of_mul w333658) h2).symm
  · rintro rfl a
    rw [hD, hθ, mul_smul]

theorem v371670 (hP : w558414) (hM : w887255 C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {U h ϑ}
    (hU : w153433 C f i U h ϑ) : ∃ (B : Subalgebra (𝓞 E) C.field) (θ : C.field),
      (B : Set C.field) = .range (v243971 C i U h) ∧ w014824 d B θ ∧ ϑ = θ • D E _ t := by
  obtain ⟨δ, hδ, w370961⟩ := hU
  obtain ⟨B, θ, hB, hp, hθ⟩ := w667821 hP hM h1 hD h hδ
  exact ⟨B, θ, hB, hp, (hθ ϑ).mp w370961⟩

theorem v049468 (hI : Integral) (hP : w558414) (hM : w887255 C f i) (h1 : d t = 1)
    (hD : ∀ u, D E _ u = d u • D E _ t) (y : 𝒳) : ∃ U h ϑ, y ∈ U ∧ w153433 C f i U h ϑ := by
  obtain ⟨U, δ, hy, hU⟩ := hM.nodes y
  obtain ⟨B, θ, -, -, hθ⟩ := w667821 hP hM h1 hD (w630204 hI hM hy) hU
  exact ⟨U, _, _, hy, δ, hU, (hθ _).mpr rfl⟩

theorem v674953 (hP : w558414) (hM : w887255 C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) (m : ℕ) (ω) :
    ω ∈ v019152 C f i m ↔ ∀ U h ϑ, w153433 C f i U h ϑ → ∃ a, ω = v243971 C i U h a • v440608 E m ϑ := by
  simp only [v019152, Submodule.mem_iInf]
  refine forall₄_congr fun U h ϑ hU => ⟨fun hω => ?_, ?_⟩
  · obtain ⟨B, θ, hB, -⟩ := v371670 hP hM h1 hD hU
    induction hω using Submodule.span_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨a, rfl⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [map_add, add_smul]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : v243971 C i U h a ∈ (B : Set C.field) := hB ▸ ⟨a, rfl⟩
      have hc : c • v243971 C i U h a ∈ (B : Set C.field) := B.smul_mem ha c
      rw [hB] at hc
      obtain ⟨b, hb⟩ := hc
      exact ⟨b, by rw [hb, smul_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact Submodule.subset_span ⟨a, rfl⟩

theorem v130188 (hP : w558414) (hC : v748001) (hM : w887255 C f i) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t)
    (U : 𝒳 → 𝒳.Opens) (h : ∀ y, genericPoint C.X ∈ i ⁻¹ᵁ U y) (ϑ : 𝒳 → Ω[C.field⁄E]) (hy : ∀ y, y ∈ U y)
    (hU : ∀ y, w153433 C f i (U y) (h y) (ϑ y)) : ∃ (n : ℕ) (y : Fin n → 𝒳)
      (B : Fin n → Subalgebra (𝓞 E) C.field) (θ : Fin n → C.field), w731189 d B θ ∧
        ∀ j, (B j : Set C.field) = .range (v243971 C i _ (h (y j))) ∧ ϑ (y j) = θ j • D E _ t := by
  choose B θ hB hp hθ using fun y => v371670 hP hM h1 hD (hU y)
  obtain ⟨n, y, hn⟩ := hC E (𝓞 E) C 𝒳 f i hM U hy
  refine ⟨n, y, fun j => B (y j), fun j => θ (y j), ⟨fun j => hp _, fun W hW => ?_⟩, fun j => ⟨hB _, hθ _⟩⟩
  obtain ⟨j, hj⟩ := hn W hW
  refine ⟨j, ?_⟩
  rw [hB]
  rintro _ ⟨a, rfl⟩
  exact hj _ a

theorem w262486 (w537204 : w032377) (hP : w558414) (hC : v748001) (hS : v768034) (hM : w887255 C f i)
    (ht : Transcendental E t) (h1 : d t = 1) (hD : ∀ u, D E _ u = d u • D E _ t) {m : ℕ} (hm : 0 < m) (φ : C.field)
    (H : ∀ y : 𝒳, ∃ U h ϑ a, y ∈ U ∧ w153433 C f i U h ϑ ∧
      φ • v440608 E m (D E _ t) = v243971 C i U h a • v440608 E m ϑ) : φ ∈ v922057 d m := by
  choose U h ϑ a hy hU ha using H
  obtain ⟨n, y, B, θ, hA, hB⟩ := v130188 hP hC hM h1 hD U h ϑ hy hU
  refine (hS E C.field (w537204.w395860 E C).1 d t m ht h1 hD hm φ).1 n B θ hA fun j => ?_
  have h2 := ha (y j)
  rw [(hB j).2, w193802, smul_smul] at h2
  have h3 : φ = _ := (v754893 w537204 ht m).1 h2
  rw [h3, mul_div_cancel_right₀ _ (pow_ne_zero m (hA.1 j).ne)]
  change _ ∈ (B j : Set C.field)
  rw [(hB j).1]
  exact ⟨_, rfl⟩

end w309371

open w309371 in
theorem w309371 : w470414 := by
  intro w537204 hI hP hC hS E _ _ C 𝒳 f i m hM hm d t ht h1 hD
  choose U h ϑ hy hU using v049468 hI hP hM h1 hD
  obtain ⟨n, y, B, θ, hA, -⟩ := v130188 hP hC hM h1 hD U h ϑ hy hU
  refine ⟨⟨n, B, θ, hA⟩, fun φ => ?_⟩
  rw [v674953 hP hM h1 hD]
  constructor
  · intro H
    refine w262486 w537204 hP hC hS hM ht h1 hD hm φ fun y => ?_
    obtain ⟨a, ha⟩ := H _ _ _ (hU y)
    exact ⟨_, _, _, a, hy y, hU y, ha⟩
  · intro H U h ϑ hU
    obtain ⟨B, θ, hB, hp, rfl⟩ := v371670 hP hM h1 hD hU
    have h2 : _ ∈ (B : Set C.field) := (hS E C.field (w537204.w395860 E C).1 d t m ht h1 hD hm φ).2 B θ hp H
    rw [hB] at h2
    obtain ⟨a, ha⟩ := h2
    exact ⟨a, by rw [ha, w193802, smul_smul, div_mul_cancel₀ _ (pow_ne_zero m hp.ne)]⟩

end w439130.w893729.w052580
