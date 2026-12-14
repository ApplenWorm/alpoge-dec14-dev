import P.M58238

noncomputable section

namespace w439130.w285463.v861911



section

open CategoryTheory AlgebraicGeometry KaehlerDifferential w919280

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (p : Spec (.of L) ⟶ X)

theorem w214655 {f : X.functionField} {a : L} (h : v230335 p f a) :
    f ∈ w461946 (v586620 p) := by
  obtain ⟨a', h1, -⟩ := h
  exact ⟨a', h1⟩

theorem w117419 {f g : X.functionField} {a b : L} (hf : v230335 p f a)
    (hg : v230335 p g b) :
    v230335 p (f * g) (a * b) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  obtain ⟨b', rfl, rfl⟩ := hg
  exact ⟨a' * b', map_mul _ _ _, map_mul _ _ _⟩

theorem w580562 {f : X.functionField} {a : L} (hf : v230335 p f a) (m : ℕ) :
    v230335 p (f ^ m) (a ^ m) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  exact ⟨a' ^ m, map_pow _ _ _, map_pow _ _ _⟩

theorem w232547 (w776725 : w189488) {f : X.functionField} {a b : L}
    (ha : v230335 p f a) (hb : v230335 p f b) : a = b := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := w776725 X L p
  obtain ⟨h, rfl⟩ := (hψ f a).1 ha
  obtain ⟨h', rfl⟩ := (hψ f b).1 hb
  rfl

theorem w657987 (w776725 : w189488) {f : X.functionField} {a : L} (ha : v230335 p f a)
    (ha0 : a ≠ 0) :
    v230335 p f⁻¹ a⁻¹ := by
  obtain ⟨⟨ψ, hψ, w421116⟩, -⟩ := w776725 X L p
  obtain ⟨h, rfl⟩ := (hψ f _).1 ha
  have hu := (w421116 ⟨f, h⟩).1 ha0
  refine (hψ _ _).2 ⟨hu.2.2, ?_⟩
  have : ψ ⟨f⁻¹, hu.2.2⟩ * ψ ⟨f, h⟩ = 1 := by
    rw [← map_mul, ← map_one ψ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hu.1)
  exact eq_inv_of_mul_eq_one_left this

end

theorem w828729 {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (a : K)
    (ω : Ω[K⁄k]) :
    v440608 k m (a • ω) = a ^ m • v440608 k m ω := by
  unfold v440608
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ => a) (fun _ => ω)]
  simp

theorem w809426 (w776725 : w189488) (w106687 : v476997) (SL : w175935)
    {Φ : w919280} {E : Type} [Field E] (φ : Φ.w233111 E) (m : ℕ) (η : Φ.K) (η' : φ.C.field)
    (y : φ.C.X)
    (κ : φ.C.field) (w336326 : κ ≠ 0) (hκ : v230335 φ.q (Φ.c (φ.i y) / Φ.c (v586620 φ.q)) κ)
    (hη : v230335 φ.q (η / Φ.c (v586620 φ.q) ^ m) η')
    (hreg : η / Φ.c (φ.i y) ^ m ∈ w461946 (φ.i y)) :
    η' * (κ⁻¹) ^ m ∈ w461946 y ∧ ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ φ.C.X) a,
      v586620 p = y → (v230335 (p ≫ φ.i) (η / Φ.c (φ.i y) ^ m) a ↔ v230335 p (η' * (κ⁻¹) ^ m) a) := by
  obtain ⟨-, hR⟩ := w106687 φ.C.X Φ.X φ.i
  obtain ⟨f', w885506, w047177, -, hiff⟩ := hR y _ hreg
  have h1 := (SL Φ (φ.i y)).1
  have h2 := (SL Φ (v586620 φ.q)).1
  have hg : v230335 φ.q (η / Φ.c (φ.i y) ^ m) (η' * (κ⁻¹) ^ m) := by
    have := w117419 _ hη
      (w580562 _ (w657987 _ w776725 hκ w336326) m)
    convert this using 1
    rw [inv_div, div_pow]
    field_simp
  obtain rfl := w232547 _ w776725 w885506 hg
  exact ⟨w047177, hiff⟩

end


theorem w806897 : w355087 := by
  intro G _ w776725 w106687 w863079 w682469 SL w857780 w441269 Φ E _ _ φ x
  obtain ⟨τ, hτ, -⟩ := (G.w438470 E φ.C 0).1 x
  obtain ⟨-, w135782, w887421⟩ := w682469 E φ.C x τ hτ
  obtain ⟨ϑ, w370961⟩ := w857780 Φ E φ
  obtain ⟨w314850, w311874, w516394, hreg, w085608, w029106, e0, he0, w446683⟩ := w441269 Φ E φ ϑ w370961 x.v903378
  obtain ⟨e2, w711373, w512329⟩ := hreg τ w135782
  obtain ⟨e1, w552669, w674246⟩ := w887421 w085608 w029106
  have he : e0 = e1 * e2 := by
    have h := w446683.symm.trans w674246
    rw [w512329, smul_smul] at h
    have h' := smul_left_injective φ.C.field w370961.1 h
    exact mul_right_cancel₀ w311874 (by rw [h']; ring)
  have he1 : e1 ≠ 0 := fun h => he0.1 (by rw [he, h, zero_mul])
  have w441559 : e2 ≠ 0 := fun h => he0.1 (by rw [he, h, mul_zero])
  have w688054 : e2⁻¹ ∈ w461946 x.v903378 := by
    have : e2⁻¹ = e1 * e0⁻¹ := by rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ he1, one_mul]
    rw [this]
    exact mul_mem w552669 he0.2.2
  obtain ⟨⟨ψ, w251723, w465502⟩, -⟩ := w776725 φ.C.X E x.1
  obtain ⟨l, hl⟩ : ∃ l, ψ ⟨e2⁻¹, w688054⟩ = l := ⟨_, rfl⟩
  have w965019 : v230335 x.1 e2⁻¹ l := (w251723 _ _).2 ⟨w688054, hl⟩
  have w308160 : l ≠ 0 :=
    hl ▸ (w465502 ⟨e2⁻¹, w688054⟩).2 ⟨inv_ne_zero w441559, w688054, by rw [inv_inv]; exact w711373⟩
  have hw0 : e2 * w314850 ≠ 0 := mul_ne_zero w441559 w311874
  refine ⟨τ, (e2 * w314850)⁻¹, l, hτ, w308160, ?_, ?_⟩
  · rw [w512329, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact w370961
  intro T m η η' α hT w018422 hα hα0
  have w960908 : v586620 (CategoryTheory.CategoryStruct.comp x.1 φ.i) = φ.i x.v903378 := rfl
  rw [w960908] at hα
  refine ⟨?_, ?_, mul_ne_zero hα0 (pow_ne_zero _ w308160)⟩
  · simp only [w112251, Submodule.mem_iInf]
    intro y hy
    obtain ⟨w901684, w442541, w689731, -, w971534, hfy, w445233, w681325, w715361⟩ := w441269 Φ E φ ϑ w370961 y
    have hR := (w809426 w776725 w106687 SL φ m η η' y w901684 w442541 w689731 w018422
      (hT y hy)).1
    have w440775 : ϑ = (w445233 * w901684)⁻¹ • KaehlerDifferential.D E φ.C.field w971534 := by
      rw [w715361, smul_smul, inv_mul_cancel₀ (mul_ne_zero w681325.1 w442541), one_smul]
    have hs : (η' * (e2 * w314850)⁻¹ ^ m) • v440608 E m (KaehlerDifferential.D E φ.C.field τ)
        = (η' * w901684⁻¹ ^ m * w445233⁻¹ ^ m) • v440608 E m (KaehlerDifferential.D E φ.C.field w971534) := by
      rw [mul_smul, ← w828729, w512329, smul_smul, inv_mul_cancel₀ hw0,
        one_smul, w440775, w828729, smul_smul]
      congr 1
      ring
    rw [hs]
    exact Submodule.subset_span
      ⟨_, mul_mem hR (pow_mem w681325.2.2 m), fun _ => w971534, fun _ => hfy, rfl⟩
  · have hR := w809426 w776725 w106687 SL φ m η η' x.v903378 w314850 w311874 w516394 w018422
      (by have h := w214655 _ hα; rwa [w960908] at h)
    have w573381 := (hR.2 E x.1 α rfl).1 hα
    have w291978 := w117419 _ w573381 (w580562 _ w965019 m)
    refine ((w863079 E φ.C).2.2 x _ _).1 ?_
    convert w291978 using 1
    ring

end w439130.w285463.v861911
