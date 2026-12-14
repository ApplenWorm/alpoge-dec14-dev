module
public import P.M01398
public import P.M25666
public import P.M27308
public import P.M40911
public import P.M43658

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem w197110 {p : ℕ} (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem w024164 (w350212 : w039463) (w931672 : w066765) (w513829 : w871048)
    {p : ℕ} [Fact p.Prime] {A r : ℕ} {b : Fin r → ℍ → ℂ} {ι : Type}
    [Finite ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ) (γ : ι → ℕ → w012249 p)
    (c : Fin r → ι) (hfc : ∀ i, f (c i) = b i) (hsurj : ∀ a, ∃ i, c i = a)
    (w354342 : ∀ a, w935909 p A (f a) fun k => (γ a k : ℂ))
    (hinv : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ)
    (σ : w012249 p ≃+* w012249 p) (u : Equiv.Perm (Fin r)) (l : ι ≃ ι)
    (hl : ∀ a k, σ (γ a k) = γ (l a) k)
    (hlc : ∀ i, l (c i) = c (u i)) (E : Subfield ℂ) (hE : ∀ x ∈ w012249 p, x ∈ E)
    (s : E →+* ℂ) (hs : ∀ x (hx : x ∈ w012249 p), s ⟨x, hE x hx⟩ = σ ⟨x, hx⟩)
    (τ₀ : ℍ) (hb : ∀ i, b i τ₀ ∈ E) (hj : w949631 τ₀ ∈ E) :
    ∃ (τ' : ℍ) (g : SL(2, ℤ)), w949631 τ' = s ⟨w949631 τ₀, hj⟩ ∧
      ∀ i (h : b i (g⁻¹ • τ₀) ∈ E), s ⟨b i (g⁻¹ • τ₀), h⟩ = b (u i) τ' := by
  have := Fintype.ofFinite ι
  have w573381 : ∀ a, f a τ₀ ∈ E := by
    intro a
    obtain ⟨i, rfl⟩ := hsurj a
    rw [hfc]
    exact hb i
  obtain ⟨τ', hτ'⟩ := w513829.1 (s ⟨w949631 τ₀, hj⟩)
  obtain ⟨g, hg⟩ :=
    w234589 w350212 w931672 f γ A w354342 hinv σ l hl E hE s hs τ₀ τ' w573381 hj hτ'
  refine ⟨τ', g, hτ', fun i h => ?_⟩
  have e₁ : f (g • c i) τ₀ = b i (g⁻¹ • τ₀) := by
    rw [← hfc i, ← hinv g (c i) (g⁻¹ • τ₀), smul_inv_smul]
  rw [← hfc (u i), ← hlc, ← hg (c i)]
  exact congrArg s (Subtype.ext e₁.symm)

theorem w076961.w931424 (w350212 : w039463) (w931672 : w066765) (w513829 : w871048)
    {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} {L : Type} [Field L] (ι : L →+* ℂ)
    (hcyc : ∀ x ∈ w012249 p, x ∈ ι.fieldRange) (hL : w076961 t N A r b β n m R)
    (τ₁ τ₂ : ℍ) (hb : ∀ i, b i τ₁ ∈ ι.fieldRange ∧ b i τ₂ ∈ ι.fieldRange) (j₁ j₂ : L)
    (hj₁ : ι j₁ = w949631 τ₁) (hj₂ : ι j₂ = w949631 τ₂) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ τ₁ τ₂) (σ : L →+* ℂ) :
    ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁' τ₂' : ℍ), ψ'.det = t ∧ w949631 τ₁' = σ j₁ ∧
      w949631 τ₂' = σ j₂ ∧ σ ρ = R ψ' τ₁' τ₂' := by
  let s : ι.fieldRange →+* ℂ := σ.comp ι.rangeRestrictFieldEquiv.symm.toRingHom
  have w616628 : ∀ (x : L) (h : ι x ∈ ι.fieldRange), s ⟨ι x, h⟩ = σ x := by
    intro x h
    change σ (ι.rangeRestrictFieldEquiv.symm ⟨ι x, h⟩) = σ x
    congr 1
    apply ι.injective
    exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply ι _
  have w036893 : ∀ (x : L) (z : ℂ) (hz : z ∈ ι.fieldRange), ι x = z → s ⟨z, hz⟩ = σ x := by
    rintro x z hz rfl
    exact w616628 x hz
  obtain ⟨w390176, w617200⟩ := w271300 ι.fieldRange hcyc s
  obtain ⟨u, hu, w895881⟩ := hL.twist w390176
  obtain ⟨ι', _, _, f, γ, c, hfc, -, hsurj, w354342, hinv, hrel⟩ := hL.w940981
  obtain ⟨l, hl, hlc⟩ := hrel w390176 u hu
  have w467859 : w949631 τ₁ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₁, hj₁⟩
  have w837098 : w949631 τ₂ ∈ ι.fieldRange := RingHom.mem_fieldRange.2 ⟨j₂, hj₂⟩
  obtain ⟨τ₁', g₁, w636994, hg₁⟩ := w024164 w350212 w931672 w513829 f γ c hfc hsurj
    w354342 hinv w390176 u l hl hlc ι.fieldRange hcyc s w617200 τ₁ (fun i => (hb i).1) w467859
  obtain ⟨τ₂', g₂, w454639, hg₂⟩ := w024164 w350212 w931672 w513829 f γ c hfc hsurj
    w354342 hinv w390176 u l hl hlc ι.fieldRange hcyc s w617200 τ₂ (fun i => (hb i).2) w837098
  have hψ₁ : (ψ * g₁.1.map ((↑) : ℤ → ZMod p)).det = t := by
    rw [det_mul, w197110, hψ, mul_one]
  set w799676 := (g₂⁻¹).1.map ((↑) : ℤ → ZMod p) * (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) with w456447
  have hψs : w799676.det = t := by
    rw [w456447, det_mul, hψ₁, w197110, one_mul]
  have hR : R ψ τ₁ τ₂ = R w799676 (g₁⁻¹ • τ₁) (g₂⁻¹ • τ₂) := by
    have e₁ := (hL.w635701 ψ g₁ 1 (g₁⁻¹ • τ₁) τ₂ hψ).2
    have e₂ := (hL.w635701 _ 1 g₂⁻¹ (g₁⁻¹ • τ₁) τ₂ hψ₁).1
    rw [smul_inv_smul] at e₁
    rw [e₁, ← e₂]
  obtain ⟨ψ', w342074, hψ'⟩ := w895881 w799676 hψs
  refine ⟨ψ', τ₁', τ₂', w342074, ?_, ?_, ?_⟩
  · rw [w636994]
    exact w036893 j₁ _ w467859 hj₁
  · rw [w454639]
    exact w036893 j₂ _ w837098 hj₂
  have hbx : ∀ (g : SL(2, ℤ)) (τ : ℍ), (∀ i, b i τ ∈ ι.fieldRange) →
      ∀ i, b i (g⁻¹ • τ) ∈ ι.fieldRange := by
    intro g τ h i
    obtain ⟨i', hi'⟩ := hL.w201653 g⁻¹ i
    rw [hi']
    exact h i'
  have w417521 := hbx g₁ τ₁ fun i => (hb i).1
  have w978849 := hbx g₂ τ₂ fun i => (hb i).2
  choose μ hμ using fun i i' => RingHom.mem_fieldRange.1 (hcyc _ (m w799676 i i').2)
  choose α₁ hα₁ using fun i => RingHom.mem_fieldRange.1 (w417521 i)
  choose α₂ hα₂ using fun i => RingHom.mem_fieldRange.1 (w978849 i)
  have key : (n : L) * ρ = ∑ i, ∑ i', μ i i' * α₁ i * α₂ i' := by
    apply ι.injective
    rw [map_mul, map_natCast, hρ, hR, hL.tensor w799676 _ _ hψs]
    simp only [map_sum, map_mul, hμ, hα₁, hα₂]
  have w957338 : ∀ i i', σ (μ i i') = w390176 (m w799676 i i') :=
    fun i i' => (w036893 _ _ (hcyc _ (m w799676 i i').2) (hμ i i')).symm.trans (w617200 _ _)
  have w448495 : ∀ i, σ (α₁ i) = b (u i) τ₁' :=
    fun i => (w036893 _ _ (w417521 i) (hα₁ i)).symm.trans (hg₁ i _)
  have w349929 : ∀ i, σ (α₂ i) = b (u i) τ₂' :=
    fun i => (w036893 _ _ (w978849 i) (hα₂ i)).symm.trans (hg₂ i _)
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast hL.pos.2.ne'
  apply mul_left_cancel₀ hn
  rw [hψ' τ₁' τ₂', ← map_natCast σ n, ← map_mul, key]
  simp only [map_sum, map_mul, w957338, w448495, w349929]

end w387988
