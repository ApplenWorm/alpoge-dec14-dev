import Mathlib
import P.M39599

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003
open Matrix LieModule LieAlgebra w581521.L
open w608183 (w943200 w288919)
open w209888 (w579530 w831843)
open LieAlgebra.IsKilling

section w199970
variable {n : ℕ} (L : w148367 n)

def w019299 (_L : w148367 n) : Type := Fin n → ℂ
instance w019299.w517436 : AddCommGroup (w019299 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance w019299.v144078 : Module ℂ (w019299 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance w019299.v460242 : FiniteDimensional ℂ (w019299 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def w019299.v : w019299 L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance w019299.w797567 : LieRing (w019299 L) :=
  { w019299.w517436 L with
    bracket := fun x y => (w019299.v L).symm (ad L ℂ (w019299.v L x) *ᵥ w019299.v L y)
    add_lie := fun x y z => by
      apply (w019299.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, w512220, add_mulVec]
    lie_add := fun x y z => by
      apply (w019299.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (w019299.v L).injective
      simp only [map_zero, w567354]
    leibniz_lie := fun x y z => by
      apply (w019299.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact v511422 (L := L) _ _ _ }
instance w019299.la : LieAlgebra ℂ (w019299 L) :=
  { w019299.v144078 L with
    lie_smul := fun c x y => by
      apply (w019299.v L).injective
      show w019299.v L ((w019299.v L).symm (ad L ℂ (w019299.v L x) *ᵥ w019299.v L (c • y))) =
        w019299.v L (c • (w019299.v L).symm (ad L ℂ (w019299.v L x) *ᵥ w019299.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem w019299.w059037 (x y : w019299 L) : w019299.v L ⁅x, y⁆ = ad L ℂ (w019299.v L x) *ᵥ w019299.v L y :=
  LinearEquiv.apply_symm_apply _ _

variable {L}
def w682887 (e : w427199 n ℂ) (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) : LieSubalgebra ℂ (w019299 L) where
  carrier := {x | e *ᵥ w019299.v L x = w019299.v L x}
  add_mem' := fun {a b} ha hb => by
    show e *ᵥ w019299.v L (a + b) = w019299.v L (a + b)
    rw [map_add, mulVec_add, ha, hb]
  zero_mem' := by
    show e *ᵥ w019299.v L 0 = w019299.v L 0
    rw [map_zero, mulVec_zero]
  smul_mem' := fun c x hx => by
    show e *ᵥ w019299.v L (c • x) = w019299.v L (c • x)
    rw [map_smul, mulVec_smul, hx]
  lie_mem' := fun {a b} ha hb => by
    show e *ᵥ w019299.v L ⁅a, b⁆ = w019299.v L ⁅a, b⁆
    rw [w019299.w059037, mulVec_mulVec, ← he _ ha, ← mulVec_mulVec, hb]

theorem w682887.v509008 {e : w427199 n ℂ} (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) (x : w019299 L) :
    x ∈ w682887 e he ↔ e *ᵥ w019299.v L x = w019299.v L x := Iff.rfl

theorem v855993.w456259 {e : w427199 n ℂ} (h2 : e * e = e) {x : Fin n → ℂ} (hx : x ∈ LinearMap.range e.mulVecLin) :
    e *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, h2]

theorem v855993.w300714 {e : w427199 n ℂ} {x : Fin n → ℂ} (hx : e *ᵥ x = x) : x ∈ LinearMap.range e.mulVecLin :=
  ⟨x, hx⟩

theorem w682887.v717013 {e : w427199 n ℂ} (hs : w943200 L e) : LieAlgebra.IsSimple ℂ (w682887 e hs.2.2.1) := by
  obtain ⟨h1, -, h3, ⟨a, ha⟩, h5⟩ := hs
  refine ⟨fun I => ?_, ?_⟩
  · let V : Submodule ℂ (Fin n → ℂ) := (I : Submodule ℂ (w682887 e h3)).map ((w019299.v L).toLinearMap ∘ₗ (w682887 e h3).toSubmodule.subtype)
    have hV : V ≤ LinearMap.range e.mulVecLin := by
      rintro _ ⟨x, -, rfl⟩
      exact v855993.w300714 x.2
    have hinv : ∀ b, ∀ y ∈ V, ad L ℂ (e *ᵥ b) *ᵥ y ∈ V := by
      rintro b _ ⟨x, hx, rfl⟩
      have hb : (w019299.v L).symm (e *ᵥ b) ∈ w682887 e h3 := by
        show e *ᵥ w019299.v L ((w019299.v L).symm (e *ᵥ b)) = w019299.v L ((w019299.v L).symm (e *ᵥ b))
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      refine ⟨⁅(⟨_, hb⟩ : w682887 e h3), x⁆, I.lie_mem hx, ?_⟩
      show w019299.v L ⁅(w019299.v L).symm (e *ᵥ b), (x : w019299 L)⁆ = _
      rw [w019299.w059037, LinearEquiv.apply_symm_apply]
      rfl
    rcases h5 V hV hinv with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : w019299.v L x.1 ∈ V := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext ((w019299.v L).injective (by simpa using this))
    · right
      rw [eq_top_iff]
      intro x _
      have : w019299.v L x.1 ∈ V := by rw [h]; exact v855993.w300714 x.2
      obtain ⟨y, hy, hxy⟩ := this
      have : y = x := Subtype.ext ((w019299.v L).injective hxy)
      exact this ▸ hy
  · intro hab
    apply ha
    have key : ∀ u : Fin n → ℂ, ad L ℂ (e *ᵥ a) *ᵥ (e *ᵥ u) = 0 := by
      intro u
      have hx : (w019299.v L).symm (e *ᵥ a) ∈ w682887 e h3 := by
        show e *ᵥ w019299.v L ((w019299.v L).symm (e *ᵥ a)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have hy : (w019299.v L).symm (e *ᵥ u) ∈ w682887 e h3 := by
        show e *ᵥ w019299.v L ((w019299.v L).symm (e *ᵥ u)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have := congrArg (fun z : w682887 e h3 => w019299.v L z.1) (hab.trivial ⟨_, hx⟩ ⟨_, hy⟩)
      simp only [LieSubalgebra.coe_bracket, w019299.w059037, LinearEquiv.apply_symm_apply] at this
      simpa using this
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, key u, zero_mulVec]

theorem v855993.w833695 {A : w427199 n ℂ} (hA : (minpoly ℂ A).Separable) {x : Fin n → ℂ} (h : A *ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hf : Module.End.IsSemisimple (Matrix.toLin' A) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.squarefree
    have := minpoly.aeval ℂ (Matrix.toLin' A)
    rwa [Matrix.minpoly_toLin'] at this
  have hx : x ∈ Module.End.genEigenspace (Matrix.toLin' A) 0 ((2 : ℕ) : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat]
    simpa [pow_two, Matrix.toLin'_apply] using h
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by exact_mod_cast (two_pos : 0 < 2)), Module.End.mem_eigenspace_iff] at hx
  simpa [Matrix.toLin'_apply] using hx

end w199970

section w538095
variable {n : ℕ} {L : w148367 n} {e : w427199 n ℂ} {𝔰 : w579530 n ℂ}

abbrev w593095 (hs : w943200 L e) : LieSubalgebra ℂ (w019299 L) := w682887 e hs.2.2.1

theorem v855993.w216053 (hc : w661643 L e 𝔰) {b : Fin n → ℂ} (hb : b ∈ 𝔰) : e *ᵥ b = b := ((hc.1 b).1 hb).1

def w282524 (hs : w943200 L e) (hc : w661643 L e 𝔰) : LieSubalgebra ℂ (w593095 hs) where
  carrier := {x | w019299.v L x.1 ∈ 𝔰}
  add_mem' := fun {a b} ha hb => by
    change w019299.v L (a.1 + b.1) ∈ 𝔰
    rw [map_add]; exact 𝔰.add_mem ha hb
  zero_mem' := by
    change w019299.v L (0 : w019299 L) ∈ 𝔰
    rw [map_zero]; exact 𝔰.zero_mem
  smul_mem' := fun c x hx => by
    change w019299.v L (c • x.1) ∈ 𝔰
    rw [map_smul]; exact 𝔰.smul_mem c hx
  lie_mem' := fun {a b} ha hb => by
    change w019299.v L ⁅a.1, b.1⁆ ∈ 𝔰
    rw [w019299.w059037, ((hc.1 _).1 hb).2 _ ha]; exact 𝔰.zero_mem

theorem w282524.v509008 (hs : w943200 L e) (hc : w661643 L e 𝔰) (x : w593095 hs) : x ∈ w282524 hs hc ↔ w019299.v L x.1 ∈ 𝔰 := Iff.rfl

instance w282524.w085426 (hs : w943200 L e) (hc : w661643 L e 𝔰) : IsLieAbelian (w282524 hs hc) :=
  ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext
    change ⁅a.1.1, b.1.1⁆ = (0 : w019299 L)
    apply (w019299.v L).injective
    rw [w019299.w059037, ((hc.1 _).1 (show w019299.v L b.1.1 ∈ 𝔰 from b.2)).2 _ (show w019299.v L a.1.1 ∈ 𝔰 from a.2), map_zero]⟩

theorem w282524.w506135 (hs : w943200 L e) (hc : w661643 L e 𝔰) : (w282524 hs hc).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  change w019299.v L x.1 ∈ 𝔰
  have hxf : e *ᵥ w019299.v L x.1 = w019299.v L x.1 := x.2
  refine (hc.1 _).2 ⟨hxf, fun s hs' => ?_⟩
  have w827350 : e *ᵥ s = s := v855993.w216053 hc hs'
  let y : w593095 hs := ⟨(w019299.v L).symm s, by
    change e *ᵥ w019299.v L ((w019299.v L).symm s) = w019299.v L ((w019299.v L).symm s)
    rw [LinearEquiv.apply_symm_apply]; exact w827350⟩
  have hy : y ∈ w282524 hs hc := by
    change w019299.v L ((w019299.v L).symm s) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hs'
  have h1 : ad L ℂ s *ᵥ w019299.v L x.1 ∈ 𝔰 := by
    have := hx y hy
    change w019299.v L ⁅x.1, (w019299.v L).symm s⁆ ∈ 𝔰 at this
    rw [w019299.w059037, LinearEquiv.apply_symm_apply, w605519] at this
    simpa using 𝔰.neg_mem this
  have hA : ∀ v, (ad L ℂ s * e) *ᵥ v = ad L ℂ s *ᵥ (e *ᵥ v) := fun v => (mulVec_mulVec _ _ _).symm
  have h2 : (ad L ℂ s * e) *ᵥ ((ad L ℂ s * e) *ᵥ w019299.v L x.1) = 0 := by
    rw [hA, hA, hxf, v855993.w216053 hc h1, ((hc.1 _).1 h1).2 s hs']
  have h3 := v855993.w833695 (hc.2 s hs') h2
  rwa [hA, hxf] at h3

theorem v855993.w648953 (hs : w943200 L e) (hc : w661643 L e 𝔰) (h : w282524 hs hc) (z : ℂ) (W : w593095 hs) (hW : W ≠ 0)
    (hz : ⁅(h : w593095 hs), W⁆ = z • W) : ∃ χ : Weight ℂ (w282524 hs hc) (w593095 hs), χ h = z := by
  haveI := w682887.v717013 hs
  haveI := w282524.w506135 hs hc
  by_contra w713276
  push Not at w713276
  have hmem : W ∈ genWeightSpaceOf (w593095 hs) z h := by
    rw [mem_genWeightSpaceOf]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieSubalgebra.coe_bracket_of_module, hz, sub_self]
  have htop : (⊤ : LieSubmodule ℂ (w282524 hs hc) (w593095 hs)) ≤
      ⨆ μ, ⨆ (_ : μ ≠ z), genWeightSpaceOf (w593095 hs) μ h := by
    rw [← iSup_genWeightSpace_eq_top']
    exact iSup_le fun χ => le_trans (genWeightSpace_le_genWeightSpaceOf (w593095 hs) h χ)
      (le_iSup₂_of_le (χ h) (w713276 χ) le_rfl)
  have hd := iSupIndep_genWeightSpaceOf (R := ℂ) (L := w282524 hs hc) (M := w593095 hs) h z
  have h0 : W ∈ (⊥ : LieSubmodule ℂ (w282524 hs hc) (w593095 hs)) :=
    hd.le_bot ((LieSubmodule.mem_inf _ _ _).2 ⟨hmem, htop (LieSubmodule.mem_top W)⟩)
  exact hW ((LieSubmodule.mem_bot W).1 h0)

theorem v855993.w571014 (hs : w943200 L e) (hc : w661643 L e 𝔰) [LieAlgebra.IsSimple ℂ (w593095 hs)] [(w282524 hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (w282524 hs hc) (w593095 hs)) :
    w019299.v L ((coroot α : w282524 hs hc) : w593095 hs).1 ∈ v728589 L e 𝔰 := by
  refine ⟨(coroot α).2, fun z hz => ?_⟩
  have hcf : e *ᵥ w019299.v L ((coroot α : w282524 hs hc) : w593095 hs).1 = w019299.v L ((coroot α : w282524 hs hc) : w593095 hs).1 :=
    ((coroot α : w282524 hs hc) : w593095 hs).2
  set c := w019299.v L ((coroot α : w282524 hs hc) : w593095 hs).1 with w839225
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 : (ad L ℂ c * e) *ᵥ w = z • w := by simpa [Matrix.toLin'_apply] using hw.apply_eq_smul
  by_cases w333658 : z = 0
  · exact ⟨0, by simp [w333658]⟩
  have hwe : e *ᵥ w = w := by
    have hww : w = z⁻¹ • ((ad L ℂ c * e) *ᵥ w) := by rw [hw1, smul_smul, inv_mul_cancel₀ w333658, one_smul]
    rw [hww, mulVec_smul, mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 c hcf, mul_assoc, hs.1]
  let W : w593095 hs := ⟨(w019299.v L).symm w, by
    change e *ᵥ w019299.v L ((w019299.v L).symm w) = w019299.v L ((w019299.v L).symm w)
    rw [LinearEquiv.apply_symm_apply]; exact hwe⟩
  have hW : W ≠ 0 := by
    intro h0
    apply hw.2
    have := congrArg (fun x : w593095 hs => w019299.v L x.1) h0
    simpa [W] using this
  have hb : ⁅((coroot α : w282524 hs hc) : w593095 hs), W⁆ = z • W := by
    apply Subtype.ext
    apply (w019299.v L).injective
    change w019299.v L ⁅((coroot α : w282524 hs hc) : w593095 hs).1, (w019299.v L).symm w⁆ = w019299.v L (z • (w019299.v L).symm w)
    rw [w019299.w059037, map_smul, LinearEquiv.apply_symm_apply, ← w839225, ← hw1, ← mulVec_mulVec, hwe]
  obtain ⟨χ, hχ⟩ := v855993.w648953 hs hc (coroot α) z W hW hb
  refine ⟨(chainLength α χ - 2 * chainTopCoeff α χ : ℤ), ?_⟩
  rw [← hχ, apply_coroot_eq_cast']
  push_cast; rfl

theorem v855993.v814383 (hs : w943200 L e) (hc : w661643 L e 𝔰) : 𝔰 ≤ Submodule.span ℂ (v728589 L e 𝔰) := by
  haveI := w682887.v717013 hs
  haveI := w282524.w506135 hs hc
  intro t ht
  have htf : e *ᵥ t = t := v855993.w216053 hc ht
  let t' : w282524 hs hc := ⟨⟨(w019299.v L).symm t, by
    change e *ᵥ w019299.v L ((w019299.v L).symm t) = w019299.v L ((w019299.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change w019299.v L ((w019299.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have h1 : t' ∈ Submodule.span ℂ (Set.range (rootSystem (w282524 hs hc)).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]; exact Submodule.mem_top
  let f : w282524 hs hc →ₗ[ℂ] Fin n → ℂ :=
    (w019299.v L).toLinearMap ∘ₗ (w593095 hs).toSubmodule.subtype ∘ₗ (w282524 hs hc).toSubmodule.subtype
  have h2 := Submodule.apply_mem_span_image_of_mem_span f h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  exact v855993.w571014 hs hc α.1

end w538095

section w265706
variable {n : ℕ} {L : w148367 n} {e : w427199 n ℂ} {𝔰 : w579530 n ℂ}

def w649415 (L : w148367 n) (e g : w427199 n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧
  ∀ a b : Fin n → ℂ, e *ᵥ a = a → e *ᵥ b = b → g *ᵥ (ad L ℂ a *ᵥ b) = ad L ℂ (g *ᵥ a) *ᵥ (g *ᵥ b)

theorem w649415.w115618 {g : w427199 n ℂ} (hg : w939421 L e g) : w649415 L e g := by
  refine ⟨hg.1, hg.2.1, fun a b ha hb => ?_⟩
  have := congrArg (· *ᵥ b) (hg.2.2 a)
  simp only [← mulVec_mulVec] at this
  rwa [ha, hb] at this

theorem w649415.v122109 : w649415 L e 1 := ⟨isUnit_one, by rw [one_mul, mul_one], fun a b _ _ => by simp only [one_mulVec]⟩

theorem w649415.mul {g g' : w427199 n ℂ} (h : w649415 L e g) (h' : w649415 L e g') : w649415 L e (g * g') := by
  refine ⟨h.1.mul h'.1, by rw [mul_assoc, h'.2.1, ← mul_assoc, h.2.1, mul_assoc], fun a b ha hb => ?_⟩
  have ha' : e *ᵥ (g' *ᵥ a) = g' *ᵥ a := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, ha]
  have hb' : e *ᵥ (g' *ᵥ b) = g' *ᵥ b := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, hb]
  calc (g * g') *ᵥ (ad L ℂ a *ᵥ b) = g *ᵥ (g' *ᵥ (ad L ℂ a *ᵥ b)) := (mulVec_mulVec _ _ _).symm
    _ = g *ᵥ (ad L ℂ (g' *ᵥ a) *ᵥ (g' *ᵥ b)) := by rw [h'.2.2 a b ha hb]
    _ = ad L ℂ (g *ᵥ (g' *ᵥ a)) *ᵥ (g *ᵥ (g' *ᵥ b)) := h.2.2 _ _ ha' hb'
    _ = ad L ℂ ((g * g') *ᵥ a) *ᵥ ((g * g') *ᵥ b) := by
      rw [← mulVec_mulVec (M := g) (N := g') a, ← mulVec_mulVec (M := g) (N := g') b]

theorem w649415.w078907 {g : w427199 n ℂ} (hg : g ∈ w300119 L e) : w649415 L e g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact w649415.w115618 hx.1
  | one => exact w649415.v122109
  | mul x y _ _ hx hy => exact hx.mul hy

theorem w649415.v308409 {g : w427199 n ℂ} (h : w649415 L e g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ * e = e * g⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det g).1 h.1
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨h1, h2, ?_⟩
  calc g⁻¹ * e = g⁻¹ * e * (g * g⁻¹) := by rw [h1, mul_one]
    _ = g⁻¹ * (g * e) * g⁻¹ := by rw [h.2.1]; simp only [mul_assoc]
    _ = e * g⁻¹ := by rw [← mul_assoc g⁻¹ g e, h2, one_mul]

theorem v855993.v233583 {g : w427199 n ℂ} (hp : w649415 L e g) {a b : Fin n → ℂ} (ha : e *ᵥ a = a) (hb : e *ᵥ b = b) :
    ad L ℂ a *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ (ad L ℂ (g *ᵥ a) *ᵥ b) := by
  obtain ⟨h1, h2, h3⟩ := hp.v308409
  have hb' : e *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ b := by rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, hb]
  have := hp.2.2 a _ ha hb'
  rw [mulVec_mulVec (M := g) (N := g⁻¹), h1, one_mulVec] at this
  rw [← this, mulVec_mulVec (M := g⁻¹) (N := g), h2, one_mulVec]

def v855993.v080706 (hs : w943200 L e) (hc : w661643 L e 𝔰) (ω : w427199 n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : w282524 hs hc) : w282524 hs hc :=
  ⟨⟨(w019299.v L).symm (ω *ᵥ w019299.v L h.1.1), by
    change e *ᵥ w019299.v L ((w019299.v L).symm (ω *ᵥ w019299.v L h.1.1)) = w019299.v L ((w019299.v L).symm (ω *ᵥ w019299.v L h.1.1))
    rw [LinearEquiv.apply_symm_apply]; exact v855993.w216053 hc (hω _ h.2)⟩, by
    change w019299.v L ((w019299.v L).symm (ω *ᵥ w019299.v L h.1.1)) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hω _ h.2⟩

theorem v855993.w952064 (hs : w943200 L e) (hc : w661643 L e 𝔰) (ω : w427199 n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : w282524 hs hc) :
    w019299.v L (v855993.v080706 hs hc ω hω h).1.1 = ω *ᵥ w019299.v L h.1.1 := LinearEquiv.apply_symm_apply _ _

def v855993.v858588 (hs : w943200 L e) (g : w427199 n ℂ) (hg : g * e = e * g) : w593095 hs →ₗ[ℂ] w593095 hs where
  toFun x := ⟨(w019299.v L).symm (g *ᵥ w019299.v L x.1), by
    change e *ᵥ w019299.v L ((w019299.v L).symm (g *ᵥ w019299.v L x.1)) = w019299.v L ((w019299.v L).symm (g *ᵥ w019299.v L x.1))
    rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, ← hg, ← mulVec_mulVec,
      (show e *ᵥ w019299.v L x.1 = w019299.v L x.1 from x.2)]⟩
  map_add' x y := by
    apply Subtype.ext
    change (w019299.v L).symm (g *ᵥ w019299.v L (x.1 + y.1)) =
      (w019299.v L).symm (g *ᵥ w019299.v L x.1) + (w019299.v L).symm (g *ᵥ w019299.v L y.1)
    rw [map_add, mulVec_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (w019299.v L).symm (g *ᵥ w019299.v L (c • x.1)) = c • (w019299.v L).symm (g *ᵥ w019299.v L x.1)
    rw [map_smul, mulVec_smul, map_smul]

theorem v855993.w216754 (hs : w943200 L e) (g : w427199 n ℂ) (hg : g * e = e * g) (x : w593095 hs) :
    w019299.v L (v855993.v858588 hs g hg x).1 = g *ᵥ w019299.v L x.1 := LinearEquiv.apply_symm_apply _ _

def v855993.w965897 (hs : w943200 L e) (hc : w661643 L e 𝔰) [(w282524 hs hc).IsCartanSubalgebra] (g : w427199 n ℂ) (hp : w649415 L e g)
    (hω : ∀ t ∈ 𝔰, g *ᵥ t ∈ 𝔰) (χ : Weight ℂ (w282524 hs hc) (w593095 hs)) : Weight ℂ (w282524 hs hc) (w593095 hs) where
  toFun h := χ (v855993.v080706 hs hc g hω h)
  genWeightSpace_ne_bot' := by
    obtain ⟨v, w573381, w961853⟩ := χ.exists_ne_zero
    obtain ⟨h1, h2, h3⟩ := hp.v308409
    intro hbot
    have hmem : v855993.v858588 hs g⁻¹ h3 v ∈ genWeightSpace (w593095 hs) (fun h => χ (v855993.v080706 hs hc g hω h)) := by
      rw [mem_genWeightSpace]
      intro h
      obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).1 w573381 (v855993.v080706 hs hc g hω h)
      refine ⟨k, ?_⟩
      have hcomm : (toEnd ℂ (w282524 hs hc) (w593095 hs) h - χ (v855993.v080706 hs hc g hω h) • 1) ∘ₗ v855993.v858588 hs g⁻¹ h3 =
          v855993.v858588 hs g⁻¹ h3 ∘ₗ (toEnd ℂ (w282524 hs hc) (w593095 hs) (v855993.v080706 hs hc g hω h) - χ (v855993.v080706 hs hc g hω h) • 1) := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change ad L ℂ (w019299.v L h.1.1) *ᵥ (g⁻¹ *ᵥ w019299.v L x.1) - χ (v855993.v080706 hs hc g hω h) • (g⁻¹ *ᵥ w019299.v L x.1) =
          g⁻¹ *ᵥ (ad L ℂ (g *ᵥ w019299.v L h.1.1) *ᵥ w019299.v L x.1 - χ (v855993.v080706 hs hc g hω h) • w019299.v L x.1)
        rw [mulVec_sub, mulVec_smul, v855993.v233583 hp (show e *ᵥ w019299.v L h.1.1 = w019299.v L h.1.1 from h.1.2)
          (show e *ᵥ w019299.v L x.1 = w019299.v L x.1 from x.2)]
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm k) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at this
      exact this
    rw [hbot, LieSubmodule.mem_bot] at hmem
    apply w961853
    have hh : g *ᵥ w019299.v L (v855993.v858588 hs g⁻¹ h3 v).1 = g *ᵥ w019299.v L (0 : w593095 hs).1 := by rw [hmem]
    rw [v855993.w216754, mulVec_mulVec, h1, one_mulVec] at hh
    apply Subtype.ext
    apply (w019299.v L).injective
    rw [hh]
    change g *ᵥ w019299.v L (0 : w019299 L) = w019299.v L (0 : w019299 L)
    rw [map_zero, mulVec_zero]

theorem v855993.det (hs : w943200 L e) (hc : w661643 L e 𝔰) [LieAlgebra.IsSimple ℂ (w593095 hs)] [(w282524 hs hc).IsCartanSubalgebra]
    (ω₁ ω₂ : w427199 n ℂ) (h₁ : ∀ t ∈ 𝔰, ω₁ *ᵥ t ∈ 𝔰) (h₂ : ∀ t ∈ 𝔰, ω₂ *ᵥ t ∈ 𝔰)
    (h : ∀ (χ : Weight ℂ (w282524 hs hc) (w593095 hs)) (t : w282524 hs hc), χ (v855993.v080706 hs hc ω₁ h₁ t) = χ (v855993.v080706 hs hc ω₂ h₂ t)) :
    ∀ b ∈ 𝔰, ω₁ *ᵥ b = ω₂ *ᵥ b := by
  intro b hb
  have hbf : e *ᵥ b = b := v855993.w216053 hc hb
  let t : w282524 hs hc := ⟨⟨(w019299.v L).symm b, by
    change e *ᵥ w019299.v L ((w019299.v L).symm b) = w019299.v L ((w019299.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hbf⟩, by
    change w019299.v L ((w019299.v L).symm b) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have w264725 : ∀ f : Module.Dual ℂ (w282524 hs hc), f (v855993.v080706 hs hc ω₁ h₁ t - v855993.v080706 hs hc ω₂ h₂ t) = 0 := by
    intro f
    have hf : f ∈ Submodule.span ℂ (Set.range (Weight.toLinear ℂ (w282524 hs hc) (w593095 hs))) := by
      rw [span_weight_eq_top]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [map_sub, Weight.toLinear_apply, Weight.toLinear_apply, h χ t, sub_self]
    | zero => exact LinearMap.zero_apply _
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  have hd := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 w264725
  have := congrArg (fun x : w282524 hs hc => w019299.v L x.1.1) (sub_eq_zero.1 hd)
  simp only [v855993.w952064] at this
  rwa [show w019299.v L t.1.1 = b from LinearEquiv.apply_symm_apply _ _] at this

theorem v855993.w754841 {k m : ℕ} (h : k ≤ m) : k ^ k ≤ m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.le_zero.1 h]
  · exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right hm h)

theorem v855993.card (hs : w943200 L e) (hc : w661643 L e 𝔰) [LieAlgebra.IsSimple ℂ (w593095 hs)] [(w282524 hs hc).IsCartanSubalgebra] :
    Fintype.card (Weight ℂ (w282524 hs hc) (w593095 hs)) ≤ n := by
  classical
  have hind : iSupIndep fun χ : Weight ℂ (w282524 hs hc) (w593095 hs) =>
      (genWeightSpace (w593095 hs) χ : Submodule ℂ (w593095 hs)) :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' ℂ (w282524 hs hc) (w593095 hs))
  have h1 := hind.subtype_ne_bot_le_finrank
  have h2 : Fintype.card (Weight ℂ (w282524 hs hc) (w593095 hs)) ≤
      Fintype.card {χ : Weight ℂ (w282524 hs hc) (w593095 hs) // (genWeightSpace (w593095 hs) χ : Submodule ℂ (w593095 hs)) ≠ ⊥} :=
    Fintype.card_le_of_injective (fun χ => ⟨χ, by simpa using χ.genWeightSpace_ne_bot⟩)
      (fun a b hab => by simpa using congrArg Subtype.val hab)
  have h3 : Module.finrank ℂ (w593095 hs) ≤ n :=
    calc Module.finrank ℂ (w593095 hs) ≤ Module.finrank ℂ (w019299 L) := Submodule.finrank_le (w593095 hs).toSubmodule
      _ = n := Module.finrank_fin_fun ℂ
  omega

theorem v855993.fin (hs : w943200 L e) (hc : w661643 L e 𝔰) : ∃ s : Finset (w427199 n ℂ), s.card ≤ n ^ n ∧ ↑s ⊆ w247045 L e 𝔰 ∧
    ∀ ω ∈ w247045 L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b := by
  classical
  haveI := w682887.v717013 hs
  haveI := w282524.w506135 hs hc
  have hmaps : ∀ ω ∈ w247045 L e 𝔰, ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰 := fun ω hω t ht => by
    rw [← hω.2]; exact Submodule.mem_map_of_mem ht
  let R : {ω // ω ∈ w247045 L e 𝔰} → (Weight ℂ (w282524 hs hc) (w593095 hs) → Weight ℂ (w282524 hs hc) (w593095 hs)) := fun ω =>
    v855993.w965897 hs hc ω.1 (w649415.w078907 ω.2.1) (hmaps ω.1 ω.2)
  let pick : (Weight ℂ (w282524 hs hc) (w593095 hs) → Weight ℂ (w282524 hs hc) (w593095 hs)) → w427199 n ℂ := fun τ =>
    if hτ : ∃ ω, R ω = τ then hτ.choose.1 else 1
  have h1 : (1 : w427199 n ℂ) ∈ w247045 L e 𝔰 := ⟨(w300119 L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have w816570 : ∀ τ, pick τ ∈ w247045 L e 𝔰 := fun τ => by
    simp only [pick]
    split_ifs with hτ
    exacts [hτ.choose.2, h1]
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · calc (Finset.univ.image pick).card
        ≤ (Finset.univ : Finset (Weight ℂ (w282524 hs hc) (w593095 hs) → Weight ℂ (w282524 hs hc) (w593095 hs))).card :=
          Finset.card_image_le
      _ = Fintype.card (Weight ℂ (w282524 hs hc) (w593095 hs)) ^ Fintype.card (Weight ℂ (w282524 hs hc) (w593095 hs)) := by
          rw [Finset.card_univ, Fintype.card_fun]
      _ ≤ n ^ n := v855993.w754841 (v855993.card hs hc)
  · intro ω hω
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hω
    exact w816570 τ
  · intro ω hω
    refine ⟨pick (R ⟨ω, hω⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hex : ∃ ω', R ω' = R ⟨ω, hω⟩ := ⟨⟨ω, hω⟩, rfl⟩
    have hp : pick (R ⟨ω, hω⟩) = hex.choose.1 := by
      simp only [pick]
      rw [dif_pos hex]
    have hR : R hex.choose = R ⟨ω, hω⟩ := hex.choose_spec
    rw [hp]
    exact v855993.det hs hc ω hex.choose.1 (hmaps ω hω) (hmaps _ hex.choose.2)
      (fun χ t => (congrArg (fun f => (f χ : Weight ℂ (w282524 hs hc) (w593095 hs)) t) hR).symm)

end w265706

section w088272
variable {n : ℕ} {L : w148367 n} {e : w427199 n ℂ}

instance w019299.w129134 (L : w148367 n) : Module ℚ (w019299 L) := inferInstanceAs (Module ℚ (Fin n → ℂ))
instance w019299.tow (L : w148367 n) : IsScalarTower ℚ ℂ (w019299 L) := inferInstanceAs (IsScalarTower ℚ ℂ (Fin n → ℂ))

theorem v855993.w831292 {N : w427199 n ℂ} {k j : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (w573381 : (N ^ j) *ᵥ v = 0) :
    IsNilpotent.exp N *ᵥ v = ∑ i ∈ Finset.range j, ((i.factorial : ℚ)⁻¹ • (N ^ i *ᵥ v)) := by
  have hK : N ^ (k + j) = 0 := by rw [pow_add, hN, zero_mul]
  rw [IsNilpotent.exp_eq_sum hK, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left j k)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [← Nat.sub_add_cancel hi, pow_add, ← mulVec_mulVec, w573381, mulVec_zero, smul_zero]

theorem v855993.w309563 {N : w427199 n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (w573381 : N *ᵥ (N *ᵥ v) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v := by
  rw [v855993.w831292 hN (j := 2) (by rw [pow_two, ← mulVec_mulVec, w573381])]
  simp [Finset.sum_range_succ]

theorem v855993.w755921 (x : Fin n → ℂ) : ((2 : ℚ)⁻¹) • x = (1 / 2 : ℂ) • x := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]; norm_num

theorem v855993.w973833 {N : w427199 n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (w573381 : N *ᵥ (N *ᵥ (N *ᵥ v)) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v + (1 / 2 : ℂ) • (N *ᵥ (N *ᵥ v)) := by
  rw [v855993.w831292 hN (j := 3) (by rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, w573381])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mulVec, pow_two,
    ← mulVec_mulVec]
  rw [← v855993.w755921]
  norm_num [Nat.factorial]

theorem v855993.w449977 {N : w427199 n ℂ} (h : N * e = e * N) : IsNilpotent.exp N * e = e * IsNilpotent.exp N := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_left h i).eq]

theorem v855993.w245670 {N : w427199 n ℂ} (hN : IsNilpotent N) : w447817 (IsNilpotent.exp N) := by
  have w217862 : ∀ z ∈ spectrum ℂ (IsNilpotent.exp N), z = 1 := by
    intro z hz
    by_contra h1
    rw [spectrum.mem_iff] at hz
    apply hz
    have hn : IsNilpotent (-(IsNilpotent.exp N - 1)) := (IsNilpotent.isNilpotent_exp_sub_one hN).neg
    have heq : algebraMap ℂ (w427199 n ℂ) z - IsNilpotent.exp N =
        algebraMap ℂ (w427199 n ℂ) (z - 1) + -(IsNilpotent.exp N - 1) := by
      rw [map_sub, map_one]; abel
    rw [heq]
    exact hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 h1)).map _)
      (Algebra.commutes (z - 1) _).symm
  intro z hz _
  have hle : Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ (IsNilpotent.exp N)} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    intro u hu
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    exact Units.ext (by simpa using w217862 _ hu)
  exact Subgroup.mem_bot.1 (hle hz)

theorem v855993.w837216 {g : w427199 n ℂ} (he : e * e = e) (hp : w649415 L e g) : w939421 L e g := by
  refine ⟨hp.1, hp.2.1, fun x => ?_⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have h2 : e *ᵥ (e *ᵥ u) = e *ᵥ u := by rw [mulVec_mulVec, he]
  exact hp.2.2 _ _ h1 h2

end w088272

section w979000
variable {n : ℕ} {L : w148367 n} {e : w427199 n ℂ}

def v855993.w107538 (hs : w943200 L e) (x : w593095 hs) : LieDerivation ℂ (w593095 hs) (w593095 hs) :=
  { toLinearMap := LieAlgebra.ad ℂ (w593095 hs) x
    leibniz' := fun a b => by
      simp only [LieAlgebra.ad_apply]
      rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
      abel }

theorem v855993.w857491 (hs : w943200 L e) (x w : w593095 hs) (i : ℕ) :
    (ad L ℂ (w019299.v L x.1) * e) ^ i *ᵥ w019299.v L w.1 = w019299.v L (((LieAlgebra.ad ℂ (w593095 hs) x) ^ i) w).1 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    have h1 : (ad L ℂ (w019299.v L x.1) * e) *ᵥ w019299.v L w.1 = w019299.v L ((LieAlgebra.ad ℂ (w593095 hs) x) w).1 := by
      rw [← mulVec_mulVec, (show e *ᵥ w019299.v L w.1 = w019299.v L w.1 from w.2), LieAlgebra.ad_apply]
      exact (w019299.w059037 L x.1 w.1).symm
    rw [pow_succ, ← mulVec_mulVec, h1, ih, pow_succ, Module.End.mul_apply]

theorem v855993.w448213 (hs : w943200 L e) (x : w593095 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (w593095 hs) x)) :
    IsNilpotent (ad L ℂ (w019299.v L x.1) * e) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k + 1, Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec, pow_succ, ← mulVec_mulVec]
  have hmem : e *ᵥ ((ad L ℂ (w019299.v L x.1) * e) *ᵥ u) = (ad L ℂ (w019299.v L x.1) * e) *ᵥ u := by
    rw [mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  let w : w593095 hs := ⟨(w019299.v L).symm ((ad L ℂ (w019299.v L x.1) * e) *ᵥ u), by
    change e *ᵥ w019299.v L ((w019299.v L).symm _) = w019299.v L ((w019299.v L).symm _)
    rw [LinearEquiv.apply_symm_apply]; exact hmem⟩
  have := v855993.w857491 hs x w k
  rw [hk, LinearMap.zero_apply,
    show w019299.v L w.1 = (ad L ℂ (w019299.v L x.1) * e) *ᵥ u from LinearEquiv.apply_symm_apply _ _] at this
  rw [this]
  change w019299.v L (0 : w019299 L) = 0
  exact map_zero _

theorem v855993.w638194 (hs : w943200 L e) (x w : w593095 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (w593095 hs) x)) :
    IsNilpotent.exp (ad L ℂ (w019299.v L x.1) * e) *ᵥ w019299.v L w.1 =
      w019299.v L ((IsNilpotent.exp (LieAlgebra.ad ℂ (w593095 hs) x)) w).1 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := v855993.w448213 hs x ⟨k, hk⟩
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m k) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m k) hk), Matrix.sum_mulVec, LinearMap.sum_apply]
  let ι : w593095 hs →ₗ[ℂ] Fin n → ℂ := (w019299.v L).toLinearMap ∘ₗ (w593095 hs).toSubmodule.subtype
  change _ = ι _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, v855993.w857491, LinearMap.smul_apply, map_rat_smul]
  rfl

theorem v855993.w837148 (hs : w943200 L e) (x : w593095 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (w593095 hs) x)) :
    w649415 L e (IsNilpotent.exp (ad L ℂ (w019299.v L x.1) * e)) := by
  have hN := v855993.w448213 hs x hx
  have hc : (ad L ℂ (w019299.v L x.1) * e) * e = e * (ad L ℂ (w019299.v L x.1) * e) := by
    rw [mul_assoc, hs.1, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  refine ⟨IsNilpotent.isUnit_exp hN, v855993.w449977 hc, fun a b ha hb => ?_⟩
  let a' : w593095 hs := ⟨(w019299.v L).symm a, by
    change e *ᵥ w019299.v L ((w019299.v L).symm a) = w019299.v L ((w019299.v L).symm a)
    rw [LinearEquiv.apply_symm_apply]; exact ha⟩
  let b' : w593095 hs := ⟨(w019299.v L).symm b, by
    change e *ᵥ w019299.v L ((w019299.v L).symm b) = w019299.v L ((w019299.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have w986238 : w019299.v L a'.1 = a := LinearEquiv.apply_symm_apply _ _
  have w779527 : w019299.v L b'.1 = b := LinearEquiv.apply_symm_apply _ _
  have e1 : ad L ℂ a *ᵥ b = w019299.v L ⁅a', b'⁆.1 := by
    rw [← w986238, ← w779527]; exact (w019299.w059037 L a'.1 b'.1).symm
  have key : IsNilpotent.exp (LieAlgebra.ad ℂ (w593095 hs) x) ⁅a', b'⁆ =
      ⁅IsNilpotent.exp (LieAlgebra.ad ℂ (w593095 hs) x) a', IsNilpotent.exp (LieAlgebra.ad ℂ (w593095 hs) x) b'⁆ := by
    have := (LieDerivation.exp (v855993.w107538 hs x) hx).map_lie a' b'
    exact this
  rw [e1, v855993.w638194 hs x _ hx, key]
  conv_rhs => rw [← w986238, ← w779527, v855993.w638194 hs x _ hx, v855993.w638194 hs x _ hx]
  exact w019299.w059037 L _ _

end w979000

section w930887
variable {n : ℕ} {L : w148367 n} {e : w427199 n ℂ} {𝔰 : w579530 n ℂ}

theorem v855993.w083238 {N₁ N₂ : w427199 n ℂ} {k₁ k₂ : ℕ} (h₁ : N₁ ^ k₁ = 0) (h₂ : N₂ ^ k₂ = 0) {t E F h : Fin n → ℂ} (a : ℂ)
    (p₁ : N₁ *ᵥ t = -(a • E)) (p₂ : N₁ *ᵥ E = 0) (p₃ : N₁ *ᵥ h = -(2 • E))
    (q₁ : N₂ *ᵥ t = -(a • F)) (q₂ : N₂ *ᵥ F = 0) (q₃ : N₂ *ᵥ E = h) (w979212 : N₂ *ᵥ h = -(2 • F)) :
    (IsNilpotent.exp N₁ * IsNilpotent.exp N₂ * IsNilpotent.exp N₁) *ᵥ t = t - a • h := by
  rw [two_nsmul] at p₃ w979212
  have w191025 : IsNilpotent.exp N₁ *ᵥ t = t - a • E := by
    rw [v855993.w309563 h₁ (by rw [p₁, mulVec_neg, mulVec_smul, p₂, smul_zero, neg_zero]), p₁]; module
  have w349534 : IsNilpotent.exp N₁ *ᵥ E = E := by
    rw [v855993.w309563 h₁ (by rw [p₂, mulVec_zero]), p₂, add_zero]
  have w433693 : IsNilpotent.exp N₁ *ᵥ h = h - 2 • E := by
    rw [v855993.w309563 h₁ (by rw [p₃, mulVec_neg, mulVec_add, p₂, add_zero, neg_zero]), p₃]; module
  have w967521 : IsNilpotent.exp N₂ *ᵥ t = t - a • F := by
    rw [v855993.w309563 h₂ (by rw [q₁, mulVec_neg, mulVec_smul, q₂, smul_zero, neg_zero]), q₁]; module
  have w957284 : IsNilpotent.exp N₂ *ᵥ E = E + h - F := by
    rw [v855993.w973833 h₂ (by rw [q₃, w979212, mulVec_neg, mulVec_add, q₂, add_zero, neg_zero]), q₃, w979212]; module
  rw [← mulVec_mulVec, ← mulVec_mulVec, w191025, mulVec_sub, mulVec_smul, w967521, w957284]
  have : t - a • F - a • (E + h - F) = t - a • E - a • h := by module
  rw [this, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, w191025, w349534, w433693]
  module

theorem v855993.v419109 (hs : w943200 L e) (hc : w661643 L e 𝔰) [LieAlgebra.IsSimple ℂ (w593095 hs)] [(w282524 hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (w282524 hs hc) (w593095 hs)) (hα : α.IsNonZero) :
    ∃ g ∈ w247045 L e 𝔰, ∀ t' : w282524 hs hc, g *ᵥ w019299.v L t'.1.1 =
      w019299.v L (t' - α t' • coroot α : w282524 hs hc).1.1 := by
  obtain ⟨h, E, F, ht, hE, hF⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have w270960 : h = ((coroot α : w282524 hs hc) : w593095 hs) := ht.h_eq_coroot hα hE hF
  have hα0 : (α : w282524 hs hc → ℂ) ≠ 0 := hα
  have hα1 : ((-α : Weight ℂ (w282524 hs hc) (w593095 hs)) : w282524 hs hc → ℂ) ≠ 0 := by
    intro h0; apply hα0; funext x; have := congrFun h0 x; simpa using this
  have w425667 : IsNilpotent (LieAlgebra.ad ℂ (w593095 hs) E) := isNilpotent_ad_of_mem_rootSpace (w282524 hs hc) hα0 hE
  have hF' : -F ∈ rootSpace (w282524 hs hc) (-α : Weight ℂ (w282524 hs hc) (w593095 hs)) := neg_mem hF
  have w484146 : IsNilpotent (LieAlgebra.ad ℂ (w593095 hs) (-F)) := isNilpotent_ad_of_mem_rootSpace (w282524 hs hc) hα1 hF'
  let ι : w593095 hs →ₗ[ℂ] Fin n → ℂ := (w019299.v L).toLinearMap ∘ₗ (w593095 hs).toSubmodule.subtype
  have hN : ∀ x y : w593095 hs, (ad L ℂ (w019299.v L x.1) * e) *ᵥ ι y = ι ⁅x, y⁆ := fun x y => by
    have := v855993.w857491 hs x y 1
    rw [pow_one, pow_one, LieAlgebra.ad_apply] at this
    exact this
  have hg₁ : IsNilpotent.exp (ad L ℂ (w019299.v L E.1) * e) ∈ w300119 L e :=
    Submonoid.subset_closure ⟨v855993.w837216 hs.1 (v855993.w837148 hs E w425667), v855993.w245670 (v855993.w448213 hs E w425667)⟩
  have hg₂ : IsNilpotent.exp (ad L ℂ (w019299.v L (-F).1) * e) ∈ w300119 L e :=
    Submonoid.subset_closure ⟨v855993.w837216 hs.1 (v855993.w837148 hs (-F) w484146), v855993.w245670 (v855993.w448213 hs (-F) w484146)⟩
  obtain ⟨k₁, hk₁⟩ := v855993.w448213 hs E w425667
  obtain ⟨k₂, hk₂⟩ := v855993.w448213 hs (-F) w484146
  have hact : ∀ t' : w282524 hs hc, (IsNilpotent.exp (ad L ℂ (w019299.v L E.1) * e) *
      IsNilpotent.exp (ad L ℂ (w019299.v L (-F).1) * e) * IsNilpotent.exp (ad L ℂ (w019299.v L E.1) * e)) *ᵥ
        w019299.v L t'.1.1 = w019299.v L (t' - α t' • coroot α : w282524 hs hc).1.1 := by
    intro t'
    have hres := v855993.w083238 hk₁ hk₂ (t := ι (t' : w593095 hs)) (E := ι E) (F := ι F) (h := ι h) (α t')
      (by rw [hN, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hE t',
        map_neg, map_smul])
      (by rw [hN, lie_self, map_zero])
      (by rw [hN, ← lie_skew, ht.lie_h_e_nsmul, map_neg, map_nsmul])
      (by
        rw [hN]
        have : ⁅-F, (t' : w593095 hs)⁆ = -(α t' • F) := by
          rw [neg_lie, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hF t']
          simp
        rw [this, map_neg, map_smul])
      (by rw [hN, neg_lie, lie_self, neg_zero, map_zero])
      (by rw [hN, neg_lie, lie_skew, ht.lie_e_f])
      (by rw [hN, neg_lie, lie_skew, ht.lie_h_f_nsmul, map_neg, map_nsmul])
    refine hres.trans ?_
    rw [w270960]
    rfl
  refine ⟨_, ⟨mul_mem (mul_mem hg₁ hg₂) hg₁, ?_⟩, hact⟩
  have w367731 : (α : w282524 hs hc → ℂ) (coroot α) = 2 := root_apply_coroot hα
  have hmem : ∀ t' : w282524 hs hc, w019299.v L t'.1.1 ∈ 𝔰 := fun t' => t'.2
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htf : e *ᵥ t = t := v855993.w216053 hc ht
    let t' : w282524 hs hc := ⟨⟨(w019299.v L).symm t, by
      change e *ᵥ w019299.v L ((w019299.v L).symm t) = w019299.v L ((w019299.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change w019299.v L ((w019299.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    have := hact t'
    rw [show w019299.v L t'.1.1 = t from LinearEquiv.apply_symm_apply _ _] at this
    change _ *ᵥ t ∈ 𝔰
    rw [this]
    exact hmem _
  · intro t ht
    have htf : e *ᵥ t = t := v855993.w216053 hc ht
    let t' : w282524 hs hc := ⟨⟨(w019299.v L).symm t, by
      change e *ᵥ w019299.v L ((w019299.v L).symm t) = w019299.v L ((w019299.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change w019299.v L ((w019299.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    let t₂ : w282524 hs hc := t' - α t' • coroot α
    refine ⟨w019299.v L t₂.1.1, hmem t₂, ?_⟩
    change _ *ᵥ w019299.v L t₂.1.1 = t
    rw [hact t₂]
    have h2 : t₂ - α t₂ • coroot α = t' := by
      have : α t₂ = -(α t') := by
        simp only [t₂, map_sub, map_smul, w367731, smul_eq_mul]
        ring
      rw [this]
      simp only [t₂]
      module
    rw [h2]
    exact LinearEquiv.apply_symm_apply _ _

theorem v855993.w403806 (hs : w943200 L e) (hc : w661643 L e 𝔰) : ∀ ν ∈ 𝔰, ν ≠ 0 →
    𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' w247045 L e 𝔰) := by
  haveI := w682887.v717013 hs
  haveI := w282524.w506135 hs hc
  intro ν hν w221587
  set Q := Submodule.span ℂ ((· *ᵥ ν) '' w247045 L e 𝔰) with w880091
  let w325530 : w282524 hs hc →ₗ[ℂ] Fin n → ℂ :=
    (w019299.v L).toLinearMap ∘ₗ (w593095 hs).toSubmodule.subtype ∘ₗ (w282524 hs hc).toSubmodule.subtype
  let q : Submodule ℂ (w282524 hs hc) := Q.comap w325530
  have h1 : (1 : w427199 n ℂ) ∈ w247045 L e 𝔰 := ⟨(w300119 L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hmul : ∀ g ∈ w247045 L e 𝔰, ∀ ω ∈ w247045 L e 𝔰, g * ω ∈ w247045 L e 𝔰 := fun g hg ω hω =>
    ⟨mul_mem hg.1 hω.1, by rw [Matrix.mulVecLin_mul, Submodule.map_comp, hω.2, hg.2]⟩
  have hQ : ∀ g ∈ w247045 L e 𝔰, ∀ y ∈ Q, g *ᵥ y ∈ Q := by
    intro g hg y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * ω, hmul g hg ω hω, (mulVec_mulVec _ _ _).symm⟩
    | zero => rw [mulVec_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [mulVec_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Q.smul_mem a hx
  have hνf : e *ᵥ ν = ν := v855993.w216053 hc hν
  let ν' : w282524 hs hc := ⟨⟨(w019299.v L).symm ν, by
    change e *ᵥ w019299.v L ((w019299.v L).symm ν) = w019299.v L ((w019299.v L).symm ν)
    rw [LinearEquiv.apply_symm_apply]; exact hνf⟩, by
    change w019299.v L ((w019299.v L).symm ν) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hν⟩
  have hq : q = ⊤ := by
    refine RootPairing.IsIrreducible.eq_top_of_invtSubmodule_coreflection (P := rootSystem (w282524 hs hc)) q
      (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro t' ht'
      obtain ⟨g, hg, hact⟩ := v855993.v419109 hs hc i.1 (LieSubalgebra.isNonZero_coe_root i)
      change w325530 (t' - i.1 t' • coroot i.1) ∈ Q
      have := hact t'
      change g *ᵥ w325530 t' = w325530 (t' - i.1 t' • coroot i.1) at this
      rw [← this]
      exact hQ g hg _ ht'
    · intro hbot
      have w563615 : ν' ∈ q := by
        change w325530 ν' ∈ Q
        rw [show w325530 ν' = ν from LinearEquiv.apply_symm_apply (w019299.v L) ν]
        exact Submodule.subset_span ⟨1, h1, one_mulVec ν⟩
      rw [hbot, Submodule.mem_bot] at w563615
      apply w221587
      have := congrArg w325530 w563615
      rwa [map_zero, show w325530 ν' = ν from LinearEquiv.apply_symm_apply (w019299.v L) ν] at this
  intro t ht
  have htf : e *ᵥ t = t := v855993.w216053 hc ht
  let t' : w282524 hs hc := ⟨⟨(w019299.v L).symm t, by
    change e *ᵥ w019299.v L ((w019299.v L).symm t) = w019299.v L ((w019299.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change w019299.v L ((w019299.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have : t' ∈ q := hq ▸ Submodule.mem_top
  have h2 : w325530 t' ∈ Q := this
  rwa [show w325530 t' = t from LinearEquiv.apply_symm_apply (w019299.v L) t] at h2

end w930887

theorem w929203 : v855993 := by
  intro n
  exact ⟨n ^ n, fun L e 𝔰 _ hs hc => ⟨v855993.fin hs hc, v855993.w403806 hs hc, v855993.v814383 hs hc⟩⟩

end w581521.w248003
