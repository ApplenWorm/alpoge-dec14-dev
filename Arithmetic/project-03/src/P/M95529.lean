module
public import P.M28986

@[expose] public section

noncomputable section
namespace w387988.w897473.w861345
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w716145 {u x : K} (hx : x ∈ Algebra.adjoin k {u}) :
    IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin k {u}))

theorem w660523 (u : K) (p : k[X]) : IsIntegral (Algebra.adjoin k {u}) (aeval u p) :=
  w716145 (aeval_mem_adjoin_singleton k u)

theorem w792643 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

open Classical in
def w725331 (k : Type) [Field k] [Algebra k K] (t f : K) : ℕ :=
  if h : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) then Nat.find h else 0

theorem w282722 {t f : K} {D E : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) (hDE : D ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ E) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hDE
  rw [pow_add, ← mul_assoc]
  exact h.mul (w716145
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) e))

open Classical in
theorem w590650 {t f : K} {D : ℕ} (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) :
    w725331 k t f ≤ D := by
  classical
  have hex : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) := ⟨D, h⟩
  unfold w725331
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex h

open Classical in
theorem w875798 {t f : K} (ht : t ≠ 0) (hf : IsIntegral (Algebra.adjoin k {t}) f) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ w725331 k t f) := by
  classical
  have hex := w920797 ht hf
  unfold w725331
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem w258129 {t f : K} (ht : t ≠ 0)
    (hf : IsIntegral (Algebra.adjoin k {t}) f) {D : ℕ} :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) ↔ w725331 k t f ≤ D :=
  ⟨w590650, w282722 (w875798 ht hf)⟩

theorem w201417 (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t f : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hf : IsIntegral (Algebra.adjoin k {t}) f) (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t)) :
    f = 0 := by
  have w846707 := w950542 ht
  have hB : IsIntegral (Algebra.adjoin k {t⁻¹}) f := by
    have hft : f = f * t * t⁻¹ := by field_simp
    rw [hft]
    exact h.mul (w716145 (Algebra.self_mem_adjoin_singleton k _))
  obtain ⟨c, rfl⟩ := hK f (w333857 ht hf hB)
  by_contra hc
  have hc' : c ≠ 0 := fun h0 => hc (by simp [h0])
  apply ht
  have w371273 : IsIntegral (Algebra.adjoin k {t⁻¹}) t := by
    have w728137 := (w716145
      (Subalgebra.algebraMap_mem (Algebra.adjoin k {t⁻¹}) c⁻¹)).mul h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul] at w728137
  exact w333857 ht
    (w716145 (Algebra.self_mem_adjoin_singleton k t)) w371273

variable {ι : Type} [Fintype ι]

structure w600341 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop where
  integral : ∀ l, IsIntegral (Algebra.adjoin k {t}) (ω l)
  w223354 : ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
    ∃ c : ι → k[X], f = ∑ l, aeval t (c l) * ω l

theorem w689311 (t : K) (a : k⟮t⟯) (v : K) : a • v = (a : K) * v := rfl

theorem w600341.v548843 {t : K} [FiniteDimensional k⟮t⟯ K] {ω : ι → K}
    (hω : w600341 k t ω) (hcard : Fintype.card ι = finrank k⟮t⟯ K) :
    LinearIndependent k⟮t⟯ ω := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_) hcard
  have hx : IsAlgebraic (Algebra.adjoin k {t}) x := by
    have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have := Algebra.IsAlgebraic.trans (Algebra.adjoin k {t}) k⟮t⟯ K
    exact Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  obtain ⟨c, hc⟩ := hω.w223354 _ hy
  have w275887 : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have w726112 : (y : K) ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k {t} y.2
  have hxe : x = ∑ l, (⟨(y : K)⁻¹ * aeval t (c l),
      mul_mem (inv_mem w726112) (w792643 t _)⟩ : k⟮t⟯) • ω l := by
    simp only [w689311, mul_assoc, ← Finset.mul_sum, ← hc]
    rw [Algebra.smul_def]
    field_simp
    rfl
  rw [hxe]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem w573556 {t : K} (ht : Transcendental k t) {ω : ι → K}
    (hli : LinearIndependent k⟮t⟯ ω) {c c' : ι → k[X]}
    (h : ∑ l, aeval t (c l) * ω l = ∑ l, aeval t (c' l) * ω l) : c = c' := by
  have h0 := Fintype.linearIndependent_iff.1 hli
    (fun l => (⟨aeval t (c l - c' l), w792643 t _⟩ : k⟮t⟯)) (by
      simp only [w689311, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self])
  funext l
  have hl := congrArg Subtype.val (h0 l)
  simp only [ZeroMemClass.coe_zero] at hl
  rw [← sub_eq_zero]
  exact (transcendental_iff_injective.1 ht) (by rw [hl, map_zero])

theorem w600341.v986267 {t : K} {ω : ι → K} (hω : w600341 k t ω) (e : ι ≃ ι) :
    w600341 k t (ω ∘ e) where
  integral l := hω.integral (e l)
  w223354 f hf := by
    obtain ⟨c, hc⟩ := hω.w223354 f hf
    refine ⟨c ∘ e, ?_⟩
    rw [hc]
    exact (e.sum_comp fun l => aeval t (c l) * ω l).symm

theorem w600341.v667196 [DecidableEq ι] {t : K} {ω : ι → K} (hω : w600341 k t ω)
    (w702372 : ι) {a : k} (ha : a ≠ 0) (q : ι → k[X]) :
    w600341 k t (Function.update ω w702372
      (algebraMap k K a * ω w702372 + ∑ l ∈ univ.erase w702372, aeval t (q l) * ω l)) where
  integral l := by
    rcases eq_or_ne l w702372 with rfl | hl
    · rw [Function.update_self]
      refine ((w716145 (Subalgebra.algebraMap_mem _ a)).mul
        (hω.integral _)).add (IsIntegral.sum _ fun l _ => ?_)
      exact (w660523 t _).mul (hω.integral l)
    · rw [Function.update_of_ne hl]
      exact hω.integral l
  w223354 f hf := by
    obtain ⟨c, hc⟩ := hω.w223354 f hf
    let c0 : k[X] := C a⁻¹ * c w702372
    refine ⟨Function.update (fun l => c l - c0 * q l) w702372 c0, ?_⟩
    rw [hc, ← Finset.add_sum_erase _ _ (mem_univ w702372), ← Finset.add_sum_erase _ _ (mem_univ w702372)]
    simp only [Function.update_self]
    have hsum : ∑ x ∈ univ.erase w702372, aeval t (Function.update (fun l => c l - c0 * q l) w702372 c0 x) *
        Function.update ω w702372 (algebraMap k K a * ω w702372 + ∑ l ∈ univ.erase w702372, aeval t (q l) * ω l) x
        = ∑ x ∈ univ.erase w702372, (aeval t (c x) * ω x - aeval t c0 * (aeval t (q x) * ω x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 := Finset.ne_of_mem_erase hx
      rw [Function.update_of_ne hx0, Function.update_of_ne hx0, map_sub, map_mul]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc0 : aeval t c0 * algebraMap k K a = aeval t (c w702372) := by
      change aeval t (C a⁻¹ * c w702372) * _ = _
      rw [map_mul, aeval_C, mul_comm (algebraMap k K a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
        map_one, mul_one]
    linear_combination -(ω w702372) * hc0

theorem w600341.w381272 {t : K} {ω : ι → K} (hω : w600341 k t ω) (j : ι)
    (r : ι → k[X]) (hr : r j = 0) :
    w600341 k t (fun l => ω l + aeval t (r l) * ω j) where
  integral l := (hω.integral l).add ((w660523 t _).mul (hω.integral j))
  w223354 f hf := by
    classical
    obtain ⟨c, hc⟩ := hω.w223354 f hf
    refine ⟨Function.update c j (c j - ∑ l, c l * r l), ?_⟩
    have h1 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * aeval t (r l) =
        aeval t (c l) * aeval t (r l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [hr]
      · rw [Function.update_of_ne hl]
    have h2 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * ω l =
        aeval t (c l) * ω l - (if l = j then aeval t (∑ l, c l * r l) * ω j else 0) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [map_sub, sub_mul]
      · simp [hl]
    simp only [mul_add, Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      mem_univ, ite_true, ← mul_assoc, h1, ← Finset.sum_mul, map_sum, map_mul, hc]
    ring

theorem w521881 {t w : K} (ht : t ≠ 0)
    (hw : IsIntegral (Algebra.adjoin k {t}) w) {p : k[X]} {E : ℕ}
    (h : p.natDegree + w725331 k t w ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t p * w * t⁻¹ ^ E) := by
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + w725331 k t w := ⟨E - w725331 k t w, by omega⟩
  have w745764 : p.natDegree ≤ E' := by omega
  have hsplit : aeval t p * w * t⁻¹ ^ (E' + w725331 k t w) =
      aeval t p * t⁻¹ ^ E' * (w * t⁻¹ ^ w725331 k t w) := by
    rw [pow_add]
    ring
  rw [hsplit, w914094 ht w745764]
  exact (w660523 _ _).mul (w875798 ht hw)

theorem w447290 (t : K) : w725331 k t (1 : K) = 0 :=
  Nat.le_zero.1 (w590650 (D := 0) (by simpa using isIntegral_one))

def w297782 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop :=
  w600341 k t ω ∧ ∀ ω' : ι → K, w600341 k t ω' →
    ∑ l, w725331 k t (ω l) ≤ ∑ l, w725331 k t (ω' l)

theorem w691442 {t : K} (h : ∃ ω : ι → K, w600341 k t ω) :
    ∃ ω : ι → K, w297782 k t ω := by
  classical
  have hex : ∃ N, ∃ ω : ι → K, w600341 k t ω ∧ ∑ l, w725331 k t (ω l) = N :=
    let ⟨ω, hω⟩ := h
    ⟨_, ω, hω, rfl⟩
  obtain ⟨ω, hω, hN⟩ := Nat.find_spec hex
  refine ⟨ω, hω, fun ω' w399353 => ?_⟩
  rw [hN]
  exact Nat.find_min' hex ⟨ω', w399353, rfl⟩

theorem w297782.v558824 {t : K} {ω ω' : ι → K} (w159613 : w297782 k t ω)
    (w399353 : w600341 k t ω') (hle : ∀ l, w725331 k t (ω' l) ≤ w725331 k t (ω l)) :
    w297782 k t ω' :=
  ⟨w399353, fun w354301 h'' => (Finset.sum_le_sum fun l _ => hle l).trans (w159613.2 w354301 h'')⟩

end w387988.w897473.w861345
