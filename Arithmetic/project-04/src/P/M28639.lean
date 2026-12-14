module
public import P.M22421
import P.M53852
import P.M27308
import P.M43658

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem w350737 : IsPrimitiveRoot (w996617 p) p := by
  have w462571 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  show IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [w462571, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [w462571, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff] at hl
  exact (ZMod.natCast_eq_zero_iff l p).1 hl

private theorem w585563 (σ : ℂ ≃+* ℂ) :
    ∃ c : ZMod p, c ≠ 0 ∧ σ (w996617 p) = w996617 p ^ c.val := by
  have hζ : IsPrimitiveRoot (w996617 p) p := w350737
  have hξ : IsPrimitiveRoot (σ (w996617 p)) p := hζ.map_of_injective σ.injective
  obtain ⟨i, hi, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  refine ⟨i, fun h0 => ?_, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h0
    obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h0 hi
    rw [pow_zero] at hk
    have h1 : w996617 p = 1 := σ.injective (by rw [map_one]; exact hk.symm)
    exact hζ.ne_one (Fact.out : p.Prime).one_lt h1
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hk]

private theorem w197110 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem w357599 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem w640495 (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply w573381
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, w197110, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private theorem w942188 (c : ZMod p) (v : Fin 2 → ZMod p) :
    (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ![c * v 0, v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem w571411 {c : ZMod p} (hc : c ≠ 0) {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) :
    ![c * v 0, v 1] ≠ 0 := by
  intro h
  apply w573381
  ext i
  fin_cases i
  · simpa [hc] using congrFun h 0
  · simpa using congrFun h 1

@[ext]
private structure w696929 (p : ℕ) where
  v : Fin 2 → ZMod p
  ne : v ≠ 0
  k : Fin 3

private instance w696929.v082846 : Finite (w696929 p) :=
  Finite.of_injective (fun a : w696929 p => (a.v, a.k)) fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact w696929.ext h.1 h.2

private noncomputable instance w696929.w121146 : MulAction SL(2, ℤ) (w696929 p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v, w640495 g a.ne, a.k⟩
  one_smul a := by
    refine w696929.ext ?_ rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.v = a.v
    simp
  mul_smul g h a := by
    refine w696929.ext ?_ rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.v =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.v)
    rw [Matrix.mulVec_mulVec, w357599]

private noncomputable def w289727 (a : w696929 p) (τ : ℍ) : ℂ :=
  (w258430 a.k p : ℂ) * w709496 a.k p a.v τ

private noncomputable def w467159 {c : ZMod p} (hc : c ≠ 0) : w696929 p ≃ w696929 p where
  toFun a := ⟨![c * a.v 0, a.v 1], w571411 hc a.ne, a.k⟩
  invFun a := ⟨![c⁻¹ * a.v 0, a.v 1], w571411 (inv_ne_zero hc) a.ne, a.k⟩
  left_inv a := w696929.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl
  right_inv a := w696929.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl

theorem w372797 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (h : σ (w949631 τ₁) = w949631 τ₂) :
    ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), w234058 σ τ₁ τ₂ S := by
  classical
  obtain ⟨-, -, -, -, w931672, -⟩ := w793698
  obtain ⟨-, w769049, w720662, w900837, -⟩ := w478533
  obtain ⟨c, hc0, hc⟩ := w585563 (p := p) σ
  let s : (⊤ : Subfield ℂ) →+* ℂ := σ.toRingHom.comp (⊤ : Subfield ℂ).subtype
  obtain ⟨w390176, w617200⟩ := w271300 (p := p) ⊤ (fun _ _ => trivial) s
  choose β hβ w326949 using fun a : w696929 p => w720662 a.k p a.v a.ne
  let β' : w696929 p → ℕ → w012249 p := fun a n => ⟨β a n, hβ a n⟩
  have hf : ∀ a, w899367 p p (w289727 a) fun n => (β' a n : ℂ) := w326949
  have hinv : ∀ (g : SL(2, ℤ)) (a : w696929 p) τ, w289727 (g • a) (g • τ) = w289727 a τ := by
    intro g a τ
    change (w258430 a.k p : ℂ) *
        w709496 a.k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v) (g • τ) = _
    rw [w769049]
    rfl
  have hl : ∀ a n, w390176 (β' a n) = β' (w467159 hc0 a) n := by
    intro a n
    apply Subtype.ext
    rw [← w617200 _ (hβ a n)]
    exact w900837 a.k p a.v c σ (β a) (β (w467159 hc0 a)) a.ne hc0 hc (w326949 a)
      (w326949 (w467159 hc0 a)) n
  obtain ⟨g, hg⟩ := w234589 w144604 w931672 w289727 β' p hf hinv w390176
    (w467159 hc0) hl ⊤ (fun _ _ => trivial) s w617200 τ₁ τ₂ (fun _ => trivial) trivial h.symm
  let gi := (g⁻¹).1.map ((↑) : ℤ → ZMod p)
  refine ⟨!![c, 0; 0, 1] * gi, ?_, fun k w => ?_⟩
  · rw [det_mul, w197110, mul_one, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact hc
  by_cases hw : w = 0
  · subst hw
    rw [Matrix.mulVec_zero, w936095, w936095, map_zero]
  have w573381 : gi.mulVec w ≠ 0 := w640495 g⁻¹ hw
  have w247319 : (g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, ← w357599, mul_inv_cancel]
    simp
  have h1 : σ ((w258430 k p : ℂ) *
      w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w)) τ₁) =
      (w258430 k p : ℂ) * w709496 k p ![c * gi.mulVec w 0, gi.mulVec w 1] τ₂ :=
    hg ⟨gi.mulVec w, w573381, k⟩
  rw [map_mul, map_natCast, w247319] at h1
  have hM : (w258430 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  rw [← Matrix.mulVec_mulVec, w942188]
  exact mul_left_cancel₀ hM h1

end w387988.v622112
