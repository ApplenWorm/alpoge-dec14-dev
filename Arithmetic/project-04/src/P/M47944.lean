import P.M40759

noncomputable section

open Set Filter Topology

namespace w439130.w705092.v262492.w438592.w107924.w004299
open w439130.w705092
open w439130.w772194 (v506607)

abbrev w206550 (d : ℕ) : Type := {p : Fin d × Fin d // p.1 ≠ p.2}

abbrev v352400 (d m : ℕ) : Type := {w : v506607 d × (w206550 d → ℂ) // ∀ p, w.2 p ^ m = w.1 p.1.1 - w.1 p.1.2}

theorem w623924 {m : ℕ} (hm : 0 < m) {a : ℂ} (ha : a ≠ 0) : Nat.card {z : ℂ // z ^ m = a} = m := by
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_pow_nat_eq a hm
  have w421194 : z₀ ≠ 0 := by rintro rfl; exact ha (by rw [← hz₀, zero_pow hm.ne'])
  have e : {ζ : ℂ // ζ ∈ Polynomial.nthRootsFinset m (1 : ℂ)} ≃ {z : ℂ // z ^ m = a} :=
    { toFun := fun ζ => ⟨ζ.1 * z₀, by rw [mul_pow, (Polynomial.mem_nthRootsFinset hm 1).1 ζ.2, one_mul, hz₀]⟩
      invFun := fun z => ⟨z.1 / z₀, (Polynomial.mem_nthRootsFinset hm 1).2 (by rw [div_pow, z.2, hz₀, div_self ha])⟩
      left_inv := fun ζ => Subtype.ext (mul_div_cancel_right₀ _ w421194)
      right_inv := fun z => Subtype.ext (div_mul_cancel₀ _ w421194) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    (Complex.isPrimitiveRoot_exp m hm.ne').card_nthRootsFinset]

theorem w158737 (d m : ℕ) (hm : 0 < m) (y : v506607 d) (hy : Function.Injective y) :
    ((fun w : v352400 d m => w.1.1) ⁻¹' {y}).encard = (m ^ Fintype.card (w206550 d) : ℕ) := by
  have w713276 : ∀ p : w206550 d, y p.1.1 - y p.1.2 ≠ 0 := fun p => sub_ne_zero.2 (hy.ne p.2)
  let e : ((fun w : v352400 d m => w.1.1) ⁻¹' {y}) ≃ ∀ p : w206550 d, {z : ℂ // z ^ m = y p.1.1 - y p.1.2} :=
    { toFun := fun w p => ⟨w.1.1.2 p, by
        have h := w.1.2 p
        rwa [show w.1.1.1 = y from w.2] at h⟩
      invFun := fun ρ => ⟨⟨(y, fun p => (ρ p).1), fun p => (ρ p).2⟩, rfl⟩
      left_inv := fun w => by
        obtain ⟨⟨⟨c, ρ⟩, h⟩, hc⟩ := w
        have hc' : c = y := hc
        subst hc'
        rfl
      right_inv := fun ρ => rfl }
  have hcard : Nat.card ((fun w : v352400 d m => w.1.1) ⁻¹' {y}) = m ^ Fintype.card (w206550 d) := by
    rw [Nat.card_congr e, Nat.card_pi]
    simp [w623924 hm (w713276 _)]
  have hfin : ((fun w : v352400 d m => w.1.1) ⁻¹' {y}).Finite := by
    have : Finite ((fun w : v352400 d m => w.1.1) ⁻¹' {y}) :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hm _).ne')
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, hcard]

theorem w677560 (d m : ℕ) (hm : 0 < m) :
    IsCoveringMapOn (fun w : v352400 d m => w.1.1) {y | Function.Injective y} := by
  intro c₀ hc₀
  have w776291 : ∀ p : w206550 d, c₀ p.1.1 - c₀ p.1.2 ≠ 0 := fun p => sub_ne_zero.2 (hc₀.ne p.2)
  have hfin : ((fun w : v352400 d m => w.1.1) ⁻¹' {c₀}).Finite :=
    Set.finite_of_encard_eq_coe (w158737 d m hm c₀ hc₀)
  have : Finite ((fun w : v352400 d m => w.1.1) ⁻¹' {c₀}) := hfin.to_subtype
  let r : w206550 d → v506607 d → ℂ := fun p c => (c p.1.1 - c p.1.2) / (c₀ p.1.1 - c₀ p.1.2)
  let U : Set (v506607 d) := {c | ∀ p, ‖r p c - 1‖ < 1}
  have hr : ∀ p, Continuous (r p) := fun p =>
    ((continuous_apply p.1.1).sub (continuous_apply p.1.2)).div_const _
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun p => isOpen_lt ((hr p).sub continuous_const).norm continuous_const
  have w797617 : c₀ ∈ U := fun p => by simp [r, div_self (w776291 p)]
  have w295790 : ∀ c ∈ U, ∀ p, r p c ∈ Complex.slitPlane := fun c hc p => by
    have h1 := (Complex.abs_re_le_norm (r p c - 1)).trans_lt (hc p)
    rw [Complex.sub_re, Complex.one_re] at h1
    exact Complex.mem_slitPlane_iff.2 (Or.inl (by linarith [(abs_lt.1 h1).1]))
  have w421475 : ∀ c ∈ U, ∀ p, r p c ≠ 0 := fun c hc p => Complex.slitPlane_ne_zero (w295790 c hc p)
  have hsub : ∀ c ∈ U, ∀ p : w206550 d, c p.1.1 - c p.1.2 ≠ 0 := fun c hc p h =>
    w421475 c hc p (by simp only [r, h, zero_div])
  let b : w206550 d → v506607 d → ℂ := fun p c => Complex.exp (Complex.log (r p c) / m)
  have w210719 : ∀ c ∈ U, ∀ p, b p c ^ m = r p c := fun c hc p => by
    simp only [b]
    rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hm.ne'), Complex.exp_log (w421475 c hc p)]
  have w156631 : ∀ p c, b p c ≠ 0 := fun p c => Complex.exp_ne_zero _
  have w589943 : ∀ p, ContinuousOn (b p) U := fun p => by
    have h : ContinuousOn (fun c => Complex.log (r p c)) U := fun c hc =>
      ((hr p).continuousAt.clog (w295790 c hc p)).continuousWithinAt
    exact (h.div_const _).cexp
  have hq : Continuous (fun w : v352400 d m => w.1.1) := continuous_fst.comp continuous_subtype_val
  have w573381 : Continuous (fun w : (fun w : v352400 d m => w.1.1) ⁻¹' U => w.1.1.1) := hq.comp continuous_subtype_val
  have hρ : ∀ p, Continuous (fun w : (fun w : v352400 d m => w.1.1) ⁻¹' U => w.1.1.2 p) := fun p =>
    (continuous_apply p).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  have hbv : ∀ p, Continuous (fun w : (fun w : v352400 d m => w.1.1) ⁻¹' U => b p w.1.1.1) := fun p =>
    (w589943 p).comp_continuous w573381 fun w => w.2
  have hx1 : Continuous (fun x : U × (fun w : v352400 d m => w.1.1) ⁻¹' {c₀} => x.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hx2 : ∀ p, Continuous (fun x : U × (fun w : v352400 d m => w.1.1) ⁻¹' {c₀} => x.2.1.1.2 p) := fun p =>
    (continuous_apply p).comp (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hbx : ∀ p, Continuous (fun x : U × (fun w : v352400 d m => w.1.1) ⁻¹' {c₀} => b p x.1.1) := fun p =>
    (w589943 p).comp_continuous hx1 fun x => x.1.2
  let toF : (fun w : v352400 d m => w.1.1) ⁻¹' U → U × (fun w : v352400 d m => w.1.1) ⁻¹' {c₀} := fun w =>
    (⟨w.1.1.1, w.2⟩, ⟨⟨(c₀, fun p => w.1.1.2 p / b p w.1.1.1), fun p => by
      rw [div_pow, w.1.2 p, w210719 _ w.2 p]
      exact div_div_cancel₀ (hsub _ w.2 p)⟩, rfl⟩)
  let w865249 : U × (fun w : v352400 d m => w.1.1) ⁻¹' {c₀} → (fun w : v352400 d m => w.1.1) ⁻¹' U := fun x =>
    ⟨⟨(x.1.1, fun p => x.2.1.1.2 p * b p x.1.1), fun p => by
      rw [mul_pow, x.2.1.2 p, w210719 _ x.1.2 p, show x.2.1.1.1 = c₀ from x.2.2, mul_comm]
      exact div_mul_cancel₀ _ (w776291 p)⟩, x.1.2⟩
  refine ⟨inferInstance, U, w797617, hU, hU.preimage hq,
    { toFun := toF, invFun := w865249, left_inv := ?_, right_inv := ?_, continuous_toFun := ?_,
      continuous_invFun := ?_ }, fun w => rfl⟩
  · intro w
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (funext fun p => div_mul_cancel₀ _ (w156631 p _))))
  · intro x
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext (Subtype.ext (Prod.ext ?_ ?_)))
    · exact (show x.2.1.1.1 = c₀ from x.2.2).symm
    · exact funext fun p => mul_div_cancel_right₀ _ (w156631 p _)
  · exact (w573381.subtype_mk _).prodMk (((continuous_const.prodMk
      (continuous_pi fun p => (hρ p).div (hbv p) fun w => w156631 p _)).subtype_mk _).subtype_mk _)
  · exact (((hx1.prodMk (continuous_pi fun p => (hx2 p).mul (hbx p))).subtype_mk _).subtype_mk _)

def w049187 (d m : ℕ) (hm : 0 < m) : w179078 d where
  E := v352400 d m
  q w := w.1.1
  deg := m ^ Fintype.card (w206550 d)
  deg_pos := pow_pos hm _
  covering := w677560 d m hm
  card := w158737 d m hm

end w439130.w705092.v262492.w438592.w107924.w004299
