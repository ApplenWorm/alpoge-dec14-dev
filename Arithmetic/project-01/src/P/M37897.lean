module
public import P.M99317
public import P.M61820
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem w219158 {m R : Type} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (b : m → Fin 4) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  have hM : M.BlockTriangular b := fun i j hij =>
    h i j (fun e => by subst e; exact lt_irrefl _ hij) hij.le
  have hd : ∀ k, M.toSquareBlock b k = diagonal fun i : {a // b a = k} => M i i := by
    intro k
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [toSquareBlock_def]
    · rw [diagonal_apply_ne _ hij, toSquareBlock_def, of_apply]
      exact h _ _ (fun e => hij (Subtype.ext e)) (by rw [i.2, j.2])
  rw [hM.det_fintype]
  simp_rw [hd, det_diagonal]
  exact Fintype.prod_fiberwise b fun i => M i i

private theorem w161825 (x : w594081 g → ℂ) (t : ℂ) (p : w574215 g) :
    w144437 (x + t • Pi.single (some p) 1) = w144437 x + t • w629181 p := by
  simp only [w144437, w708874, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem w973617 (x : w594081 g → ℂ) (t : ℂ) :
    w144437 (x + t • Pi.single none 1) = w144437 x := by
  simp [w144437]

private theorem w618831 (p : w574215 g) (a c : Fin g) :
    w629181 p a c =
      (if p.1.1 = a ∧ p.1.2 = c then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = c then 1 else 0) := by
  simp [w629181, Matrix.single_apply]

private theorem w662571 (τ : Matrix (Fin g) (Fin g) ℂ) (t : ℂ)
    (p : w574215 g) {a c : Fin g} (h : ¬(p.1.1 = a ∧ p.1.2 = c)) (h' : ¬(p.1.2 = a ∧ p.1.1 = c)) :
    (τ + t • w629181 p) a c = τ a c := by
  simp [w618831, h, h']

private theorem w583997 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (p : w574215 (g + 1)) :
    w503927 (w452761 τ) p =
      if p.1.1 = 0 then (if p.1.2 = 0 then -1 / τ 0 0 / 2 else τ 0 p.1.2 / τ 0 0)
      else if p.1.1 = p.1.2 then (τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0) / 2
      else τ p.1.1 p.1.2 - τ p.1.1 0 * τ 0 p.1.2 / τ 0 0 := by
  obtain ⟨⟨i, j⟩, hij⟩ := p
  have hij' : i ≤ j := hij
  simp only [w503927, w452761, of_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp
    · simp [hj, Ne.symm hj]
  · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
    by_cases e : i = j
    · subst e
      simp [hi]
    · simp [hi, hj, e]

private theorem w874103 {σ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ}
    (p : w574215 (g + 1)) (w783849 : σ 0 0 = τ 0 0) (w754179 : σ p.1.1 0 = τ p.1.1 0)
    (w254759 : σ 0 p.1.2 = τ 0 p.1.2) (w206190 : σ p.1.1 p.1.2 = τ p.1.1 p.1.2) :
    w503927 (w452761 σ) p = w503927 (w452761 τ) p := by
  rw [w583997, w583997, w783849, w754179, w254759, w206190]

private theorem w923955 {y : w594081 (g + 1) → ℂ} (hy : w137641 (w144437 y)) :
    w144437 y 0 0 ≠ 0 := by
  intro h
  have := hy.2.diag_pos (i := 0)
  simp [h] at this

private theorem w955254 {y : w594081 (g + 1) → ℂ} (hy : w137641 (w144437 y)) :
    -I * w144437 y 0 0 ∈ slitPlane := by
  have := hy.2.diag_pos (i := 0)
  rw [mem_slitPlane_iff]
  left
  simpa using this

private theorem w682053 (i j : Fin g) :
    ContDiff ℂ ∞ (fun y : w594081 g → ℂ => w144437 y i j) := by
  simp only [w144437, w708874, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem w518078 :
    ContDiffOn ℂ ∞ (w717405 (g := g + 1) w452761 w313589) (w144373 (g + 1)) := by
  have hE : ∀ i j : Fin (g + 1), ContDiffOn ℂ ∞ (fun y : w594081 (g + 1) → ℂ => w144437 y i j)
      (w144373 (g + 1)) := fun i j => (w682053 i j).contDiffOn
  have h0 : ∀ y ∈ (w144373 (g + 1) : Set (w594081 (g + 1) → ℂ)), w144437 y 0 0 ≠ 0 :=
    fun y hy => w923955 hy
  refine contDiffOn_pi.2 fun o => ?_
  cases o with
  | none =>
    have hc : ContDiffOn ℂ ∞ (fun u : ℂ => u ^ (-(1 / 2 : ℂ))) slitPlane :=
      (DifferentiableOn.cpow_const differentiableOn_id fun u hu => hu).contDiffOn isOpen_slitPlane
    have hf := hc.comp ((contDiffOn_const (c := -I)).mul (hE 0 0)) fun y hy => w955254 hy
    exact (contDiff_apply ℂ ℂ (none : w594081 (g + 1))).contDiffOn.mul hf
  | some p =>
    simp only [w717405, Option.elim_some, w583997]
    split_ifs
    · exact (contDiffOn_const.div (hE 0 0) h0).div_const 2
    · exact (hE 0 _).div (hE 0 0) h0
    · exact ((hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)).div_const 2
    · exact (hE _ _).sub (((hE _ 0).mul (hE 0 _)).div (hE 0 0) h0)


private def w002760 : w594081 (g + 1) → Fin 4
  | none => 2
  | some p => if p.1.1 = 0 then (if p.1.2 = 0 then 3 else 1) else 0

private def w766670 (p : w574215 (g + 1)) : ℕ :=
  if p.1.1 = 0 then (if p.1.2 = 0 then 2 else 1) else 0

private theorem w700810 : ∑ p : w574215 (g + 1), w766670 p = g + 2 := by
  have h := Finset.sum_subtype (F := inferInstance) (Finset.univ.filter fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2)
    (p := fun q : Fin (g + 1) × Fin (g + 1) => q.1 ≤ q.2) (by simp)
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0)
  rw [show ∑ p : w574215 (g + 1), w766670 p = ∑ p : w574215 (g + 1),
    (fun q : Fin (g + 1) × Fin (g + 1) => if q.1 = 0 then (if q.2 = 0 then 2 else 1) else 0) p.1 from rfl,
    ← h, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp [Fin.sum_univ_succ, Fin.succ_ne_zero]
  omega

private theorem w634618 {F : (w594081 (g + 1) → ℂ) → w594081 (g + 1) → ℂ}
    {x : w594081 (g + 1) → ℂ} (hF : DifferentiableAt ℂ F x) (q o : w594081 (g + 1)) :
    fderiv ℂ F x (Pi.single q 1) o = deriv (fun t : ℂ => F (x + t • Pi.single q 1) o) 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • (Pi.single q 1 : w594081 (g + 1) → ℂ)) (Pi.single q 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single q 1 : w594081 (g + 1) → ℂ)).const_add x
  have h := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
  exact ((hasDerivAt_pi.1 h) o).deriv.symm

theorem w913762 (x : w144373 (g + 1)) :
    LinearMap.det (fderiv ℂ (w717405 (g := g + 1) w452761 w313589) x.1 :
        (w594081 (g + 1) → ℂ) →ₗ[ℂ] w594081 (g + 1) → ℂ) =
      (-I) ^ (g + 2) * w313589 (w144437 x.1) ^ (2 * (g + 1) + 3) := by
  have hx : w137641 (w144437 x.1) := x.2
  have hF : DifferentiableAt ℂ (w717405 (g := g + 1) w452761 w313589) x.1 :=
    (w518078.contDiffAt ((w144373 (g + 1)).isOpen.mem_nhds x.2)).differentiableAt
      (by simp)
  have h0 : w144437 x.1 0 0 ≠ 0 := w923955 hx
  have hnone : ∀ t : ℂ, w717405 (g := g + 1) w452761 w313589 (x.1 + t • Pi.single none 1) none =
      (x.1 none + t) * w313589 (w144437 x.1) := by
    intro t
    simp [w717405, w973617]
  have hsome : ∀ (t : ℂ) (p q : w574215 (g + 1)),
      w717405 (g := g + 1) w452761 w313589 (x.1 + t • Pi.single (some q) 1) (some p) =
        w503927 (w452761 (w144437 x.1 + t • w629181 q)) p := by
    intro t p q
    simp [w717405, w161825]
  rw [← LinearMap.det_toMatrix']
  rw [w219158 _ w002760 ?_]
  · simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, w634618 hF]
    rw [Fintype.prod_option]
    have hκ : deriv (fun t : ℂ => w717405 (g := g + 1) w452761 w313589
        (x.1 + t • Pi.single none 1) none) 0 = w313589 (w144437 x.1) := by
      simp only [hnone]
      have h := (hasDerivAt_id' (0 : ℂ)).const_add (x.1 none) |>.mul_const (w313589 (w144437 x.1))
      exact h.deriv.trans (one_mul _)
    have hp : ∀ p : w574215 (g + 1), deriv (fun t : ℂ => w717405 (g := g + 1) w452761
        w313589 (x.1 + t • Pi.single (some p) 1) (some p)) 0 =
          (w144437 x.1 0 0)⁻¹ ^ w766670 p := by
      intro p
      simp only [hsome]
      obtain ⟨⟨i, j⟩, hij⟩ := p
      have hij' : i ≤ j := hij
      simp only [w766670]
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj
          simp only [↓reduceIte]
          have h1 : HasDerivAt (fun t : ℂ => w144437 x.1 0 0 + 2 * t) 2 0 := by
            simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (w144437 x.1 0 0)
          have h2 := (h1.inv (by simpa using h0)).neg.div_const 2
          have h3 : HasDerivAt (fun t : ℂ => -(w144437 x.1 0 0 + 2 * t)⁻¹ / 2)
              ((w144437 x.1 0 0)⁻¹ ^ 2) 0 := by
            convert h2 using 1
            rw [mul_zero, add_zero, inv_pow]
            field_simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [w583997, w618831]
          ring
        · simp only [hj, ↓reduceIte]
          have h3 : HasDerivAt (fun t : ℂ => (w144437 x.1 0 j + t) / w144437 x.1 0 0)
              ((w144437 x.1 0 0)⁻¹ ^ 1) 0 := by
            convert ((hasDerivAt_id' (0 : ℂ)).const_add (w144437 x.1 0 j)).div_const (w144437 x.1 0 0) using 1
            simp
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [w583997, w618831, hj, Ne.symm hj]
      · have hj : j ≠ 0 := fun h => hi (le_antisymm (h ▸ hij') (Fin.zero_le _))
        simp only [hi, ↓reduceIte, pow_zero]
        by_cases e : i = j
        · subst e
          have h3 : HasDerivAt (fun t : ℂ =>
              (w144437 x.1 i i + 2 * t - w144437 x.1 i 0 * w144437 x.1 0 i / w144437 x.1 0 0) / 2)
              1 0 := by
            convert ((((hasDerivAt_id' (0 : ℂ)).const_mul 2).const_add (w144437 x.1 i i)).sub_const
              (w144437 x.1 i 0 * w144437 x.1 0 i / w144437 x.1 0 0)).div_const 2 using 1
            ring
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [w583997, w618831, hi]
          ring
        · have h3 : HasDerivAt (fun t : ℂ =>
              w144437 x.1 i j + t - w144437 x.1 i 0 * w144437 x.1 0 j / w144437 x.1 0 0) 1 0 :=
            ((hasDerivAt_id' (0 : ℂ)).const_add (w144437 x.1 i j)).sub_const _
          refine (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).deriv
          simp [w583997, w618831, hi, hj, e, Ne.symm e]
    rw [hκ, Finset.prod_congr rfl fun p _ => hp p, Finset.prod_pow_eq_pow_sum, w700810]
    have hf2 : w313589 (w144437 x.1) ^ 2 = (-I * w144437 x.1 0 0)⁻¹ := by
      rw [w313589, ← cpow_nat_mul, show ((2 : ℕ) : ℂ) * -(1 / 2 : ℂ) = -1 by push_cast; ring,
        cpow_neg_one]
    rw [show w313589 (w144437 x.1) ^ (2 * (g + 1) + 3) =
      w313589 (w144437 x.1) * (w313589 (w144437 x.1) ^ 2) ^ (g + 2) by ring, hf2, mul_inv,
      mul_pow]
    have hI : (-I) ^ (g + 2) * (-I)⁻¹ ^ (g + 2) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (neg_ne_zero.2 I_ne_zero), one_pow]
    linear_combination (-(w313589 (w144437 x.1) * (w144437 x.1 0 0)⁻¹ ^ (g + 2))) * hI
  · intro o q w024174 hb
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, w634618 hF]
    suffices h : (fun t : ℂ => w717405 (g := g + 1) w452761 w313589
        (x.1 + t • Pi.single q 1) o) = fun _ => w717405 (g := g + 1) w452761 w313589 x.1 o by
      rw [h, deriv_const]
    funext t
    cases q with
    | none =>
      cases o with
      | none => exact absurd rfl w024174
      | some p => simp [w717405, w973617]
    | some q =>
      obtain ⟨⟨a, c⟩, hac⟩ := q
      have w910096 : a ≤ c := hac
      cases o with
      | none =>
        simp only [w002760] at hb
        have hq : ¬(a = 0 ∧ c = 0) := by
          rintro ⟨rfl, rfl⟩
          simp at hb
        have w783849 : (w144437 x.1 + t • w629181 ⟨(a, c), hac⟩) 0 0 = w144437 x.1 0 0 :=
          w662571 _ _ _ hq fun h => hq ⟨h.2, h.1⟩
        simp [w717405, w161825, w313589, w783849]
      | some p =>
        obtain ⟨⟨i, j⟩, hij⟩ := p
        have hij' : i ≤ j := hij
        have w713276 : ¬(a = i ∧ c = j) := by
          rintro ⟨rfl, rfl⟩
          exact w024174 rfl
        simp only [w002760] at hb
        rw [hsome, show w717405 (g := g + 1) w452761 w313589 x.1 (some ⟨(i, j), hij⟩) =
          w503927 (w452761 (w144437 x.1)) ⟨(i, j), hij⟩ from rfl]
        apply w874103 <;>
          apply w662571 <;>
          simp only [Fin.ext_iff, Fin.le_def, Fin.val_zero] at hb w713276 w910096 hij' ⊢ <;>
          split_ifs at hb <;> omega

end w439130.w611278
