import Mathlib
import P.M61624

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
section w897701
variable {K : Type} [Field K] (v : Val K)

theorem w953110 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.w173738 _ _).trans (max_le ih (by simp))

theorem w110866 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using w953110 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast w953110 v (k + 1)

variable {n : ℕ} (L : w148367 n)

theorem w924679 : v.ν (w825663 L K).det ≤ 1 := by
  have e : (w825663 L K).det = (((w825663 L ℤ).det : ℤ) : K) := (Int.cast_det (w825663 L ℤ)).symm
  rw [e]; exact w110866 v _

theorem w615820 {c : ℕ} {b : ℝ} (ok : v364617 L v c b) : 1 ≤ b ∧ ∀ k : ℕ, k ≤ 2 * c → 1 ≤ b * v.ν (k.factorial : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := w924679 v L
  have f := w953110 v (2 * c).factorial
  have a0 := v.ν.nonneg (w825663 L K).det
  have w085608 := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg w085608 a0]
  refine ⟨?_, fun k hk => ?_⟩
  · nlinarith [mul_le_mul f a a0 zero_le_one]
  · obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have e : ((2 * c).factorial : K) = (k.factorial : K) * (q : K) := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hq
    have hle : v.ν ((2 * c).factorial : K) ≤ v.ν (k.factorial : K) := by
      rw [e, map_mul]
      exact (mul_le_mul_of_nonneg_left (w953110 v q) (v.ν.nonneg _)).trans (mul_one _).le
    nlinarith [mul_le_mul_of_nonneg_right hle a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (k.factorial : K))]

theorem w265183 {r : ℝ} {x : w295602 n K} (w575353 : 0 ≤ r) (hx : v080436 v r x) : w779333 v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact v660036 _ w575353 fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (w110866 v _) (v.ν.nonneg _) w575353).trans (mul_one r).le

variable {v} in
theorem w232738 {r s : ℝ} {A : w427199 n K} (a : w779333 v r A) (h : r ≤ s) : w779333 v s A := fun p q => (a p q).trans h

variable {v} in
theorem w517150 {r : ℝ} (w575353 : 0 ≤ r) {A : w427199 n K} (a : w779333 v r A) (k : ℕ) : w779333 v (r ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using (w770000 : w779333 v 1 (1 : w427199 n K))
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul a (pow_nonneg w575353 _) w575353

variable [CharZero K]

variable {v} in
theorem w370195 {s t : ℝ} {q : ℚ} (hq : v.ν (q : K) ≤ s) (s0 : 0 ≤ s) {A : w427199 n K} (a : w779333 v t A) :
    w779333 v (s * t) (q • A) := fun p p' => by
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  exact mul_le_mul hq (a p p') (v.ν.nonneg _) s0

theorem w537132 {A : w427199 n K} (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have := Matrix.aeval_self_charpoly A
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at this

theorem w983888 {A w : w427199 n K} (hA : IsNilpotent A) (hc : Commute w A) : Commute w (IsNilpotent.exp A) := by
  rw [IsNilpotent.exp_eq_sum (w537132 hA)]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

end w897701

section w030312
variable {n : ℕ} (L : w148367 n) (K : Type) [Field K] [CharZero K]

def w387900 {n : ℕ} (_ : w148367 n) (K : Type) : Type := w295602 n K

instance w996989 : AddCommGroup (w387900 L K) := inferInstanceAs (AddCommGroup (w295602 n K))

instance w797336 : LieRing (w387900 L K) :=
  { (inferInstance : AddCommGroup (w387900 L K)) with
    bracket := fun x y => (ad L K x *ᵥ y : w295602 n K)
    add_lie := fun x y z => (congrArg (· *ᵥ (id z : w295602 n K)) (w581521.L.w512220 (L := L) (id x : w295602 n K) (id y))).trans
      (add_mulVec _ _ _)
    lie_add := fun x y z => mulVec_add (ad L K x) (id y : w295602 n K) (id z)
    lie_self := fun x => w581521.L.w567354 (L := L) x
    leibniz_lie := fun x y z => w581521.L.v511422 (L := L) x y z }

instance w177382 : Module K (w387900 L K) := inferInstanceAs (Module K (w295602 n K))
instance w651336 : LieAlgebra K (w387900 L K) where
  lie_smul := fun t x y => Matrix.mulVec_smul (ad L K x) t (id y : w295602 n K)
instance w848571 : Module ℚ (w387900 L K) := inferInstanceAs (Module ℚ (w295602 n K))

variable {L K}

theorem w144572 {y : w295602 n K} (hy : IsNilpotent (ad L K y)) : w581521.L.w954675 L (IsNilpotent.exp (ad L K y)) := by
  let D := LieDerivation.ad K (w387900 L K) (y : w387900 L K)
  have e : ∀ z : w295602 n K, (D : Module.End K (w387900 L K)) z = ad L K y *ᵥ z := fun z => by
    first
    | exact (LieDerivation.ad_apply_apply K (w387900 L K) y z).trans rfl
    | (rw [LieDerivation.coeFn_coe]; exact (LieDerivation.ad_apply_apply K (w387900 L K) y z).trans rfl)
    | (simp only [D, LieDerivation.coeFn_coe, LieDerivation.ad_apply_apply]; rfl)
  have hp : ∀ (k : ℕ) (z : w295602 n K), ((D : Module.End K (w387900 L K)) ^ k) z = (ad L K y ^ k) *ᵥ z := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ k ih => intro z; rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; exact e _
  have hD : IsNilpotent (D : Module.End K (w387900 L K)) := by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, LinearMap.ext fun (z : w295602 n K) => (hp k z).trans (by rw [hk, zero_mulVec]; rfl)⟩
  have hk := w537132 hy
  have w354342 : ∀ z : w295602 n K, (IsNilpotent.exp (D : Module.End K (w387900 L K))) z = IsNilpotent.exp (ad L K y) *ᵥ z := by
    intro z
    have w732115 : (D : Module.End K (w387900 L K)) ^ n = 0 := LinearMap.ext fun (w : w295602 n K) => (hp n w).trans (by rw [hk, zero_mulVec]; rfl)
    rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum w732115, Matrix.sum_mulVec]
    refine (show ∀ (s : Finset ℕ) (F : ℕ → Module.End K (w387900 L K)), (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z from
      fun s F => by
        first
        | exact LinearMap.sum_apply s F z
        | simp only [LinearMap.coeFn_sum, Finset.sum_apply]) _ _ |>.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, ← hp i z]
    rfl
  intro x
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hx : ∀ w : w295602 n K, (D.exp hD) w = IsNilpotent.exp (ad L K y) *ᵥ w := fun w =>
    (LieDerivation.exp_map_apply D hD w).trans (w354342 w)
  have hl := (D.exp hD).map_lie (@id (w387900 L K) x) (@id (w387900 L K) (Pi.single j 1))
  exact (hx (⁅@id (w387900 L K) x, @id (w387900 L K) (Pi.single j 1)⁆ : w387900 L K)).symm.trans
    (hl.trans (congrArg₂ (fun p q : w295602 n K => ad L K p *ᵥ q) (hx x) (hx (Pi.single j 1))))

end w030312


section w071297
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] [CharZero K]

def w410651 {y : w295602 n K} (hy : IsNilpotent (ad L K y)) : GL (Fin n) K :=
  ⟨IsNilpotent.exp (ad L K y), IsNilpotent.exp (-ad L K y), IsNilpotent.exp_mul_exp_neg_self hy,
    IsNilpotent.exp_neg_mul_exp_self hy⟩

theorem w669727 {y : w295602 n K} (hy : IsNilpotent (ad L K y)) {g : GL (Fin n) K}
    (hg : g.1 = IsNilpotent.exp (ad L K y)) : g ∈ G L K := by
  have hy' : IsNilpotent (ad L K (-y)) := by rw [w581521.L.w846479]; exact hy.neg
  have hinv : (g⁻¹ : GL (Fin n) K).1 = IsNilpotent.exp (ad L K (-y)) := by
    rw [w581521.L.w846479]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact IsNilpotent.exp_mul_exp_neg_self hy)
  refine Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩, (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩⟩
  · show w581521.L.w954675 L g.1
    rw [hg]; exact w144572 hy
  · show w581521.L.w954675 L (g⁻¹ : GL (Fin n) K).1
    rw [hinv]; exact w144572 hy'
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hg]; exact w983888 hy (hw y)
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hinv]; exact w983888 hy' (hw (-y))

def w254215 (k : GL (Fin n) K) : w427199 n K →+* w427199 n K where
  toFun M := k.1 * M * (k⁻¹ : GL (Fin n) K).1
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' M N := by
    show k.1 * (M * N) * (k⁻¹ : GL (Fin n) K).1 =
      (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1)
    rw [show (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1) =
      k.1 * M * ((k⁻¹ : GL (Fin n) K).1 * k.1) * N * (k⁻¹ : GL (Fin n) K).1 by simp only [mul_assoc],
      Units.inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

end w071297

theorem w014201 : w643235 := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨w747348, hf⟩ := w615820 v L ok
  have w277002 : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact w669727 hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have w437290 : ad L K (k.1 *ᵥ y) = w254215 k (ad L K y) := hk.w819044 k.mul_inv y
    refine ⟨by rw [w437290]; exact hn.map (w254215 k), ?_⟩
    rw [w437290, ← IsNilpotent.map_exp hn (w254215 k), ← hg]
    rfl
  · intro y hy
    refine ⟨w410651 hy, ⟨hy, rfl⟩, ⟨by rw [w581521.L.w846479]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [w581521.L.w846479]
    intro r w575353 w744003 hr
    have hA := w265183 v L w575353 hr
    show w779333 v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (w537132 hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (w779333 v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg w277002 c) w575353) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine w232738 (w370195 hq w277002 (w517150 w575353 hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w575353 w744003 i) w277002) w575353
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w747348 hi') w575353

end w581521.w608183
