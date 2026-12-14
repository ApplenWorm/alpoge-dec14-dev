import P.M38878
import Q.M31110

section

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem w784690 {σ : Type} (c : σ → ℕ) (a : v174850 (fun _ : σ => n)) :
    v957260 p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : v973332 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb =>
    simp only [v957260, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [v957260, Finsupp.weight_single, w269440, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem w827276 {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : v129527 K (fun _ : σ => n)}
    (h : Q ∈ (w548559.w178168 K fun v : v973332 (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ w271546 p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine w606670.2 fun a ha => ?_
  have h1 := w548559.w731466.1 h a ha
  rw [w548559.w891024] at h1
  have h2 : ((Finsupp.weight (fun v : v973332 (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) :
      ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), w784690]
  exact mul_le_mul_of_nonneg_right h2 hp.le

theorem w338186 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring

theorem w178567 {σ : Type} (a : σ →₀ ℕ) :
    Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]

theorem w151655 {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp

variable {ι φ : Type} {s : ℕ}

def w097688 : w056039 ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0

theorem w548680 (u : v973332 (fun _ : w056039 ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    w548559.w265716 (p := p) (w548559.w178168 K u) 0 m (c : WittVector p (v129527 K (fun _ : w056039 ι φ s => n))) :=
        fun j _ => by
  have e : (c : WittVector p (v129527 K (fun _ : w056039 ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast,
      ← map_intCast (C : K →+* v129527 K (fun _ : w056039 ι φ s => n))]
  exact w548559.w789809 u _

theorem w840509 (u : v973332 (fun _ : w056039 ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    w548559.w265716 (w548559.w178168 K u) γ m (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with hj
  · exact w548559.w957124 u (h j hj) (w548559.w901833 u _)
  · exact zero_mem _

theorem w620643 (u : v973332 (fun _ : w056039 ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(w568198, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    w548559.w265716 (w548559.w178168 K u) γ m (w714695 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [w714695, WittVector.coeff_mk]
  split_ifs with hj
  · exact w548559.w957124 u (h j hj) (w548559.w901833 u _)
  · exact zero_mem _

theorem w442855 (u : v973332 (fun _ : w056039 ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (w219224 m : ℕ)
    (hν : w548559.w265716 (w548559.w178168 K u) γ m (w714695 (ι := ι) (φ := φ) (s := s) p K n)) :
    w548559.w265716 (w548559.w178168 K u) (((n : ℤ) - 1) * γ) m (w892533 (ι := ι) (φ := φ) (s := s) p K n w219224) := by
  unfold w892533
  refine w548559.w265716.v078602 fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((w548680 u m _).mul (hν.pow i)).v712382 (zero_add _)).mono (w548559.w957124 u)
    (mul_le_mul_of_nonneg_right hi' hγ)

theorem w805207 (u : v973332 (fun _ : w056039 ι φ s => n) → ℤ) (w954823 : ℤ) {γ : ℤ}
    (hγ : 0 ≤ γ) (l : ι)
    (w219224 j : ℕ) (hx : w548559.w265716 (w548559.w178168 K u) w954823 j (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l)))
    (hν : w548559.w265716 (w548559.w178168 K u) γ j (w714695 (ι := ι) (φ := φ) (s := s) p K n)) :
    (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l) * w892533 p K n w219224).coeff j ∈
      (w548559.w178168 K u).F ((w954823 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (w442855 u hγ w219224 j hν)) j le_rfl

theorem w488913 (k : ℕ) (τ : ι → ℝ) :
    w049056 (s := s) (φ := φ) p K n k τ = aeval fun v : v973332 (fun _ : ι => n) =>
      (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl v.1.1) * w892533 p K n (w927159 n k τ v.1.1)).coeff
          v.1.2 := rfl

theorem w132475 (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    w049056 (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : v973332 (fun _ : ι => n))) =
      (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l) * w892533 p K n (w927159 n k τ l)).coeff j :=
  aeval_X _ _

theorem w821354 (k : ℕ) (τ : ι → ℝ) (u : v973332 (fun _ : w056039 ι φ s => n) → ℤ)
    (G : v973332 (fun _ : ι => n) → ℤ)
    (hG : ∀ v : v973332 (fun _ : ι => n), (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl v.1.1) *
      w892533 p K n (w927159 n k τ v.1.1)).coeff v.1.2 ∈ (w548559.w178168 K u).F (G v))
    (a : v174850 (fun _ : ι => n)) (c : K) :
    w049056 (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (w548559.w178168 K u).F (Finsupp.weight G a) := by
  rw [w488913]
  have hC : ∀ c : K, algebraMap K (v129527 K (fun _ : w056039 ι φ s => n)) c ∈ (w548559.w178168 K u).F 0 :=
      fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact w548559.w789809 u c
  exact w548559.w560912.w380315 (w548559.w178168 K u) (w548559.w957124 u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])

theorem w453107 (k : ℕ) (τ : ι → ℝ) (u : v973332 (fun _ : w056039 ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(w568198, j), hj.2⟩ ≤ 0) (P : v129527 K (fun _ : ι => n)) :
    w049056 (s := s) (φ := φ) p K n k τ P ∈ (w548559.w178168 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : v973332 (fun _ : ι => n), (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl v.1.1) *
      w892533 p K n (w927159 n k τ v.1.1)).coeff v.1.2 ∈ (w548559.w178168 K u).F ((fun _ => 0) v) := fun v =>
    w548559.w957124 u (le_of_eq (by simp))
      (w805207 u 0 le_rfl v.1.1 _ v.1.2
        (w840509 u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (w620643 u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := w821354 k τ u _ hG a (P.coeff a)
  rwa [w178567] at h

theorem w158482 (k : ℕ) (τ : ι → ℝ) (w364621 : w056039 ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, w364621 (Sum.inl l) ≤ c l) (hg : w364621 w568198 ≤ g) (a : v174850 (fun _ : ι => n)) (c₀ : K) :
    w049056 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ w271546 p _ K (fun l => (w364621 l : ℝ))
      (v957260 p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * v957260 p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : v973332 (fun _ : w056039 ι φ s => n) → ℤ := fun v => ((w364621 v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : v973332 (fun _ : ι => n), (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl v.1.1) *
      w892533 p K n (w927159 n k τ v.1.1)).coeff v.1.2 ∈ (w548559.w178168 K u).F
        ((fun v : v973332 (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    w548559.w957124 u (le_of_eq (by push_cast; ring))
      (w805207 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (w840509 u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (w620643 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := w827276 w364621 (w821354 k τ u _ hG a c₀)
  rw [w338186, w548559.w891024, w548559.w891024] at h
  refine w606670.2 fun b hb => (w606670.1 h b hb).trans (le_of_eq ?_)
  have w270133 := w784690 (p := p) c a
  have w349106 := w784690 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -w270133 - ((n : ℝ) - 1) * w349106

theorem w138973 (hn : 0 < n) (w219224 : ℕ) :
    (w892533 (ι := ι) (φ := φ) (s := s) p K n w219224).coeff 0 = 1 := by
  let c₀ : WittVector p (v129527 K (fun _ : w056039 ι φ s => n)) →+* v129527 K (fun _ : w056039 ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (w714695 p K n) = 0 := by simp [c₀, w714695]
  have e : (w892533 (ι := ι) (φ := φ) (s := s) p K n w219224).coeff 0 = c₀ (w892533 p K n w219224) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, w892533, map_sum, Finset.sum_range_succ']
  simp [hν]

theorem w799699 {σ : Type} (hn : 0 < n) (l : σ) :
    (w317477 p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : v973332 (fun _ : σ => n)) := by
  simp only [w317477, WittVector.coeff_mk]
  exact dif_pos hn

theorem w120246 (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (w049056 (s := s) (φ := φ) p K n k τ).comp (w199037 p (fun _ : ι => n) K) =
      (w199037 p (fun _ : w056039 ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : w049056 (s := s) (φ := φ) p K n k τ ((w317477 p (fun _ : ι => n) K l).coeff 0) =
      (w317477 p (fun _ : w056039 ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (w799699 hn l)).trans (w132475 k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, w138973 hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w199037, w199037, aeval_X, aeval_X, map_pow, e]

end

open Classical in
theorem w773171 : w811319 := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := w453107 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = v356603 n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := w548559.w731466.1 h b hb
    rw [w151655] at h1
    show b (v356603 n hn) = 0
    omega
  ·
    have h := w453107 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((w097688 (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
          (fun l j hj => by simp [w097688])
      (fun j hj => by simp [w097688, w568198]) P
    have h' := w827276 w097688 h
    have hω : ∀ l, w077719 (ι := ι) (φ := φ) (s := s) l ≤ (w097688 l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [w077719, w097688]
    refine w606670.2 fun b hb => (w946431 hω b).trans
        ((w606670.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, w183838 (ι := ι) (φ := φ) (s := s) n k τ l ≤ (w562748 n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [w183838, w562748]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : w049056 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ w271546 p _ K
        (fun l => (w562748 n k τ l : ℝ))
        (v957260 p (fun l => (w927159 n k τ l : ℝ)) a + ((n : ℝ) - 1) * v957260 p 1 a) := by
      have := w158482 (s := s) (φ := φ) (p := p) (K := K) k τ (w562748 n k τ)
          (w927159 n k τ) 1
        (fun l => le_rfl) (by simp [w562748, w568198]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine w606670.2 fun b hb => (w946431 hω b).trans ((w606670.1 h b hb).trans ?_)
    exact add_le_add (w606670.1 he a ha) (mul_le_mul_of_nonneg_left (w606670.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : w049056 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ w271546 p _ K 1
        (v957260 p 1 a + ((n : ℝ) - 1) * v957260 p 1 a) := by
      have := w158482 (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1)
          (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine w606670.2 fun b hb => (w606670.1 h b hb).trans ?_
    calc v957260 p 1 a + ((n : ℝ) - 1) * v957260 p 1 a = n * v957260 p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (w606670.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (w120246 hn k τ) _

end w439130.E.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w990668

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def w557560 (v : v973332 (fun _ : w056039 ι φ s => n)) : ℤ := ((w562748 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def w290419 : w548559.w560912 (v129527 K (fun _ : w056039 ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K
      (w557560 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : v129527 K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem w455291 (a : v174850 (fun _ : w056039 ι φ s => n)) :
    Finsupp.weight (w557560 p n k τ) a = (w544844 p n k τ a : ℤ) := by
  rw [w544844, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [w557560]

theorem w149156 {F : v129527 K (fun _ : w056039 ι φ s => n)} {N : ℕ}
    (h : F ∈ (w290419 p K n k τ).F N) : F ∈ w067364 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [w067364, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [w455291] at h'
  exact_mod_cast h'

theorem w295339 (l : w056039 ι φ s) (m : ℕ) :
    w548559.w265716 (w290419 p K n k τ) (w562748 n k τ l) m (w317477 p (fun _ : w056039 ι φ s => n) K l) := by
  intro j _
  simp only [w317477, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (w557560 p n k τ) (⟨(l, j), h⟩ : v973332 (fun _ : w056039 ι φ s =>
      n)) using 1
    simp [w557560]
  · exact zero_mem _

theorem w288345 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (w927159 n k τ) a ≤ E) :
    Finsupp.weight (w562748 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι φ s)
          (E - Finsupp.weight (w927159 n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]),
        Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • w927159 n k τ l) + (E - Finsupp.weight (w927159 n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem w130970 (S : w056039 ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (w562748 n k τ v : ℤ) = (Finsupp.weight (w562748 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : w548559.w560912 S} {m : ℕ}

theorem w693423 {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, w548559.w265716 Φ (γ v) m (f v)) :
    w548559.w265716 Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact w548559.w265716.v122109
  | insert v t w573381 ih =>
    rw [Finset.prod_insert w573381, Finset.sum_insert w573381]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end w990668

end w439130.E.w735106

end

end
