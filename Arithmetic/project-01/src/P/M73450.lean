import Mathlib

namespace E291425
open IntermediateField WithZero
noncomputable section

class w030724 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Prop where
  out : ∃ t : Φ, Transcendental k t ∧ FiniteDimensional k⟮t⟯ Φ

@[ext] structure w877358 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] where
  val : Valuation Φ ℤᵐ⁰
  surj : Function.Surjective val
  const : ∀ c : k, c ≠ 0 → val (algebraMap k Φ c) = 1

def v957260 (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] (u : Φ) : ℕ := Module.finrank k⟮u⟯ Φ

def v857391 {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L] (φ : E →ₐ[k] L) : ℕ :=
  Module.finrank φ.fieldRange L

variable {k Φ : Type} [Field k] [Field Φ] [Algebra k Φ]

namespace w877358
variable (v : w877358 k Φ)

def v121985 (u : Φ) : ℤ := -log (v.val u)

def w961495 (u : Φ) (n : ℤ) : Prop := v.val u ≤ exp (-n)

def w405995 : Φ := (v.surj (exp (-1))).choose

theorem w275531 : v.val v.w405995 = exp (-1) := (v.surj (exp (-1))).choose_spec
theorem w366030 : v.w405995 ≠ 0 := fun h => by
  have := v.w275531
  rw [h, map_zero] at this
  exact exp_ne_zero this.symm
@[simp] theorem w732602 : v.v121985 v.w405995 = 1 := by simp [v121985, w275531]
@[simp] theorem v511322 : v.v121985 0 = 0 := by simp [v121985]
@[simp] theorem v976526 : v.v121985 1 = 0 := by simp [v121985]
@[simp] theorem v755959 (u : Φ) : v.v121985 (-u) = v.v121985 u := by simp [v121985]
@[simp] theorem w926864 (u : Φ) : v.v121985 u⁻¹ = -v.v121985 u := by simp [v121985]
@[simp] theorem v182947 (u : Φ) (n : ℕ) : v.v121985 (u ^ n) = n * v.v121985 u := by simp [v121985]
@[simp] theorem w674486 (u : Φ) (n : ℤ) : v.v121985 (u ^ n) = n * v.v121985 u := by simp [v121985]
@[simp] theorem w621130 (c : k) : v.v121985 (algebraMap k Φ c) = 0 := by
  by_cases h : c = 0
  · simp [h]
  · simp [v121985, v.const c h]

theorem v994837 {u : Φ} (h : u ≠ 0) : v.val u = exp (-v.v121985 u) := by
  rw [v121985, neg_neg, exp_log (by simpa using h)]

theorem v232594 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.v121985 (u * w) = v.v121985 u + v.v121985 w := by
  rw [v121985, map_mul, log_mul (by simpa using hu) (by simpa using hw), v121985, v121985]; ring

theorem w620740 {u w : Φ} (hu : u ≠ 0) (hw : w ≠ 0) : v.v121985 (u / w) = v.v121985 u - v.v121985 w := by
  rw [div_eq_mul_inv, v.v232594 hu (inv_ne_zero hw), w926864]; ring

theorem w656026 {ι : Type*} (s : Finset ι) (u : ι → Φ) (h : ∀ i ∈ s, u i ≠ 0) :
    v.v121985 (∏ i ∈ s, u i) = ∑ i ∈ s, v.v121985 (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v.v232594 (h i (by simp))
      (Finset.prod_ne_zero_iff.2 fun j hj => h j (by simp [hj])), ih fun j hj => h j (by simp [hj])]

theorem v364476 {u : Φ} (h : u ≠ 0) {n : ℤ} : v.w961495 u n ↔ n ≤ v.v121985 u := by
  rw [w961495, v.v994837 h, exp_le_exp]; omega

theorem w520643 {u : Φ} {n : ℤ} : v.w961495 u n ↔ u = 0 ∨ n ≤ v.v121985 u := by
  by_cases h : u = 0
  · simp [h, w961495]
  · simp [h, v.v364476 h]

@[simp] theorem w874764 (n : ℤ) : v.w961495 0 n := by simp [w961495]
theorem w271392 (u : Φ) : v.w961495 u (v.v121985 u) := v.w520643.2 (Or.inr le_rfl)
theorem w000389 {u : Φ} : v.w961495 u 0 ↔ v.val u ≤ 1 := by simp [w961495]
theorem w263539 {u : Φ} : v.w961495 u 1 ↔ v.val u < 1 := by
  by_cases h : u = 0
  · simp [h]
  · rw [v.v364476 h, v.v994837 h, ← exp_zero, exp_lt_exp]; omega
theorem w133803 (c : k) : v.w961495 (algebraMap k Φ c) 0 := v.w520643.2 (Or.inr (by simp))
theorem w520859 : v.w961495 1 0 := v.w520643.2 (Or.inr (by simp))
theorem w209885 {c : k} : v.w961495 (algebraMap k Φ c) 1 ↔ c = 0 := by
  rw [w520643]; simp

variable {v}
theorem w961495.mono {u : Φ} {m n : ℤ} (h : v.w961495 u n) (hm : m ≤ n) : v.w961495 u m :=
  le_trans h (exp_le_exp.2 (by omega))
theorem w961495.add {u w : Φ} {n : ℤ} (hu : v.w961495 u n) (hw : v.w961495 w n) : v.w961495 (u + w) n := v.val.map_add_le hu hw
theorem w961495.v480196 {u : Φ} {n : ℤ} (hu : v.w961495 u n) : v.w961495 (-u) n := by simpa [w961495] using hu
theorem w961495.v121055 {u w : Φ} {n : ℤ} (hu : v.w961495 u n) (hw : v.w961495 w n) : v.w961495 (u - w) n := v.val.map_sub_le hu hw
theorem w961495.mul {u w : Φ} {m n : ℤ} (hu : v.w961495 u m) (hw : v.w961495 w n) : v.w961495 (u * w) (m + n) := by
  unfold w961495 at *
  rw [map_mul, neg_add, exp_add]; exact mul_le_mul' hu hw
theorem w961495.smul {u : Φ} {n : ℤ} (hu : v.w961495 u n) (c : k) : v.w961495 (c • u) n := by
  simpa [Algebra.smul_def] using (v.w133803 c).mul hu
theorem w961495.v078602 {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ℤ} (h : ∀ i ∈ s, v.w961495 (u i) n) :
    v.w961495 (∑ i ∈ s, u i) n := v.val.map_sum_le h
theorem w961495.v227210 {ι : Type*} {s : Finset ι} {u : ι → Φ} {n : ι → ℤ} (h : ∀ i ∈ s, v.w961495 (u i) (n i)) :
    v.w961495 (∏ i ∈ s, u i) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.w520859
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih fun j hj => h j (by simp [hj]))
theorem w961495.pow {u : Φ} {n : ℤ} (hu : v.w961495 u n) (m : ℕ) : v.w961495 (u ^ m) (m * n) := by
  simpa using w961495.v227210 (s := Finset.range m) (u := fun _ => u) (n := fun _ => n) fun _ _ => hu
theorem w961495.aeval {σ : Type*} {y : σ → Φ} (hy : ∀ i, v.w961495 (y i) 0) (A : MvPolynomial σ k) :
    v.w961495 (MvPolynomial.aeval y A) 0 := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using v.w133803 a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hy i)
theorem w961495.v058612 {u w : Φ} {m n : ℤ} (h : v.w961495 (u * w) (m + n)) (hu : ¬ v.w961495 u (m + 1)) : v.w961495 w n := by
  by_cases hw : w = 0
  · simp [hw]
  have hu0 : u ≠ 0 := fun e => hu (by simp [e])
  rw [v.v364476 (mul_ne_zero hu0 hw), v.v232594 hu0 hw] at h
  rw [v.v364476 hu0] at hu
  rw [v.v364476 hw]; omega

variable (v)
def w723818 {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ := -log (Finset.univ.sup fun i => v.val (y i))

def w454797 (D : Derivation k Φ Φ) : ℤ := v.v121985 (D v.w405995)
end w877358

def ht (k : Type) {Φ : Type} [Field k] [Field Φ] [Algebra k Φ] {ι : Type} [Fintype ι] (y : ι → Φ) : ℤ :=
  ∑ᶠ v : w877358 k Φ, -v.w723818 y

open Classical in
def w107538 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : Derivation k Φ Φ :=
  if h : ∃ D : Derivation k Φ Φ, D ≠ 0 then h.choose else 0

def w344779 (k Φ : Type) [Field k] [Field Φ] [Algebra k Φ] : ℤ := ∑ᶠ v : w877358 k Φ, v.w454797 (w107538 k Φ)

end
end E291425
