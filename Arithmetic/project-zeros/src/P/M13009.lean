module
public import P.M45919

@[expose] public section

noncomputable section

namespace w920300.w403676.w978382.w687068

open w920300.w403676.w978382 Polynomial

def w879643 (N : ℕ) (f : ℤ[X]) : ℤ := ∑ n ∈ Finset.range N, |f.coeff n|

theorem w668640 (N : ℕ) (f : ℤ[X]) : 0 ≤ w879643 N f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem w940600 (N : ℕ) (f g : ℤ[X]) : w879643 N (f + g) ≤ w879643 N f + w879643 N g := by
  unfold w879643
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [coeff_add]; exact abs_add_le _ _

theorem w380573 (N : ℕ) (a : ℤ) (f : ℤ[X]) : w879643 N (C a * f) = |a| * w879643 N f := by
  unfold w879643
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_C_mul, abs_mul]

theorem w106778 (N : ℕ) (f : ℤ[X]) : w879643 N (X * f) ≤ w879643 N f := by
  unfold w879643
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, add_zero, Finset.sum_range_succ]
    simp_rw [coeff_X_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem w455937 (N : ℕ) : w879643 N 1 ≤ 1 := by
  unfold w879643
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp [coeff_one]

def w523537 (N : ℕ) (p : ℤ[X]) (c : ℤ) : Prop :=
  ∀ f : ℤ[X], w879643 N (p * f) ≤ c * w879643 N f

theorem w679688 (N : ℕ) : w523537 N 1 1 := fun f => by rw [one_mul, one_mul]

theorem w523537.mul {N : ℕ} {p q : ℤ[X]} {c d : ℤ} (hp : w523537 N p c) (hq : w523537 N q d)
    (hc : 0 ≤ c) : w523537 N (p * q) (c * d) := fun f => by
  rw [mul_assoc, mul_assoc]
  exact (hp _).trans (mul_le_mul_of_nonneg_left (hq f) hc)

theorem w523537.mono {N : ℕ} {p : ℤ[X]} {c c' : ℤ} (hp : w523537 N p c) (h : c ≤ c') :
    w523537 N p c' := fun f =>
  (hp f).trans (mul_le_mul_of_nonneg_right h (w668640 N f))

theorem w523537.pow {N : ℕ} {p : ℤ[X]} {c : ℤ} (hp : w523537 N p c) (hc : 0 ≤ c) (e : ℕ) :
    w523537 N (p ^ e) (c ^ e) := by
  induction e with
  | zero => simpa using w679688 N
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hp (pow_nonneg hc e)

theorem w523537.v227210 {N : ℕ} {ι : Type*} (s : Finset ι) (p : ι → ℤ[X]) (c : ι → ℤ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hp : ∀ i ∈ s, w523537 N (p i) (c i)) :
    w523537 N (∏ i ∈ s, p i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w679688 N
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (hp a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
        (fun i hi => hp i (Finset.mem_insert_of_mem hi)))
      (hc a (Finset.mem_insert_self a s))

theorem w227806 (N : ℕ) (a : ℤ) : w523537 N (X + C a) (1 + |a|) := fun f => by
  rw [add_mul, add_mul, one_mul, ← w380573]
  exact (w940600 N _ _).trans (add_le_add (w106778 N f) le_rfl)

variable {k : ℕ} (node : Fin k → ℤ)

theorem w498299 (r : ℤ) : taylor r (w607290 node) = ∏ w, (X + C (r - node w)) := by
  rw [taylor_apply, w607290, prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [sub_comp, X_comp, C_comp, C_sub]
  ring

theorem w226171 {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |w229600 node b x y| ≤ (4 * H : ℤ) ^ (6 * k * b) := by
  have w837062 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have w021917 : (0 : ℤ) ≤ 2 * H + 1 := by linarith
  have w745081 : ∀ (N : ℕ) (a : ℤ), |a| ≤ 2 * H → w523537 N (X + C a) (2 * H + 1) :=
    fun N a ha => (w227806 N a).mono (by linarith)
  obtain ⟨⟨m, hm⟩, v⟩ := x
  obtain ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ := y
  have w573381 := abs_le.1 (hn v)
  have hf : ∀ w ∈ (Finset.univ : Finset (Fin k)),
      w523537 (m + 1) (X + C (node v - node w)) (2 * H + 1) := by
    intro w _
    apply w745081
    have hw := abs_le.1 (hn w)
    rw [abs_le]
    constructor <;> linarith
  have hP := w523537.v227210 (N := m + 1) Finset.univ (fun w => X + C (node v - node w))
    (fun _ => (2 * H + 1 : ℤ)) (fun _ _ => w021917) hf
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hP
  have hB : w523537 (m + 1) (taylor (node v) (X ^ i * w607290 node ^ j))
      ((2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j) := by
    rw [taylor_mul, taylor_X_pow, taylor_pow, w498299]
    exact ((w745081 _ _ (by rw [abs_le]; constructor <;> linarith)).pow w021917 i).mul
      (hP.pow (pow_nonneg w021917 k) j) (pow_nonneg w021917 i)
  have hc : (0 : ℤ) ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j := by positivity
  have hcoeff : |(taylor (node v) (X ^ i * w607290 node ^ j)).coeff m|
      ≤ w879643 (m + 1) (taylor (node v) (X ^ i * w607290 node ^ j)) :=
    Finset.single_le_sum (f := fun n => |(taylor (node v) (X ^ i * w607290 node ^ j)).coeff n|)
      (fun _ _ => abs_nonneg _) (Finset.self_mem_range_succ m)
  have h1 := hB 1
  rw [mul_one] at h1
  have hidx : i + k * j ≤ 6 * k * b := by
    have h := Nat.mul_le_mul_left k (show j + 1 ≤ 2 * b by omega)
    nlinarith
  calc |w229600 node b (⟨m, hm⟩, v) (⟨j, hj⟩, ⟨i, hi⟩)|
      = |(taylor (node v) (X ^ i * w607290 node ^ j)).coeff m| := rfl
    _ ≤ (2 * H + 1) ^ i * ((2 * H + 1) ^ k) ^ j :=
      hcoeff.trans (h1.trans (mul_le_of_le_one_right hc (w455937 _)))
    _ = (2 * H + 1) ^ (i + k * j) := by rw [pow_add, pow_mul]
    _ ≤ (4 * H : ℤ) ^ (i + k * j) := pow_le_pow_left₀ w021917 (by linarith) _
    _ ≤ (4 * H : ℤ) ^ (6 * k * b) := pow_le_pow_right₀ (by linarith) hidx

end w920300.w403676.w978382.w687068
