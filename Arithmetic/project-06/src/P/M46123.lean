module
public import P.M78551
public import P.M07332
public import P.M29212

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Matrix Real Function.Periodic Filter Topology
open scoped MatrixGroups

private lemma w604580 {p : ℕ} [NeZero p] {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ < 1) :
    ∃ τ : ℍ, qParam p τ = w := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have w588651 : 0 < (invQParam p w).im := by
    rw [im_invQParam]
    have w463900 : Real.log ‖w‖ < 0 := Real.log_neg (norm_pos_iff.2 hw0) hw1
    have h2π : 0 < 2 * π := by positivity
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos hp) h2π) w463900
  exact ⟨⟨invQParam p w, w588651⟩, qParam_right_inv hp.ne' hw0⟩

private lemma _root_.w387988.w935909.w258938 {p A : ℕ} [NeZero p] {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : w935909 p A f φ) {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n => ‖φ n * z ^ n‖ := by
  set w : ℂ := (((‖z‖ + 1) / 2 : ℝ) : ℂ) with w381514
  have hw : ‖w‖ = (‖z‖ + 1) / 2 := by
    rw [w381514, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by positivity)
  have w398848 : 0 < ‖w‖ := by rw [hw]; positivity
  obtain ⟨τ, hτ⟩ := w604580 (p := p) (norm_pos_iff.1 w398848) (by rw [hw]; linarith)
  have hs : Summable fun n => φ n * w ^ n := by
    have := (h.2 τ).summable
    rwa [hτ] at this
  obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  have hzw : ‖z‖ / ‖w‖ < 1 := by rw [div_lt_one w398848, hw]; linarith
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (by positivity) hzw).mul_left C)
  have hn : ‖φ n * w ^ n‖ ≤ C := hC ⟨n, rfl⟩
  rw [norm_mul, norm_pow] at hn
  rw [norm_mul, norm_pow, div_pow]
  calc ‖φ n‖ * ‖z‖ ^ n = ‖φ n‖ * ‖w‖ ^ n * (‖z‖ ^ n / ‖w‖ ^ n) := by
        field_simp
    _ ≤ C * (‖z‖ ^ n / ‖w‖ ^ n) := by gcongr

private lemma w292630 {φ : ℕ → ℂ} {q s : ℂ} (hq : q ≠ 0) (B : ℕ) :
    HasSum (fun n => (if B ≤ n then φ (n - B) else 0) * q ^ n) (q ^ B * s) ↔
      HasSum (fun n => φ n * q ^ n) s := by
  rw [← hasSum_nat_add_iff' B]
  have h0 : ∑ i ∈ Finset.range B, (if B ≤ i then φ (i - B) else 0) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by simp [not_le.2 (Finset.mem_range.1 hi)]
  have w990265 : (fun n => (if B ≤ n + B then φ (n + B - B) else 0) * q ^ (n + B)) =
      fun n => q ^ B * (φ n * q ^ n) := funext fun n => by
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, pow_add]
    ring
  rw [h0, sub_zero, w990265, hasSum_mul_left_iff (pow_ne_zero B hq)]

private lemma _root_.w387988.w935909.w580368 {p A B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (h : w935909 p (A + B) f fun n => if B ≤ n then φ (n - B) else 0) :
    w935909 p A f φ := by
  refine ⟨h.1, fun τ => ?_⟩
  refine (w292630 (φ := φ) (qParam_ne_zero (h := (p : ℝ)) (τ : ℂ)) B).1 ?_
  rw [← mul_assoc, mul_comm (qParam p τ ^ B), ← pow_add]
  exact h.2 τ

private lemma w158028 {p : ℕ} (z : ℂ) :
    w935909 p 0 (fun _ => z) fun n => if n = 0 then z else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  have h := hasSum_single (f := fun n => (if n = 0 then z else 0) * qParam p τ ^ n) 0
    (fun n hn => by simp [hn])
  simpa using h

private lemma w662149 {p : ℕ} [NeZero p] (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma w916155 {p : ℕ} [Fact (1 < p)] {f : ℍ → ℂ} {c : ℕ → ℤ}
    (hc : w935909 1 1 f fun n => (c n : ℂ)) :
    w935909 p p f fun m =>
      ((if p ∣ m then (c (m / p) : w012249 p) else 0 : w012249 p) : ℂ) := by
  have : NeZero p := ⟨(w571196 p).ne_zero⟩
  refine ⟨hc.1, fun τ => ?_⟩
  have h := hc.2 τ
  simp only [Nat.cast_one, pow_one] at h
  rw [w662149 (p := p)] at h
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (NeZero.pos p) hab
  rw [← hinj.hasSum_iff]
  · convert h using 1
    funext n
    simp [← pow_mul, NeZero.ne p]
  · rintro m hm
    have hm' : ¬ p ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    simp [hm']

private lemma w310756 {p K : ℕ} [Fact (1 < p)] {e : ℕ → w012249 p}
    (hj : w935909 p K w949631 fun m => (e m : ℂ))
    (σ : w012249 p →+* w012249 p) (he : ∀ m, σ (e m) = e m)
    (Q : Polynomial (w012249 p)) :
    ∃ (A : ℕ) (a : ℕ → w012249 p),
      w935909 p A (fun τ => Polynomial.aeval (w949631 τ) Q) (fun n => (a n : ℂ)) ∧
      w935909 p A (fun τ => Polynomial.aeval (w949631 τ) (Q.map σ)) (fun n => (σ (a n) : ℂ)) := by
  have : NeZero p := ⟨(w571196 p).ne_zero⟩
  induction Q using Polynomial.induction_on with
  | C r =>
    refine ⟨0, fun n => if n = 0 then r else 0, ?_, ?_⟩
    · convert w158028 (p := p) (r : ℂ) using 1
      · funext τ
        simp only [Polynomial.aeval_C]
        rfl
      · funext n
        by_cases hn : n = 0 <;> simp [hn]
    · convert w158028 (p := p) (σ r : ℂ) using 1
      · funext τ
        simp only [Polynomial.map_C, Polynomial.aeval_C]
        rfl
      · funext n
        by_cases hn : n = 0 <;> simp [hn]
  | add Q₁ Q₂ h₁ h₂ =>
    obtain ⟨A₁, a₁, h₁, w149996⟩ := h₁
    obtain ⟨A₂, a₂, h₂, w906196⟩ := h₂
    refine ⟨A₁ + A₂, fun n =>
      (if A₂ ≤ n then a₁ (n - A₂) else 0) + (if A₁ ≤ n then a₂ (n - A₁) else 0), ?_, ?_⟩
    · have h₂' := h₂.shift A₁
      rw [Nat.add_comm A₂ A₁] at h₂'
      convert (h₁.shift A₂).add h₂' using 1
      · funext τ
        simp
      · funext n
        simp only [Pi.add_apply]
        split_ifs <;> simp
    · have h₂' := w906196.shift A₁
      rw [Nat.add_comm A₂ A₁] at h₂'
      convert (w149996.shift A₂).add h₂' using 1
      · funext τ
        simp
      · funext n
        simp only [Pi.add_apply]
        split_ifs <;> simp
  | monomial n r h =>
    obtain ⟨A, a, ha, w218583⟩ := h
    refine ⟨A + K, fun k => ∑ i ∈ Finset.range (k + 1), a i * e (k - i), ?_, ?_⟩
    · convert ha.mul hj using 1
      · funext τ
        simp [pow_succ, mul_assoc]
      · funext k
        push_cast
        rfl
    · convert w218583.mul hj using 1
      · funext τ
        simp [pow_succ, mul_assoc]
      · funext k
        simp [map_sum, he]

theorem w509007 (w931672 : w066765) {p : ℕ} [Fact (1 < p)]
    (P : Polynomial (w012249 p)) (M : ℕ) (c : ℕ → w012249 p)
    (hP : w935909 p M (fun τ => Polynomial.aeval (w949631 τ) P) fun k => (c k : ℂ))
    (σ : w012249 p ≃+* w012249 p) :
    w935909 p M
      (fun τ => Polynomial.aeval (w949631 τ) (P.map (σ : w012249 p →+* w012249 p)))
      fun k => (σ (c k) : ℂ) := by
  have : NeZero p := ⟨(w571196 p).ne_zero⟩
  obtain ⟨w391106, -, hcj⟩ := w931672
  obtain ⟨A, a, ha, w218583⟩ := w310756 (w916155 (p := p) hcj)
    (σ : w012249 p →+* w012249 p) (fun m => by split_ifs <;> simp) P
  have h₁ := hP.shift A
  have h₂ := ha.shift M
  rw [Nat.add_comm A M] at h₂
  have hu := h₁.v633342 h₂
  have hu' : ∀ n, (if A ≤ n then c (n - A) else 0) = (if M ≤ n then a (n - M) else 0) := by
    intro n
    have hn := congrFun hu n
    apply Subtype.ext
    convert hn using 1 <;> split_ifs <;> rfl
  have h₃ := w218583.shift M
  rw [Nat.add_comm A M] at h₃
  refine w935909.w580368 (B := A) ?_
  convert h₃ using 1
  funext n
  have hn := congrArg (fun x => ((σ x : w012249 p) : ℂ)) (hu' n)
  convert hn using 1 <;> split_ifs <;> simp

end w387988.v752461
