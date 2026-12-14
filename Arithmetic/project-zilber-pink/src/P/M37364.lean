import P.M27608
import P.M22096
import P.M82607
import P.M99712

set_option autoImplicit false
noncomputable section
namespace w056784.C.w394847
open w810138 Matrix Complex w810138.w994896 w299695.P
open w810138.w468798 (w541248 sym w624951)
open w299695.P.M (w321856 w916375 v734540 w876608 w546506 w569409)
open Fin (last)
variable {g : ℕ}

def w669737 {α : Type} (n : Fin g → α) (k : α) : Fin (g + 1) → α := Fin.snoc (α := fun _ => α) n k
theorem w656378 {α : Type} (n : Fin g → α) (k : α) : w669737 n k (last g) = k := Fin.snoc_last ..
theorem w767512 {α : Type} (n : Fin g → α) (k : α) (i : Fin g) : w669737 n k i.castSucc = n i := Fin.snoc_castSucc ..

theorem w588397 (w620623 : w496632) (τ : w541248 g) (z : w217210 g) (w : ℂ) (u : w217210 (g + 1)) : u ⬝ᵥ sym (w384715 τ z w) *ᵥ u =
    (fun i => u i.castSucc) ⬝ᵥ sym τ *ᵥ (fun i => u i.castSucc) + 2 * u (last g) * ((fun i => u i.castSucc) ⬝ᵥ z) +
      u (last g) ^ 2 * w := by
  obtain ⟨e1, e2⟩ := (w620623 g τ z w 0).1
  have w456038 : ∑ i, u i.castSucc * (z i * u (last g)) = u (last g) * ∑ i, u i.castSucc * z i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have w475049 : ∑ i, z i * u i.castSucc = ∑ i, u i.castSucc * z i := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, e1, e2, mul_add, Finset.sum_add_distrib]
  rw [w456038, w475049]; ring

theorem w504211 (Λ : ℕ) (a : Fin g → ℝ) {b b' : Fin g → ℝ} {w : w217210 g}
    (h : ∀ j, 2 * Real.pi * I * b' j = 2 * Real.pi * I * b j + w j) (F : w217210 g → ℂ) (v : w541248 g) :
    w942729 Λ a b' F v = w942729 Λ a b (fun u => F u * w337609 w u) v := by
  rw [w546506, w546506]
  refine tsum_congr fun n => ?_
  generalize w321856 (w916375 Λ a n) = u
  rw [mul_assoc (F u) (w337609 w u), w337609, ex, ex, ← exp_add]
  congr 3
  simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by linear_combination u j * h j

def w403562 (Λ : ℕ) (k : ℤ) (n : Fin (g + 1) → ℤ) : ℕ := ((Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2)).toNat
def v071449 (Λ : ℕ) (A B : Fin (g + 1) → ℝ) (G : w217210 (g + 1) → ℂ) (k : ℤ) (p : w541248 (g + 1) × ℂ) : ℂ :=
  ∑' n, G (w321856 (w916375 Λ A n)) * ex (w321856 (w916375 Λ A n) ⬝ᵥ w321856 B) * exp (v734540 (w321856 (w916375 Λ A n)) p.1) * p.2 ^ w403562 Λ k n

section
variable (w620623 : w496632) {Λ : ℕ} {A : Fin (g + 1) → ℝ} (hA : A (last g) = 0)
include hA
theorem w991619 (n : Fin (g + 1) → ℤ) : w321856 (w916375 Λ A n) (last g) = Λ * n (last g) := by simp [w321856, w916375, hA]
include w620623
theorem term {k : ℤ} {n : Fin (g + 1) → ℤ} (h : n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : w541248 g) (z : w217210 g) (w : ℂ) (l : ℝ) :
    exp (v734540 (w321856 (w916375 Λ A n)) (w384715 τ z w)) * (Real.exp (-(Real.pi * l)) : ℂ) ^ w403562 Λ k n =
      Real.exp (Real.pi * l * (Λ * k) ^ 2) * exp (v734540 (w321856 (w916375 Λ A n)) (w384715 τ z (w + l * I))) := by
  have e : ((w403562 Λ k n : ℕ) : ℤ) = (Λ : ℤ) ^ 2 * (n (last g) ^ 2 - k ^ 2) :=
    Int.toNat_of_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.2 (h.elim (fun e => by rw [e]) le_of_lt)))
  have e' : ((w403562 Λ k n : ℕ) : ℂ) = (Λ : ℂ) ^ 2 * (n (last g) ^ 2 - k ^ 2) := by exact_mod_cast e
  rw [ofReal_exp, ofReal_exp, ← exp_nat_mul, ← exp_add, ← exp_add, w876608, w876608, w588397 w620623, w588397 w620623, w991619 hA, e']
  congr 1
  generalize (fun i : Fin g => w321856 (w916375 Λ A n) i.castSucc) = u
  push_cast
  linear_combination (-(Real.pi * l * Λ ^ 2 * n (last g) ^ 2) : ℂ) * I_sq
variable (B : Fin (g + 1) → ℝ) {G : w217210 (g + 1) → ℂ} {k : ℤ}
  (hG : ∀ n, G (w321856 (w916375 Λ A n)) ≠ 0 → n (last g) = k ∨ k ^ 2 < n (last g) ^ 2) (τ : w541248 g) (z : w217210 g) (w : ℂ)
include hG
theorem w632441 (l : ℝ) : v071449 Λ A B G k (w384715 τ z w, Real.exp (-(Real.pi * l))) =
    Real.exp (Real.pi * l * (Λ * k) ^ 2) * w942729 Λ A B G (w384715 τ z (w + l * I)) := by
  rw [v071449, w546506, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases h : G (w321856 (w916375 Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero]
  · rw [mul_assoc, term w620623 hA (hG n h), mul_left_comm]
theorem w236227 (qs : w482878) (hΛ : 0 < Λ) (t : w043594 G) {l : ℝ} (w573381 : w384715 τ z (w + l * I) ∈ w624951 (g + 1)) :
    ContDiffAt ℂ 1 (v071449 Λ A B G k) (w384715 τ z w, 0) := by
  obtain ⟨r, hr, s⟩ := w569409 A B hΛ t w573381
  refine qs _ _ _ _ _ _ r _ hr (Real.exp_pos (-(Real.pi * l)))
    ((s.mul_left (Real.exp (Real.pi * l * (Λ * k) ^ 2))).congr fun n => ?_)
  by_cases h : G (w321856 (w916375 Λ A n)) = 0
  · simp only [h, zero_mul, mul_zero, norm_zero]
  · have e := congrArg norm (term w620623 (Λ := Λ) hA (hG n h) τ z w l)
    rw [norm_mul, norm_mul, norm_pow, norm_exp, norm_exp, norm_real, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Real.exp_pos _).le] at e
    rw [Real.exp_add, Real.exp_add]
    linear_combination (-(‖G (w321856 (w916375 Λ A n)) * ex (w321856 (w916375 Λ A n) ⬝ᵥ w321856 B)‖ * Real.exp (r * ‖v734540 (w321856 (w916375 Λ A n))‖))) * e
theorem w542446 (hΛ : 0 < Λ) (hB : B (last g) = 0) {a b : Fin g → ℝ} (ha : ∀ i, A i.castSucc = a i)
    (hb : ∀ i, B i.castSucc = b i) {F : w217210 g → ℂ} (hF : ∀ u : w217210 (g + 1), u (last g) = Λ * k → G u = F fun i => u i.castSucc) :
    v071449 Λ A B G k (w384715 τ z w, 0) =
      ex ((Λ * k) ^ 2 * w / 2) * w942729 Λ a b (fun u => F u * w337609 ((2 * Real.pi * I * (Λ * k)) • z) u) τ := by
  have inj : Function.Injective fun n : Fin g → ℤ => w669737 n k := fun n n' h => funext fun i => by
    simpa only [w767512] using congrFun h i.castSucc
  rw [v071449, w546506, ← tsum_mul_left]
  refine (inj.tsum_eq fun n hn => ?_).symm.trans (tsum_congr fun n => ?_)
  · have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hn))
    have h2 := right_ne_zero_of_mul hn
    refine (hG n h1).elim (fun e => ⟨fun i => n i.castSucc, funext fun i => ?_⟩) fun e => (h2 (zero_pow ?_)).elim
    · induction i using Fin.lastCases <;> simp only [w656378, w767512, e]
    · exact fun e' => (mul_pos (by positivity) (sub_pos.2 e)).not_ge (Int.toNat_eq_zero.1 e')
  · have e1 : w321856 (w916375 Λ A (w669737 n k)) (last g) = Λ * k := by rw [w991619 hA, w656378]
    have e2 : (fun i : Fin g => w321856 (w916375 Λ A (w669737 n k)) i.castSucc) = w321856 (w916375 Λ a n) := funext fun i => by
      simp only [w321856, w916375, ha, w767512]
    have w694113 : w321856 (w916375 Λ A (w669737 n k)) ⬝ᵥ w321856 B = w321856 (w916375 Λ a n) ⬝ᵥ w321856 b := by
      rw [← e2]
      simp only [dotProduct, Fin.sum_univ_castSucc, w321856, hB,          hb, ofReal_zero, mul_zero, add_zero]
    have w033666 : w403562 Λ k (w669737 n k) = 0 := by rw [w403562, w656378, sub_self, mul_zero, Int.toNat_zero]
    beta_reduce
    rw [w033666, pow_zero, mul_one, hF _ e1, w694113, w876608, w588397    w620623, e1, e2, w876608, w337609, dotProduct_smul, smul_eq_mul]
    generalize w321856 (w916375 Λ a n) = u
    have w574061 : exp (Real.pi * I * (u ⬝ᵥ sym τ *ᵥ u + 2 * (Λ           * k) * (u ⬝ᵥ z) + (Λ * k) ^ 2 * w)) = ex ((Λ * k) ^ 2 * w / 2) *
        exp (2 * Real.pi * I * (Λ * k) * (u ⬝ᵥ z)) * exp (Real.pi         * I * (u ⬝ᵥ sym τ *ᵥ u)) := by
      rw [ex, ← exp_add, ← exp_add]; congr 1; ring
    rw [w574061]; ring
end

theorem w696081 (w664351 : w878967) (i : Option (Fin g)) : w043594 (w544947 i) := by
  cases i
  exacts [w777558 w664351 1, w057905 w664351 _]
theorem w660983 (i : Option (Fin g)) (u : w217210 (g + 1)) : w544947 (i.map Fin.castSucc) u = w544947 i fun i => u i.castSucc := by
  cases i <;> rfl
theorem w938749 {M K : ℕ} (h : 2 * K < M) {m : ℤ} (d : (M : ℤ) ∣ m - K) : m = K ∨ (K : ℤ) ^ 2 < m ^ 2 := by
  refine (eq_or_ne (m - K) 0).imp sub_eq_zero.1 fun e => sq_lt_sq.2 ?_
  have := Int.le_of_dvd (abs_pos.2 e) ((dvd_abs _ _).2 d)
  have := abs_sub m K
  rw [Nat.abs_cast] at *
  omega

theorem w745644 (qs : w482878) (w620623 : w496632) (w664351 : w878967) (w410163 : w914625) : w394847 := by
  intro g M K hM hK a
  have M0 : 0 < M := by omega
  have w064955 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have M2 : 0 < M / 2 := by have := Nat.le_of_dvd M0 hM.2; omega
  have hg : w435135 g M := ⟨(w299695.w566885 3 (by omega)).trans hM.1, hM.2⟩
  let D : Fin M → w529675 (g + 1) M := fun β => Sum.elim (w669737 (fun j => a.1 (.inl j)) β) (w669737 (fun j => a.1 (.inr j)) ⟨0, M0⟩)
  let A : Fin (g + 1) → ℝ := fun j => -(((w669737 (fun j => a.1 (.inr j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let B : Fin (g + 1) → ℝ := fun j => (((w669737 (fun j => a.1 (.inl j)) ⟨0, M0⟩ j : Fin M) : ℕ) : ℝ) / M
  let W : Fin M → w217210 (g + 1) := fun β => Pi.single (last g) (2 * Real.pi * I * ((β : ℕ) / M))
  let y : Fin M → ℂ := fun β => ex (-(K * ((β : ℕ) / M))) / M
  let F : w217210 (g + 1) → ℂ := fun u => w544947 (a.2.1.map Fin.castSucc) u * w544947 (a.2.2.map Fin.castSucc) u * w337609 0 u
  let G : w217210 (g + 1) → ℂ := fun u => ∑ β, y β * (F u * w337609 (W β) u)
  have w001921 : ∀ β, w043594 fun u => F u * w337609 (W β) u := fun β =>
    w689460 w664351 (w689460 w664351 (w689460 w664351 (w696081 w664351 _) (w696081 w664351 _)) (w587922 w664351 _)) (w587922 w664351 _)
  have w055576 : w043594 G := w695498 w664351 _ fun β => w689460 w664351 (w777558 w664351 _) (w001921 β)
  have hA : A (last g) = 0 := by simp only [A, w656378, Nat.cast_zero, neg_zero, zero_div]
  have hB : B (last g) = 0 := by simp only [B, w656378, Nat.cast_zero, zero_div]
  have hT : ∀ β, ∃ p, ∀ v, w268332 M (D β) F v = ex p * w942729 1 A B (fun u => F u * w337609 (W β) u) v := fun β =>
    ⟨_, fun v => congrArg _ (w504211 1 A (fun j => by
      induction j using Fin.lastCases
      · simp [D, B, W, w656378]
      · simp [D, B, W, w767512]) F v)⟩
  choose p hp using hT
  let a₀ : Fin g → ℝ := fun j => -((a.1 (.inr j) : ℕ) : ℝ) / M
  let b₀ : Fin g → ℝ := fun j => ((a.1 (.inl j) : ℕ) : ℝ) / M
  have ha : ∀ i, A i.castSucc = a₀ i := fun i => by simp only [A, a₀, w767512]
  have hb : ∀ i, B i.castSucc = b₀ i := fun i => by simp only [B, b₀, w767512]
  obtain ⟨κ, hκ⟩ : ∃ κ, ∀ F v, w268332 M a.1 F v = κ * w942729 1 a₀ b₀ F v := ⟨_, fun _ _ => rfl⟩
  obtain ⟨c, -, hc⟩ := v498345 (κ := w463224 (g + 1) M) (fun β => (D β, a.2.1.map Fin.castSucc, a.2.2.map Fin.castSucc))
    fun β => κ * y β * ex (-p β)
  have ch : ∀ (u : w217210 (g + 1)) (m : ℤ), u (last g) = (1 : ℕ) * m →
      G u = F u * ((∑ β : Fin M, ex ((m - K : ℤ) * ((β : ℕ) / M))) / M) := fun u m h => by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [y, W, w337609, ex, dotProduct_single, h]
    rw [mul_left_comm, div_mul_eq_mul_div, ← exp_add]
    congr 3
    push_cast; ring
  have hG : ∀ n, G (w321856 (w916375 1 A n)) ≠ 0 → n (last g) = K ∨ (K : ℤ) ^ 2 < n (last g) ^ 2 := fun n h =>
    w938749 hK (by_contra fun d => h (by rw [ch _ _ (w991619 hA n), w545822 M0 d, zero_div, mul_zero]))
  have hF : ∀ u : w217210 (g + 1), u (last g) = (1 : ℕ) * (K : ℤ) →
      G u = (fun u => w544947 a.2.1 u * w544947 a.2.2 u) fun i => u i.castSucc := fun u h => by
    rw [ch u K h]
    simp [F, w660983, w337609, w287139, M0.ne']
  have h0 : ∀ {g} (v : w541248 g), w744651 M v = w942729 (M / 2) 0 0 1 v := fun v => by
    rw [w299695.P.w744651, w385834]; congr 1 <;> funext j <;> simp
  have w736210 : ∀ n, (1 : w217210 (g + 1) → ℂ) (w321856 (w916375 (M / 2) 0 n)) ≠ 0 → n (last g) = 0 ∨ (0 : ℤ) ^ 2 < n (last g) ^ 2 :=
    fun n _ => (eq_or_ne _ 0).imp_right fun e => by rw [zero_pow two_ne_zero]; positivity
  refine ⟨fun q => κ * v071449 1 A B G K (q.1, q.2) / v071449 (M / 2) 0 0 1 0 (q.1, q.2), c, fun τ z w => ⟨?_, fun l hl => ?_⟩⟩
  · rintro hτ ⟨l, hl⟩
    have d0 : v071449 (M / 2) 0 0 1 0 (w384715 τ z w, 0) = w744651 M τ := by
      rw [w542446 w620623 rfl 0 w736210 τ z w M2 rfl (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (F := 1) fun _ _ => rfl, h0]
      simp only [Int.cast_zero, mul_zero, zero_smul, zero_pow two_ne_zero, zero_mul, zero_div, w287139, one_mul, w337609,
        dotProduct_zero, exp_zero, mul_one]
    have cd : ContDiffAt ℂ 1 (fun q => κ * v071449 1 A B G K q / v071449 (M / 2) 0 0 1 0 q) (w384715 τ z w, 0) :=
      (contDiffAt_const.mul (w236227 w620623 hA B hG τ z w qs one_pos w055576 hl)).div
        (w236227 w620623 rfl 0 w736210 τ z w qs M2 (w660314 w664351) hl) (d0 ▸ w273378 w410163 hg hτ 0)
    refine ⟨ContDiffAt.comp (f := fun q : w541248 (g + 1) × ℝ => (q.1, (q.2 : ℂ))) (w384715 τ z w, 0) (cd.restrict_scalars ℝ)
      (contDiff_fst.prodMk (ofRealCLM.contDiff.comp contDiff_snd)).contDiffAt, ?_⟩
    simp only [ofReal_zero]
    rw [d0, w542446 w620623 hA B hG τ z w one_pos hB ha hb (F := fun u => w544947 a.2.1 u * w544947 a.2.2 u) hF, w097175, hκ]
    simp only [Nat.cast_one, one_mul, Int.cast_natCast]
    ring
  · beta_reduce
    rw [w632441 w620623 hA B hG, w632441 w620623 rfl 0 w736210, ← h0, hc,
      w075604.v078602 w664351 ((w664351 (g + 1)).2.2.2.2.2.2.1 1 A B one_pos) hl Finset.univ y w001921]
    simp only [Int.cast_zero, mul_zero, zero_pow two_ne_zero, Real.exp_zero, ofReal_one, Nat.cast_one, one_mul,
      Int.cast_natCast, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e : ex (-p β) * ex (p β) = 1 := by rw [← w958366, neg_add_cancel, w287139]
    rw [w097175, show w268332 M _ _ _ = _ from hp β _]
    linear_combination (-(Real.exp (Real.pi * l * K ^ 2) * κ * y β *
      w942729 1 A B (fun u => F u * w337609 (W β) u) (w384715 τ z (w + l * I)) / w744651 M (w384715 τ z (w + l * I))) : ℂ) * e

end w056784.C.w394847
