import P.M18618
import P.M84051
import P.M10674
import P.M88122

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 v767560

namespace w597945
section Weights
variable {n : ℕ} (j : Fin n)
theorem w753223 (l : ℕ) : w499190 (fun i => w685963 j (false, i)) l = if l ≤ j then 1 else 0 := by
  rw [w499190, Finset.sum_eq_single j (fun i _ h => by simp [w685963, h]) (by simp)]
  simp [w685963]
theorem w757406 {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = j then f i else 0) = if 0 < (j : ℕ) then f (j - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext (by simp; omega))) (by simp),
      if_pos (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
theorem w067928 (l : ℕ) : w499190 (fun i => w685963 j (true, i)) l = if l + 1 ≤ j then 1 else 0 := by
  rw [w499190, Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (if l ≤ (i : ℕ) then 1 else 0) else 0)
    fun i _ => by simp only [w685963, if_true]; split_ifs <;> rfl, w757406 j fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
theorem w903596 : w004246 (fun i => w685963 j (false, i)) fun i => w685963 j (true, i) := fun l => by
  simp only [w753223, w067928]
  refine ⟨?_, ?_, le_rfl⟩ <;> split_ifs <;> first | omega | simp
theorem w414012 (κ : ℝ) :
    w075803.v296260 n κ (fun i => w685963 j (false, i)) - w075803.v296260 n κ (fun i => w685963 j (true, i)) = κ := by
  rw [w075803.v296260, w075803.v296260, Finset.sum_eq_single j (fun i _ h => by simp [w685963, h]) (by simp),
    Finset.sum_congr rfl (g := fun i : Fin n => if (i : ℕ) + 1 = j then (((i : ℕ) : ℝ) + 1) * κ else 0)
      fun i _ => by simp only [w685963, if_true]; split_ifs <;> simp, w757406 j fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    simp [w685963]
    ring
  · simp [w685963, Nat.eq_zero_of_not_pos h]
theorem w529149 {A : v166225} (S : v501792 A n) :
    S.κ ≤ w113447 S (w685963 j) 0 ^ 2 ∧ w113447 S (w685963 j) 0 ^ 2 ≤ n * S.κ * (∑ q, (w685963 j q : ℝ)) ^ 2 := by
  have w450000 := S.w963999
  have w586492 : ∀ x y, 0 ≤ v376252 Bool n S.κ x y := fun x y => by unfold v376252; split_ifs <;> positivity
  have g1 : ∀ x y, v376252 Bool n S.κ x y ≤ n * S.κ := fun x y => by
    unfold v376252
    split_ifs
    · refine mul_le_mul_of_nonneg_right ?_ w450000
      exact_mod_cast (show min (x.2 : ℕ) y.2 + 1 ≤ n by have := x.2.2; omega)
    · positivity
  have t0 : ∀ x y, 0 ≤ (w685963 j x : ℝ) * v376252 Bool n S.κ x y * w685963 j y := fun x y =>
    mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (w586492 x y)) (NNReal.coe_nonneg _)
  simp only [w113447, w915440, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => t0 x y)]
  constructor
  · refine le_trans ?_ ((Finset.single_le_sum (fun y _ => t0 (false, j) y) (Finset.mem_univ (false, j))).trans
      (Finset.single_le_sum (f := fun x => ∑ y, (w685963 j x : ℝ) * v376252 Bool n S.κ x y * w685963 j y)
        (fun x _ => Finset.sum_nonneg fun y _ => t0 x y) (Finset.mem_univ (false, j))))
    simp only [w685963, v376252, Bool.false_eq_true, if_false, if_true, NNReal.coe_one, one_mul, mul_one, min_self]
    exact le_mul_of_one_le_left w450000 (le_add_of_nonneg_left (Nat.cast_nonneg _))
  · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := mul_le_mul_of_nonneg_left (g1 x y) (mul_nonneg (w685963 j x).coe_nonneg (w685963 j y).coe_nonneg)
    linarith
end Weights

def w284285 {R 𝒜 : Type} [CommRing R] (w : 𝒜 → R) (s : R) : Bool → 𝒜 ⊕ 𝒜 → R :=
  fun b => cond b (Sum.elim 0 w) (Sum.elim w fun l => s * w l)
def shift {𝒜 : Type} (N : ℤ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 ⊕ 𝒜 → ℤ := Sum.elim (fun α => N * v (.inr α)) 0
def v467792 {K : ℕ} (v : Fin (K + 2)) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 2⁻¹

theorem w780854 {R 𝒜 : Type} [CommRing R] [Fintype 𝒜] (w : 𝒜 → R) (N : ℤ) :
    w673423 (fun v => v + shift N v) (w284285 w 0) (w284285 w N) := by
  refine ⟨⟨fun v v' => funext fun x => ?_, fun v => ⟨v + shift (-N) v, funext fun x => ?_⟩⟩, fun b v => ?_⟩
  · cases x <;> simp [shift]
    ring
  · cases x <;> simp [shift]
  · cases b <;> simp [v489398, w284285, shift, Fintype.sum_sum_type, mul_add, Finset.sum_add_distrib, mul_left_comm, mul_assoc]
theorem w162352 {A : v166225} {𝒜 : Type} (P : A.w682678) (w : 𝒜 → A.v129527) (s : A.v129527) :
    (Matrix.of fun α l => P.2 (w284285 w s α l)) =
      w771942 (fun _ : Unit => false) (fun _ => true) (P.2 s) (Matrix.of fun α l => P.2 (w284285 w 0 α l)) := by
  ext b l : 1
  cases b <;> cases l <;> simp [w284285, w771942]
theorem w534021 {K : ℕ} (a b : ℝ) : ∑ v : Fin (K + 2), (if (v : ℕ) < 2 then a else b) = 2 * a + K * b := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_congr rfl fun i _ => if_neg (by simp)]
  simp
  ring
theorem w887932 (K : ℕ) : ∑ v : Fin (K + 2), (v467792 v : ℝ) = 2 + K / 2 := by
  rw [Finset.sum_congr rfl (g := fun v : Fin (K + 2) => if (v : ℕ) < 2 then (1 : ℝ) else 2⁻¹)
    fun v _ => by unfold v467792; split_ifs <;> simp, w534021]
  ring
theorem w274152 (w755921 : w312431) {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {K : ℕ} {u y z : Fin (K + 2) → X}
    {r ρ e : ℝ} (w575353 : 0 < r) (he : 2 * e ≤ r) (hz : ∀ v, w225675 (z v) = r) (hy : ∀ v, w225675 (y v) = ρ)
    (hd : ∀ v, dist (y v) (z v) ≤ e) (hu : ∀ v, dist (u v) (v467792 v • y v) ≤ 2) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e) - K * e ^ 2 ≤ ∑ v, r * (r - dist (u v) (z v)) := by
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (f := fun v : Fin (K + 2) =>
    if (v : ℕ) < 2 then r * (ρ - 2 * e - 2) else r * (ρ / 2 - e ^ 2 / r - 2)) fun v _ => ?_)
  · rw [w534021]
    field_simp
    ring
  · have w881442 := dist_triangle (u v) (v467792 v • y v) (z v)
    have hu := hu v
    unfold v467792 at w881442 hu
    split_ifs at w881442 hu ⊢
    · have : ρ ≤ e + r := hy v ▸ (dist_triangle (y v) (z v) 0).trans (add_le_add (hd v) (hz v).le)
      rw [one_smul] at w881442 hu
      exact mul_le_mul_of_nonneg_left (by linarith [hd v]) w575353.le
    · have := w755921 (y v) (z v) r e (hz v) (hd v) w575353 he
      rw [hy v] at this
      exact mul_le_mul_of_nonneg_left (by linarith) w575353.le
theorem w965740 {h S k r e G lam κ₁ : ℝ} (h0 : 0 ≤ h) (w450000 : 0 ≤ k) (e0 : 0 ≤ e) (w146188 : 0 < lam) (hr : lam / 2 ≤ r)
    (hh : h ≤ k * (r + e)) (hG : (S - h) * r ≤ G) (w400965 : 0 ≤ G) (w979360 : G ≤ lam ^ 2 / 2) (hκ : G + e * lam ≤ κ₁) :
    h * (S - h) ≤ k * κ₁ := by
  rcases le_total (S - h) 0 with d | d
  · exact (mul_nonpos_of_nonneg_of_nonpos h0 d).trans (mul_nonneg w450000 (le_trans (by positivity) hκ))
  · have h₁ : S - h ≤ lam := le_of_mul_le_mul_right (by nlinarith [mul_le_mul_of_nonneg_left hr d]) (half_pos w146188)
    have h₂ := mul_le_mul_of_nonneg_left h₁ e0
    calc h * (S - h) ≤ k * (r + e) * (S - h) := mul_le_mul_of_nonneg_right hh d
      _ = k * ((S - h) * r + e * (S - h)) := by ring
      _ ≤ k * κ₁ := mul_le_mul_of_nonneg_left (by linarith) w450000
end w597945

end w439130.w906888.w682013
