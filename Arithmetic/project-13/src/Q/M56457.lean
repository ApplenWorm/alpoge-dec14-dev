module
public import Q.M15210

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial Finset
open scoped Polynomial ENNReal
namespace w023155

theorem w594090 (m : ℕ) :
    (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2 ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, prod_range_succ (fun j => 2 * j + 1), mul_pow, mul_pow]
    have key : 4 * (m + 1) * (2 * (m + 1) + 2) ^ 2 ≤ 4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2 := by
      ring_nf; nlinarith
    calc (∏ j ∈ range (m + 1), (2 * j + 2)) ^ 2 * (2 * (m + 1) + 2) ^ 2
        ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 * (2 * (m + 1) + 2) ^ 2 :=
          Nat.mul_le_mul_right _ ih
      _ = (4 * (m + 1) * (2 * (m + 1) + 2) ^ 2) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by ring
      _ ≤ (4 * (m + 1 + 1) * (2 * (m + 1) + 1) ^ 2) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 :=
          Nat.mul_le_mul_right _ key
      _ = _ := by ring

theorem w872700 {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range (m + 1), (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range (m + 1), (2 * j + 1) := by
  rw [← Nat.pow_le_pow_iff_left two_ne_zero]
  calc _ ≤ 4 * (m + 1) * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := w594090 m
    _ ≤ 4 * 4 ^ h * (∏ j ∈ range (m + 1), (2 * j + 1)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm h 2, pow_mul]; norm_num

theorem w578187 {m h : ℕ} (hh : m + 1 ≤ 4 ^ h) :
    ∏ j ∈ range m, (2 * j + 2) ≤ 2 * 2 ^ h * ∏ j ∈ range m, (2 * j + 1) := by
  rcases m with _ | m
  · have := Nat.one_le_two_pow (n := h); simp; omega
  · exact w872700 (by omega)

theorem w531782 (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 4) = (m + 1) * ∏ j ∈ range m, (2 * j + 2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [prod_range_succ, prod_range_succ, ih]; ring

theorem w011875 {ι : Type*} (s : Finset ι) (A B : ι → ℕ) (c : ℕ) (hB : ∀ j ∈ s, 0 < B j)
    (F F' : ι → ℝ≥0∞) (h : ∀ j ∈ s, (B j : ℝ≥0∞) * F' j ≤ A j * F j)
    (hc : ∏ j ∈ s, A j ≤ c * ∏ j ∈ s, B j) : ∏ j ∈ s, F' j ≤ c * ∏ j ∈ s, F j := by
  have h1 : (∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F' j ≤ (∏ j ∈ s, (B j : ℝ≥0∞)) * (c * ∏ j ∈ s, F j) := by
    rw [← prod_mul_distrib]
    calc _ ≤ ∏ j ∈ s, ((A j : ℝ≥0∞) * F j) := prod_le_prod h
      _ = (∏ j ∈ s, (A j : ℝ≥0∞)) * ∏ j ∈ s, F j := prod_mul_distrib
      _ ≤ (c * ∏ j ∈ s, (B j : ℝ≥0∞)) * ∏ j ∈ s, F j := by
          gcongr; exact_mod_cast hc
      _ = _ := by ring
  have w713276 : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ 0 := by
    rw [prod_ne_zero_iff]; intro j hj; exact_mod_cast (hB j hj).ne'
  have hnt : (∏ j ∈ s, (B j : ℝ≥0∞)) ≠ ⊤ := ENNReal.prod_ne_top (fun j _ => ENNReal.natCast_ne_top _)
  exact (ENNReal.mul_le_mul_iff_right w713276 hnt).1 h1

theorem w557721 {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) : z < 1 := by
  by_contra hc; push Not at hc
  have : 1 ≤ z ^ (2 * T) := one_le_pow₀ hc
  rw [hz] at this
  exact absurd this (by norm_num)

theorem v455516 {x : ℝ≥0∞} (hx : x < 1) {c d e : ℕ} (he : 0 < e) (hc : 0 < c) (hcd : c ≤ d) :
    (c : ℝ≥0∞) * (1 - x ^ (c * e))⁻¹ ≤ d * (1 - x ^ (d * e))⁻¹ := by
  have := w097413 hx (α := d * e) (β := c * e) (Nat.mul_pos hc he) (Nat.mul_le_mul_right _ hcd)
  push_cast at this
  have w713276 : (e : ℝ≥0∞) ≠ 0 := by exact_mod_cast he.ne'
  rw [mul_comm (c : ℝ≥0∞) e, mul_comm (d : ℝ≥0∞) e, mul_assoc, mul_assoc] at this
  exact (ENNReal.mul_le_mul_iff_right w713276 (ENNReal.natCast_ne_top _)).1 this

theorem w406458 {n m : ℕ} (w : V n → ℕ) (a b : v174850 n m) : v174850.wt w (a + b) = v174850.wt w a + v174850.wt w b := by
  unfold v174850.wt; simp [add_mul, sum_add_distrib]

theorem w474159 {n m : ℕ} {x c : ℝ≥0∞} (hx : x ≤ 1) (w D : V n → ℕ) (K : ℕ) (A : v174850 n m → Prop)
    (hD : ∀ v, D v ≤ 2 * w v) (hA : ∀ a, A a → K ≤ a.wt D) (hc : c * x ^ K ≤ 1) :
    c * v296260 (x ^ 2) w A ≤
      ∏ v : Fin n × Fin (m + 1), (1 - x ^ (2 * w (v.1, v.2.val) - D (v.1, v.2.val)))⁻¹ := by
  rw [← w077335 x (fun v => 2 * w v - D v)]
  unfold v296260
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun a => ?_
  have hsum : a.wt (fun v => 2 * w v - D v) + a.wt D = 2 * a.wt w := by
    unfold v174850.wt; rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_add, Nat.sub_add_cancel (hD _)]; ring
  by_cases h1 : A a
  · rw [if_pos h1, if_pos trivial]
    calc c * (x ^ 2) ^ a.wt w = x ^ a.wt (fun v => 2 * w v - D v) * (c * x ^ a.wt D) := by
          rw [← pow_mul, ← hsum, pow_add]; ring
      _ ≤ x ^ a.wt (fun v => 2 * w v - D v) * (c * x ^ K) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' hx (hA a h1)))
      _ ≤ x ^ a.wt (fun v => 2 * w v - D v) * 1 := mul_le_mul' le_rfl hc
      _ = _ := mul_one _
  · rw [if_neg h1]; simp

theorem w835592 {z : ℝ≥0∞} {T : ℕ} (hz : z ^ (2 * T) = 2⁻¹) (u : ℕ) :
    (2 : ℝ≥0∞) ^ u * z ^ (2 * u * T) = 1 := by
  rw [show 2 * u * T = 2 * T * u by ring, pow_mul, hz, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]

theorem w502937 {n m : ℕ} (z : ℝ≥0∞) (w : V n → ℕ) :
    v296260 (n := n) (m := m) (z ^ 2) w (fun _ => True) =
      ∏ v : Fin n × Fin (m + 1), (1 - z ^ (2 * w (v.1, v.2.val)))⁻¹ := by
  rw [w077335]; simp only [← pow_mul]

end w023155

open w023155 in
theorem w373365 {n m p T u h : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i : Fin n) :
    2 ^ u * v296260 (m := m) (z ^ 2) (w544706 p) (fun a => 2 * u * T < a.wt (w587820 p i)) ≤
      2 * 2 ^ h * v296260 (n := n) (m := m) (z ^ 2) (w544706 p) (fun _ => True) := by
  have w922698 := w557721 hz
  have hD : ∀ v : V n, w587820 p i v ≤ 2 * w544706 p v := by
    intro v; unfold w587820 w544706; split_ifs
    · have : p ^ v.2 ≤ (v.2 + 1) * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
  refine (w474159 w922698.le (w544706 p) (w587820 p i) (2 * u * T) _ hD (fun a ha => ha.le)
    (w835592 hz u).le).trans ?_
  rw [w502937]
  have key := w011875 (univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if v.1 = i then 2 * v.2.val + 2 else 1) (fun v => if v.1 = i then 2 * v.2.val + 1 else 1)
    (2 * 2 ^ h) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * w544706 p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * w544706 p (v.1, v.2.val) - w587820 p i (v.1, v.2.val)))⁻¹) ?_ ?_
  · push_cast at key; exact key
  · intro v _
    by_cases w573381 : v.1 = i
    · simp only [w573381, if_true, w587820, w544706]
      have e1 : 2 * ((v.2.val + 1) * p ^ v.2.val) - p ^ v.2.val = (2 * v.2.val + 1) * p ^ v.2.val := by
        apply Nat.sub_eq_of_eq_add; ring
      have e2 : 2 * ((v.2.val + 1) * p ^ v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by ring
      rw [e1, e2]
      have := v455516 w922698 (c := 2 * v.2.val + 1) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
        (pow_pos hp _) (by omega) (by omega)
      push_cast at this ⊢; exact this
    · simp [w573381, w587820]
  · rw [Fintype.prod_prod_type, Fintype.prod_prod_type,
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp),
      Finset.prod_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    rw [Fin.prod_univ_eq_prod_range (fun j => 2 * j + 2), Fin.prod_univ_eq_prod_range (fun j => 2 * j + 1)]
    exact w872700 hh

open w023155 in
theorem w484346 {n m p T u h l : ℕ} (hp : 0 < p) {z : ℝ≥0∞} (hz : z ^ (2 * T) = 2⁻¹)
    (hh : m + 1 ≤ 4 ^ h) (i0 : Fin n) :
    2 ^ u * 2 ^ (l * n) * v296260 (m := m) (z ^ 2) (w246166 p)
        (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (w961203 p i0)) ≤
      2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * v296260 (n := n) (m := m) (z ^ 2) (w544706 p) (fun _ => True) := by
  have w922698 := w557721 hz
  set s : v174850 n m := fun v => if (v.2 : ℕ) = 0 then l * T else 0 with hs
  have hws : v174850.wt (w246166 p) s = n * (l * T) := by
    unfold v174850.wt; rw [Fintype.sum_prod_type]; simp [hs, Fin.sum_univ_succ, w246166]
  have hwy : v174850.wt (w961203 p i0) s = 0 := by
    unfold v174850.wt; refine Finset.sum_eq_zero fun v _ => ?_
    simp only [hs, w961203]; split_ifs <;> simp_all
  have w795422 : 2 ^ (l * n) * v296260 (m := m) (z ^ 2) (w246166 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (w961203 p i0)) ≤
      v296260 (m := m) (z ^ 2) (w246166 p) (fun a => 2 * u * T < a.wt (w961203 p i0)) := by
    unfold v296260
    rw [← ENNReal.tsum_mul_left, ← (add_left_injective s).tsum_eq]
    · refine ENNReal.tsum_le_tsum fun b => ?_
      by_cases hb : (∀ i, l * T ≤ (b + s) (i, 0)) ∧ 2 * u * T < (b + s).wt (w961203 p i0)
      · rw [if_pos hb]
        rw [w406458, hwy, add_zero] at hb
        rw [if_pos hb.2, w406458, hws, pow_add]
        have e : (z ^ 2) ^ (n * (l * T)) = z ^ (2 * (l * n) * T) := by
          rw [← pow_mul]; congr 1; ring
        rw [e, mul_left_comm, w835592 hz, mul_one]
      · rw [if_neg hb]; simp
    · intro a ha
      have hP : (∀ i, l * T ≤ a (i, 0)) ∧ 2 * u * T < a.wt (w961203 p i0) := by
        by_contra hc; exact ha (by simp only; rw [if_neg hc, mul_zero])
      refine ⟨a - s, ?_⟩
      funext v
      simp only [Pi.add_apply, Pi.sub_apply, hs]
      split_ifs with w573381
      · have : v = (v.1, 0) := Prod.ext rfl (Fin.ext w573381)
        have h2 := hP.1 v.1
        rw [← this] at h2
        omega
      · simp
  rw [mul_assoc]
  refine (mul_le_mul' le_rfl w795422).trans ?_
  have hD : ∀ v : V n, w961203 p i0 v ≤ 2 * w246166 p v := by
    intro v; unfold w961203 w246166; split_ifs with h1 h2
    · exact absurd h2 h1.2
    · have : p ^ v.2 ≤ v.2 * p ^ v.2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine (w474159 w922698.le (w246166 p) (w961203 p i0) (2 * u * T) _ hD (fun a ha => ha.le)
    (w835592 hz u).le).trans ?_
  rw [w502937]
  have hc : ∏ v : Fin n × Fin (m + 1), (if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2) ≤
      2 * 2 ^ h * (m + 1) ^ n * ∏ v : Fin n × Fin (m + 1),
        (if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ)) := by
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    have w719260 : ∀ i : Fin n, ∏ j : Fin (m + 1), (if (j : ℕ) = 0 then 1 else 2 * (j : ℕ) + 2) ≤
        ((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ)) := by
      intro i
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.val_zero, if_true, one_mul, Fin.val_succ, Nat.add_one_ne_zero, if_false]
      have hA : ∏ k : Fin m, (2 * ((k : ℕ) + 1) + 2) = ∏ k ∈ range m, (2 * k + 4) := by
        rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by ring
      rw [hA, w531782]
      split_ifs with hi
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1) - 1) = ∏ k ∈ range m, (2 * k + 1) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by omega
        rw [hB]
        calc (m + 1) * ∏ k ∈ range m, (2 * k + 2) ≤ (m + 1) * (2 * 2 ^ h * ∏ k ∈ range m, (2 * k + 1)) :=
              Nat.mul_le_mul_left _ (w578187 hh)
          _ = _ := by ring
      · have hB : ∏ k : Fin m, (2 * ((k : ℕ) + 1)) = ∏ k ∈ range m, (2 * k + 2) := by
          rw [← Fin.prod_univ_eq_prod_range]; exact prod_congr rfl fun k _ => by ring
        rw [hB, mul_one]
    calc _ ≤ ∏ i : Fin n, (((m + 1) * if i = i0 then 2 * 2 ^ h else 1) * ∏ j : Fin (m + 1),
          (if (j : ℕ) = 0 then 1 else if i = i0 then 2 * (j : ℕ) - 1 else 2 * (j : ℕ))) :=
          prod_le_prod fun i _ => w719260 i
      _ = _ := by
          rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
            prod_ite_eq' univ i0]
          simp only [mem_univ, if_true]; ring
  have key := w011875 (univ : Finset (Fin n × Fin (m + 1)))
    (fun v => if (v.2 : ℕ) = 0 then 1 else 2 * (v.2 : ℕ) + 2)
    (fun v => if (v.2 : ℕ) = 0 then 1 else if v.1 = i0 then 2 * (v.2 : ℕ) - 1 else 2 * (v.2 : ℕ))
    (2 * 2 ^ h * (m + 1) ^ n) (fun v _ => by split_ifs <;> omega)
    (fun v => (1 - z ^ (2 * w544706 p (v.1, v.2.val)))⁻¹)
    (fun v => (1 - z ^ (2 * w246166 p (v.1, v.2.val) - w961203 p i0 (v.1, v.2.val)))⁻¹) ?_ hc
  · push_cast at key ⊢; exact key
  · intro v _
    have w503105 : 2 * w544706 p (v.1, v.2.val) = (2 * v.2.val + 2) * p ^ v.2.val := by unfold w544706; ring
    by_cases hj : (v.2 : ℕ) = 0
    · have hw1 : 2 * w246166 p (v.1, v.2.val) - w961203 p i0 (v.1, v.2.val) = 2 := by
        unfold w246166 w961203; rw [if_pos hj, if_neg (fun h => h.2 hj)]
      rw [if_pos hj, if_pos hj, hw1, w503105, hj]; simp
    · rw [if_neg hj, if_neg hj, w503105]
      have hq : 0 < p ^ v.2.val := pow_pos hp _
      by_cases w573381 : v.1 = i0
      · have hw1 : 2 * w246166 p (v.1, v.2.val) - w961203 p i0 (v.1, v.2.val) =
            (2 * v.2.val - 1) * p ^ v.2.val := by
          unfold w246166 w961203; rw [if_neg hj, if_pos ⟨w573381, hj⟩, Nat.sub_mul, one_mul, mul_assoc]
        rw [if_pos w573381, hw1]
        have := v455516 w922698 (c := 2 * v.2.val - 1) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
          hq (by omega) (by omega)
        push_cast at this ⊢; exact this
      · have hw1 : 2 * w246166 p (v.1, v.2.val) - w961203 p i0 (v.1, v.2.val) =
            (2 * v.2.val) * p ^ v.2.val := by
          unfold w246166 w961203; rw [if_neg hj, if_neg (fun h => w573381 h.1), Nat.sub_zero]; ring
        rw [if_neg w573381, hw1]
        have := v455516 w922698 (c := 2 * v.2.val) (d := 2 * v.2.val + 2) (e := p ^ v.2.val)
          hq (by omega) (by omega)
        push_cast at this ⊢; exact this

end w548559
