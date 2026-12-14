import P.M98974
import P.M34780

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w439130.E.v692232.w727035
open w439130.E.v692232
open w548559 w548559.v028199

theorem w128818 : w625959 := by
  intro n q b c' hb hc' l p hp T hT
  classical
  have h1 : l + b ≤ 2 * ((l + b + 1) / 2) := by omega
  have h2 : 2 * ((l + b + 1) / 2) ≤ l + b + 1 := by omega
  unfold w734432 at hT ⊢
  generalize (l + b + 1) / 2 = h at h1 h2 hT ⊢
  set m := 4 ^ h - 1 with hm
  have h4 : m + 1 = 4 ^ h := by have := Nat.one_le_pow h 4 (by norm_num); omega
  have w110434 : (4 : ℕ) ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  have w404670 : 0 < T := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos hp _)) hT
  set z : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((1 : ℝ) / ((2 * T : ℕ) : ℝ)) with w080598
  have hz : z ^ (2 * T) = 2⁻¹ := by
    rw [w080598, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have : (1 : ℝ) / ((2 * T : ℕ) : ℝ) * ((2 * T : ℕ) : ℝ) = 1 := by
      rw [div_mul_cancel₀]; exact_mod_cast (by omega : 2 * T ≠ 0)
    rw [this, ENNReal.rpow_one]
  have w333658 : 0 < z := ENNReal.rpow_pos (by simp) (by simp)
  have w922698 : z < 1 := ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num))
    (div_pos one_pos (by exact_mod_cast (by omega : 0 < 2 * T)))
  have hx0 : 0 < z ^ 2 := pos_iff_ne_zero.2 (pow_ne_zero 2 w333658.ne')
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) w922698 two_ne_zero
  have w254762 : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul]; exact hz
  obtain ⟨hF0, w261015⟩ := w905617 (n := n) (m := m) hp hx1
  set F := v296260 (n := n) (m := m) (z ^ 2) (w544706 p) (fun _ => True) with w517647
  refine ⟨z ^ 2, hx0, hx1, ?_⟩
  have t1 : ∀ i : Fin n, 2 ^ b * v296260 (m := m) (z ^ 2) (w544706 p)
      (fun a => a.wt (w587820 p i) < l * T) ≤ 2 * F := by
    intro i
    have hl := w456075 (l := l) hp w254762 hT i
    apply v193183 l
    have hc : (2 : ℝ≥0∞) ^ (l + b) ≤ ((m + 2 : ℕ) : ℝ≥0∞) := by
      have : 2 ^ (l + b) ≤ m + 2 := by
        calc 2 ^ (l + b) ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) h1
          _ = m + 1 := by rw [h4, w110434]
          _ ≤ m + 2 := by omega
      exact_mod_cast this
    calc 2 ^ l * (2 ^ b * v296260 (m := m) (z ^ 2) (w544706 p) (fun a => a.wt (w587820 p i) < l * T))
        = 2 ^ (l + b) * v296260 (m := m) (z ^ 2) (w544706 p) (fun a => a.wt (w587820 p i) < l * T) := by
          rw [pow_add, mul_assoc]
      _ ≤ ((m + 2 : ℕ) : ℝ≥0∞) * v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => a.wt (w587820 p i) < l * T) := by gcongr
      _ ≤ 2 * 2 ^ l * F := hl
      _ = 2 ^ l * (2 * F) := by ring
  have t2 : ∀ i : Fin n, 2 ^ c' * v296260 (m := m) (z ^ 2) (w544706 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (w587820 p i)) ≤ 2 * F := by
    intro i
    have hu := w373365 (u := h + c') hp hz h4.le i
    apply v193183 h
    have hmono := w599539 (m := m) (z ^ 2) (w544706 p)
      (A := fun a => (l + (b + 1 + 2 * c')) * T < a.wt (w587820 p i))
      (B := fun a => 2 * (h + c') * T < a.wt (w587820 p i)) (fun a ha => lt_of_le_of_lt (by
        calc 2 * (h + c') * T = 2 * h * T + 2 * c' * T := by ring
          _ ≤ (l + b + 1) * T + 2 * c' * T := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T := by ring) ha)
    calc 2 ^ h * (2 ^ c' * v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (w587820 p i)))
        = 2 ^ (h + c') * v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (w587820 p i)) := by rw [pow_add, mul_assoc]
      _ ≤ 2 ^ (h + c') * v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => 2 * (h + c') * T < a.wt (w587820 p i)) := by gcongr
      _ ≤ 2 * 2 ^ h * F := hu
      _ = 2 ^ h * (2 * F) := by ring
  have hcast : ((m + 1 : ℕ) : ℝ≥0∞) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
    have : (m + 1) ^ n ≤ 2 ^ (l * n) * 2 ^ ((b + 1) * n) := by
      rw [h4, w110434, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num)
        (le_of_le_of_eq (Nat.mul_le_mul_right n h2) (by ring))
    exact_mod_cast this
  have w823203 : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ c' * v296260 (m := m) (z ^ 2) (w246166 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (w961203 p i0))
      ≤ (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
    intro e i0
    set E := ∑ i, e i with hE
    have hu := w484346 (u := h + c' + E) (l := l) hp hz h4.le i0
    have hmono := w599539 (m := m) (z ^ 2) (w246166 p)
      (A := fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (w961203 p i0))
      (B := fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (w961203 p i0))
      (fun a ha => ⟨ha.1, lt_of_le_of_lt (by
        calc 2 * (h + c' + E) * T = 2 * h * T + (2 * c' * T + 2 * T * E) := by ring
          _ ≤ (l + b + 1) * T + (2 * c' * T + 2 * T * E) := by gcongr
          _ = (l + (b + 1 + 2 * c')) * T + 2 * T * E := by ring) ha.2⟩)
    set S := v296260 (m := m) (z ^ 2) (w246166 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * E < a.wt (w961203 p i0)) with hS
    have w238992 : 2 ^ E * (2 ^ c' * S) ≤ 2 * 2 ^ ((b + 1) * n) * F := by
      apply v193183 (h + l * n)
      calc 2 ^ (h + l * n) * (2 ^ E * (2 ^ c' * S)) = 2 ^ (h + c' + E) * 2 ^ (l * n) * S := by ring
        _ ≤ 2 ^ (h + c' + E) * 2 ^ (l * n) * v296260 (m := m) (z ^ 2) (w246166 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ 2 * (h + c' + E) * T < a.wt (w961203 p i0)) := by
          gcongr
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := hu
        _ ≤ 2 * 2 ^ h * (2 ^ (l * n) * 2 ^ ((b + 1) * n)) * F := by gcongr
        _ = 2 ^ (h + l * n) * (2 * 2 ^ ((b + 1) * n) * F) := by ring
    calc 2 ^ c' * S = (2⁻¹) ^ E * (2 ^ E * (2 ^ c' * S)) := by
          rw [← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
            one_pow, one_mul]
      _ ≤ _ := by gcongr
  have s1 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, v296260 (m := m) (z ^ 2) (w544706 p)
      (fun a => a.wt (w587820 p i) < l * T)) ≤ F := by
    apply v193183 b
    calc 2 ^ b * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => a.wt (w587820 p i) < l * T)))
        = 4 * q * ∑ i : Fin n, 2 ^ b * v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => a.wt (w587820 p i) < l * T) := by rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t1 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ b * F := by gcongr; exact_mod_cast hb
  have s2 : 4 * ((q : ℝ≥0∞) * ∑ i : Fin n, v296260 (m := m) (z ^ 2) (w544706 p)
      (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (w587820 p i))) ≤ F := by
    apply v193183 c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑ i : Fin n, v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (w587820 p i))))
        = 4 * q * ∑ i : Fin n, 2 ^ c' * v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (w587820 p i)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 4 * q * ∑ i : Fin n, 2 * F := by
          gcongr 4 * q * ?_; exact Finset.sum_le_sum fun i _ => t2 i
      _ = ((8 * q * n : ℕ) : ℝ≥0∞) * F := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ c' * F := by
          gcongr
          exact_mod_cast le_trans (le_trans (Nat.le_mul_of_pos_right _ (by positivity))
            (Nat.le_mul_of_pos_right _ (by positivity))) hc'
  have w624511 : 4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, v296260 (m := m) (z ^ 2) (w246166 p)
      (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
        (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (w961203 p i0))) ≤ F := by
    apply v193183 c'
    calc 2 ^ c' * (4 * ((q : ℝ≥0∞) * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, v296260 (m := m) (z ^ 2)
          (w246166 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (w961203 p i0))))
        = 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n, 2 ^ c' * v296260 (m := m) (z ^ 2)
          (w246166 p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
            (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (w961203 p i0)) := by
          simp_rw [← Finset.mul_sum]; rw [ENNReal.tsum_mul_left]; ring
      _ ≤ 4 * q * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
          (2⁻¹) ^ (∑ i, e i) * (2 * 2 ^ ((b + 1) * n) * F) := by
          gcongr 4 * q * ?_
          exact ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i0 _ => w823203 e i0
      _ = 4 * q * (n * (2 * 2 ^ ((b + 1) * n) * F) *
          ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun e => by ring
      _ = ((8 * q * n * 2 ^ n * 2 ^ ((b + 1) * n) : ℕ) : ℝ≥0∞) * F := by
          rw [w482107]; push_cast; ring
      _ ≤ 2 ^ c' * F := by gcongr; exact_mod_cast hc'
  have key := add_le_add (add_le_add s1 s2) w624511
  have w341115 : 3 * F < 4 * F := by
    rw [mul_comm 3, mul_comm 4]; exact ENNReal.mul_lt_mul_right hF0 w261015 (by norm_num)
  by_contra w713276
  push Not at w713276
  have : 4 * F ≤ 3 * F := by
    calc 4 * F ≤ 4 * ((q : ℝ≥0∞) * (∑ i : Fin n, v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => a.wt (w587820 p i) < l * T)
        + ∑ i : Fin n, v296260 (m := m) (z ^ 2) (w544706 p)
          (fun a => (l + (b + 1 + 2 * c')) * T < a.wt (w587820 p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, v296260 (m := m) (z ^ 2) (w246166 p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
              (l + (b + 1 + 2 * c')) * T + 2 * T * ∑ i, e i < a.wt (w961203 p i0)))) := by
          gcongr
      _ = _ := by ring
      _ ≤ F + F + F := key
      _ = 3 * F := by ring
  exact absurd w341115 (not_lt.2 this)

end w439130.E.v692232.w727035

end

end

section

open MvPolynomial
open scoped ENNReal BigOperators
noncomputable section
namespace w439130.E.v692232.w727035
open w439130.E.v692232

open w548559 w548559.w992120 in
theorem w162354 : w837412 := by
  classical
  intro n q c m l hm p _ T hT k _ _ B'
  obtain ⟨x, hx0, hx1, hx⟩ := hm p (Fact.out : p.Prime).pos T hT
  obtain ⟨u, hu0, hu⟩ := w701961 (A := v174850 n m) (C := Option (Fin q) × w895908 p n m l c T)
    (k := k) (fun a => a.wt (w544706 p)) (fun cc => w499190 p n m l c T cc.2) hx0 hx1
    (by rw [w990455]; simpa [v296260] using hx)
    (fun cc a' => v152324 p n m l c T (cc.1.elim 1 B') cc.2 a')
    (fun cc a' h => w648972 _ cc.2 a' h)
  have hnone : ∀ cc, (u.sum fun a t => t * v152324 p n m l c T (1 : Matrix (Fin n) (Fin n)
      (WittVector p k)) cc a) = 0 := fun cc => hu (none, cc)
  have hsome : ∀ b cc, (u.sum fun a t => t * v152324 p n m l c T (B' b) cc a) = 0 :=
    fun b cc => hu (some b, cc)
  refine ⟨v185148 u, w284890 hu0, w087870 u, ?_, fun b i => w920545 (hsome b) i,
    fun b e i0 i => w845383 (B' b) e i0 i (w478423 (hsome b) i),
    fun b e i0 => w195994 (hsome b) e i0⟩
  intro d hd
  obtain ⟨a, rfl⟩ := w293948 (w087870 u) hd
  have w974735 : ∀ i, a.wt (w587820 p i) ≤ (l + c) * T := fun i => by
    have := w920545 hnone i (v602423 a) (by rwa [v834731, w323136])
    rwa [w862201] at this
  rw [w862201, w680238]
  calc ∑ i, a.wt (w587820 p i) ≤ ∑ _i : Fin n, (l + c) * T := Finset.sum_le_sum fun i _ => w974735 i
    _ = n * ((l + c) * T) := by simp

open w357961.w560388.w846893 in
theorem w784449 : w535304 := by
  intro c m l hm p _ K _ _ _ r T hr hT
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K
      (w295993.w195560 (WittVector p K))
  obtain ⟨Q, rfl⟩ := w295993.w017704 hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w404670 : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), w299747.2 ⟨fun i => w606670.2 fun a ha => ?_, ?_⟩⟩
  · have w974735 := hP.up 0 i
    rw [show w295993.w195560 (WittVector p K) 0 = 1 from rfl, w548559.v834731, w548559.w323136] at w974735
    have hinj : Function.Injective fun v : v973332 (w158898 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := w974735 _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [w295993.w821036, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  · intro v e he w270717
    refine w201001.2 fun I a ha => ?_
    have h := w295993.w053200 hP v (Nat.not_dvd_of_pos_of_lt he (w270717.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg w404670 (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [w295993.w846341, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _),
        div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith

end w439130.E.v692232.w727035

end

end
