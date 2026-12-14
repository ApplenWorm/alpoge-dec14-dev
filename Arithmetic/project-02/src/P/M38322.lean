import Mathlib

namespace w439130.w705092.w541206.v476208.w699403

open PowerSeries

variable {E : Type} [Field E] {v : AbsoluteValue E ℝ}

private theorem w964594 (w573381 : IsNonarchimedean v) {α : Type} (s : Finset α) (g : α → E) {t c : ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (hg : ∀ i ∈ s, v (g i) * t ≤ c) : v (∑ i ∈ s, g i) * t ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    calc v (g j + ∑ i ∈ s, g i) * t ≤ max (v (g j)) (v (∑ i ∈ s, g i)) * t :=
          mul_le_mul_of_nonneg_right (w573381 _ _) ht
      _ ≤ c := by
        rw [max_mul_of_nonneg _ _ ht]
        exact max_le (hg j (Finset.mem_insert_self j s)) (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private theorem w824023 (w573381 : IsNonarchimedean v) {x y : E} {t c : ℝ} (ht : 0 ≤ t)
    (hx : v x * t ≤ c) (hy : v y * t ≤ c) : v (x - y) * t ≤ c := by
  rw [sub_eq_add_neg]
  calc v (x + -y) * t ≤ max (v x) (v (-y)) * t := mul_le_mul_of_nonneg_right (w573381 _ _) ht
    _ ≤ c := by
      rw [max_mul_of_nonneg _ _ ht, AbsoluteValue.map_neg]
      exact max_le hx hy

private theorem w916048 {k : ℕ} (hk : 0 < k) : coeff k (1 : PowerSeries E) = 0 := by
  rw [coeff_one]
  simp [hk.ne']

private def w991490 (v : AbsoluteValue E ℝ) (r c : ℝ) (W : ℕ) (q : PowerSeries E) : Prop :=
  ∀ k ≤ W, v (coeff k q) * r ^ k ≤ c

private theorem w991490.add (w573381 : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p q : PowerSeries E} (hr : 0 ≤ r)
    (hp : w991490 v r c W p) (hq : w991490 v r c W q) : w991490 v r c W (p + q) := by
  intro k hk
  rw [map_add]
  calc v (coeff k p + coeff k q) * r ^ k ≤ max (v (coeff k p)) (v (coeff k q)) * r ^ k :=
        mul_le_mul_of_nonneg_right (w573381 _ _) (pow_nonneg hr k)
    _ ≤ c := by
      rw [max_mul_of_nonneg _ _ (pow_nonneg hr k)]
      exact max_le (hp k hk) (hq k hk)

private theorem w991490.v121055 (w573381 : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p q : PowerSeries E} (hr : 0 ≤ r)
    (hp : w991490 v r c W p) (hq : w991490 v r c W q) : w991490 v r c W (p - q) := by
  rw [sub_eq_add_neg]
  refine hp.add w573381 hr fun k hk => ?_
  rw [map_neg, AbsoluteValue.map_neg]
  exact hq k hk

private theorem w991490.mono {r c d : ℝ} {W : ℕ} {q : PowerSeries E} (hq : w991490 v r c W q)
    (hcd : c ≤ d) : w991490 v r d W q :=
  fun k hk => (hq k hk).trans hcd

private theorem w991490.v078602 (w573381 : IsNonarchimedean v) {r c : ℝ} {W : ℕ} (hr : 0 ≤ r) (hc : 0 ≤ c)
    {α : Type} (s : Finset α) (g : α → PowerSeries E) (hg : ∀ i ∈ s, w991490 v r c W (g i)) :
    w991490 v r c W (∑ i ∈ s, g i) := by
  intro k hk
  rw [map_sum]
  exact w964594 w573381 s _ (pow_nonneg hr k) hc fun i hi => hg i hi k hk

private theorem w991490.v122109 {r : ℝ} {W : ℕ} : w991490 v r 1 W 1 := by
  intro k _
  rw [coeff_one]
  split_ifs with h
  · simp [h]
  · simp

private theorem w991490.v338785 {r c : ℝ} {W : ℕ} {q : PowerSeries E} (x : E)
    (hq : w991490 v r c W q) : w991490 v r (v x * c) W (C x * q) := by
  intro k hk
  rw [coeff_C_mul, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hq k hk) (v.nonneg x)

private theorem w991490.w893137 (w573381 : IsNonarchimedean v) {r c : ℝ} {K : ℕ} {p q : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c)
    (h : ∀ i j, i + j ≤ K → v (coeff i p) * r ^ i * (v (coeff j q) * r ^ j) ≤ c) :
    w991490 v r c K (p * q) := by
  intro k hk
  rw [coeff_mul]
  refine w964594 w573381 _ _ (pow_nonneg hr k) hc fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [map_mul, ← hx, pow_add]
  calc v (coeff x.1 p) * v (coeff x.2 q) * (r ^ x.1 * r ^ x.2)
      = v (coeff x.1 p) * r ^ x.1 * (v (coeff x.2 q) * r ^ x.2) := by ring
    _ ≤ c := h x.1 x.2 (by omega)

private theorem w991490.mul (w573381 : IsNonarchimedean v) {r c d : ℝ} {W : ℕ} {p q : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : w991490 v r c W p) (hq : w991490 v r d W q) :
    w991490 v r (c * d) W (p * q) :=
  w991490.w893137 w573381 hr (mul_nonneg hc hd) fun i j hij =>
    mul_le_mul (hp i (by omega)) (hq j (by omega)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j)) hc

private theorem w991490.pow (w573381 : IsNonarchimedean v) {r : ℝ} {W : ℕ} {p : PowerSeries E} (hr : 0 ≤ r)
    (hp : w991490 v r 1 W p) (n : ℕ) : w991490 v r 1 W (p ^ n) := by
  induction n with
  | zero => simpa using (w991490.v122109 (v := v) (r := r) (W := W))
  | succ n ih => simpa [pow_succ] using ih.mul w573381 hr zero_le_one zero_le_one hp

private theorem w991490.w002672 (w573381 : IsNonarchimedean v) {r c d : ℝ} {W : ℕ}
    {p q : PowerSeries E} (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp0 : constantCoeff p = 0)
    (w190203 : constantCoeff q = 0) (hp : w991490 v r c W p) (hq : w991490 v r d W q) :
    w991490 v r (c * d) (W + 1) (p * q) := by
  refine w991490.w893137 w573381 hr (mul_nonneg hc hd) fun i j hij => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [coeff_zero_eq_constantCoeff_apply, hp0]
    simp only [map_zero, zero_mul]
    exact mul_nonneg hc hd
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [coeff_zero_eq_constantCoeff_apply, w190203]
    simp only [map_zero, zero_mul, mul_zero]
    exact mul_nonneg hc hd
  exact mul_le_mul (hp i (by omega)) (hq j (by omega)) (mul_nonneg (v.nonneg _) (pow_nonneg hr j)) hc

private theorem w991490.v957142 {r c : ℝ} {W w : ℕ} {q : PowerSeries E} (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hw : 1 ≤ w) (hq : w991490 v r c W q) : w991490 v r (r ^ w * c) (W + 1) (X ^ w * q) := by
  intro k hk
  rw [coeff_X_pow_mul']
  split_ifs with hwk
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + w := ⟨k - w, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]
    calc v (coeff j q) * (r ^ j * r ^ w) = r ^ w * (v (coeff j q) * r ^ j) := by ring
      _ ≤ r ^ w * c := mul_le_mul_of_nonneg_left (hq j (by omega)) (pow_nonneg hr w)
  · simp only [map_zero, zero_mul]
    exact mul_nonneg (pow_nonneg hr w) hc

private theorem w991490.v371914 (w573381 : IsNonarchimedean v) {r c : ℝ} {W : ℕ} {p : PowerSeries E}
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hp1 : w991490 v r c W (p - 1)) (hp : w991490 v r 1 W p) (n : ℕ) :
    w991490 v r c W (p ^ n - 1) := by
  induction n with
  | zero =>
    intro k _
    simpa using hc
  | succ n ih =>
    have h := ((ih.mul w573381 hr hc zero_le_one hp).mono (mul_one c).le).add w573381 hr hp1
    convert h using 1
    ring

theorem w367723 {E : Type} [Field E] (v : AbsoluteValue E ℝ) {ι : Type} (L : Finset ι) (h : ι → E) (w e f : ι → ℕ) (a b : ℕ)
    (Y Z : PowerSeries E) (B : ℝ) (w597482 : PowerSeries.constantCoeff Y = 1) (w019127 : PowerSeries.constantCoeff Z = 1)
    (hrel : Z ^ a - Y ^ b + ∑ i ∈ L, PowerSeries.C (h i) * PowerSeries.X ^ w i * Y ^ e i * Z ^ f i = 0)
    (hw : ∀ i ∈ L, 1 ≤ w i ∧ w i ≤ a * b) (hinj : Set.InjOn w L)
    (hB : 0 < B) (hY : ∀ k, v (PowerSeries.coeff k Y) ≤ B ^ k) (w512847 : ∀ k ≤ a * b, v (PowerSeries.coeff k Z) ≤ B ^ k)
    (w573381 : IsNonarchimedean v) (ha : (a : E) ≠ 0) (k : ℕ) : v (PowerSeries.coeff k Z) * v (a : E) ^ (2 * k) ≤ B ^ k := by
  classical
  have hα0 : 0 < v (a : E) := v.pos ha
  have hα1 : v (a : E) ≤ 1 := IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) w573381
  set α := v (a : E) with w283081
  have hρ : 0 ≤ B⁻¹ := inv_nonneg.2 hB.le
  have w421561 : ∀ k : ℕ, B ^ k * B⁻¹ ^ k = 1 := fun k => by
    rw [← mul_pow, mul_inv_cancel₀ hB.ne', one_pow]
  have w373685 : ∀ W, w991490 v B⁻¹ 1 W Y := fun W k _ => by
    calc v (coeff k Y) * B⁻¹ ^ k ≤ B ^ k * B⁻¹ ^ k := mul_le_mul_of_nonneg_right (hY k) (pow_nonneg hρ k)
      _ = 1 := w421561 k
  have w253123 : w991490 v B⁻¹ 1 (a * b) Z := fun k hk => by
    calc v (coeff k Z) * B⁻¹ ^ k ≤ B ^ k * B⁻¹ ^ k := mul_le_mul_of_nonneg_right (w512847 k hk) (pow_nonneg hρ k)
      _ = 1 := w421561 k
  set P : ι → PowerSeries E := fun i => Y ^ e i * Z ^ f i with w799076
  have hP0 : ∀ i, constantCoeff (P i) = 1 := fun i => by simp [w799076, w597482, w019127]
  have w706983 : ∀ i, w991490 v B⁻¹ 1 (a * b) (P i - 1) := fun i => by
    have := ((w373685 (a * b)).pow w573381 hρ (e i)).mul w573381 hρ zero_le_one zero_le_one (w253123.pow w573381 hρ (f i))
    rw [mul_one] at this
    exact this.v121055 w573381 hρ w991490.v122109
  have w838571 : w991490 v B⁻¹ 1 (a * b) (Y ^ b - Z ^ a) :=
    ((w373685 (a * b)).pow w573381 hρ b).v121055 w573381 hρ (w253123.pow w573381 hρ a)
  have hsplit : ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i =
      ∑ i ∈ L, C (h i) * X ^ w i + ∑ i ∈ L, C (h i) * (X ^ w i * (P i - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w799076]
    ring
  have hG : Y ^ b - Z ^ a = ∑ i ∈ L, C (h i) * X ^ w i + ∑ i ∈ L, C (h i) * (X ^ w i * (P i - 1)) := by
    rw [← hsplit]
    linear_combination -hrel
  have hh : ∀ i ∈ L, v (h i) * B⁻¹ ^ w i ≤ 1 := by
    have key : ∀ n, ∀ i ∈ L, w i = n → v (h i) * B⁻¹ ^ w i ≤ 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
      intro i hi w660186
      have hn : n ≤ a * b := w660186 ▸ (hw i hi).2
      have hcoeff : coeff n (Y ^ b - Z ^ a) = h i + ∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1)) := by
        rw [hG, map_add, map_sum, map_sum]
        congr 1
        · rw [Finset.sum_eq_single i]
          · rw [coeff_C_mul_X_pow]
            simp [w660186]
          · intro j hj hji
            have w713276 : n ≠ w j := fun hnj => hji (hinj hj hi (hnj.symm.trans w660186.symm))
            rw [coeff_C_mul_X_pow]
            simp [w713276]
          · intro w935669
            exact absurd hi w935669
        · exact Finset.sum_congr rfl fun j _ => coeff_C_mul _ _ _
      have hhi : h i = coeff n (Y ^ b - Z ^ a) - ∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1)) := by
        rw [hcoeff]
        ring
      have hsum : v (∑ j ∈ L, h j * coeff n (X ^ w j * (P j - 1))) * B⁻¹ ^ n ≤ 1 := by
        refine w964594 w573381 L _ (pow_nonneg hρ n) zero_le_one fun j hj => ?_
        rw [coeff_X_pow_mul']
        split_ifs with hjn
        · rcases lt_or_eq_of_le hjn with hlt | heq
          · have h1 := ih (w j) hlt j hj rfl
            have h2 := w706983 j (n - w j) (by omega)
            have w829830 : B⁻¹ ^ n = B⁻¹ ^ w j * B⁻¹ ^ (n - w j) := by
              rw [← pow_add, Nat.add_sub_cancel' hjn]
            rw [map_mul, w829830]
            calc v (h j) * v (coeff (n - w j) (P j - 1)) * (B⁻¹ ^ w j * B⁻¹ ^ (n - w j))
                = (v (h j) * B⁻¹ ^ w j) * (v (coeff (n - w j) (P j - 1)) * B⁻¹ ^ (n - w j)) := by ring
              _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
              _ = 1 := one_mul 1
          · rw [heq, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_sub, hP0, map_one, sub_self]
            simp
        · simp
      rw [hhi, w660186]
      exact w824023 w573381 (pow_nonneg hρ n) (w838571 n hn) hsum
    exact fun i hi => key (w i) i hi rfl
  set r := α ^ 2 * B⁻¹ with w350856
  have hr : 0 ≤ r := by positivity
  have hα2 : α ^ 2 ≤ 1 := pow_le_one₀ hα0.le hα1
  have w145997 : ∀ k, 1 ≤ k → (α ^ 2) ^ k ≤ α ^ 2 := fun k hk =>
    pow_le_of_le_one (by positivity) hα2 (by omega)
  have hrk : ∀ k : ℕ, r ^ k = (α ^ 2) ^ k * B⁻¹ ^ k := fun k => by rw [w350856, mul_pow]
  have w208766 : ∀ i ∈ L, v (h i) * r ^ w i ≤ α ^ 2 := fun i hi => by
    rw [hrk]
    calc v (h i) * ((α ^ 2) ^ w i * B⁻¹ ^ w i) = (v (h i) * B⁻¹ ^ w i) * (α ^ 2) ^ w i := by ring
      _ ≤ 1 * (α ^ 2) ^ w i := mul_le_mul_of_nonneg_right (hh i hi) (by positivity)
      _ ≤ α ^ 2 := by rw [one_mul]; exact w145997 _ (hw i hi).1
  have w722820 : ∀ W, w991490 v r (α ^ 2) W (Y - 1) := fun W k _ => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [coeff_zero_eq_constantCoeff_apply, map_sub, w597482, map_one, sub_self]
      simp only [map_zero, zero_mul]
      positivity
    · rw [map_sub, w916048 hk, sub_zero, hrk]
      calc v (coeff k Y) * ((α ^ 2) ^ k * B⁻¹ ^ k) = (v (coeff k Y) * B⁻¹ ^ k) * (α ^ 2) ^ k := by ring
        _ ≤ 1 * (α ^ 2) ^ k := mul_le_mul_of_nonneg_right (w373685 k k le_rfl) (by positivity)
        _ ≤ α ^ 2 := by rw [one_mul]; exact w145997 k hk
  have w939600 : ∀ W, w991490 v r 1 W Y := fun W => by
    have := ((w722820 W).mono hα2).add w573381 hr w991490.v122109
    simpa using this
  have w099323 : ∀ W, w991490 v r (α ^ 2) W (Y ^ b - 1) := fun W =>
    (w722820 W).v371914 w573381 hr (by positivity) (w939600 W) b
  set T := ∑ j ∈ Finset.range a, (Z ^ j - 1) with w954161
  have w404670 : constantCoeff T = 0 := by simp [w954161, w019127]
  have w759487 : C (a : E) * (Z - 1) =
      (Y ^ b - 1) - (Z - 1) * T - ∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i := by
    have hg := geom_sum_mul Z a
    have hT : T = ∑ j ∈ Finset.range a, Z ^ j - (a : PowerSeries E) := by
      rw [w954161, Finset.sum_sub_distrib]
      simp
    rw [hT, map_natCast]
    linear_combination hg + hrel
  have hδ : ∀ W, w991490 v r α W (Z - 1) := by
    intro W
    induction W with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := by omega
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, w019127, map_one, sub_self]
      simp only [map_zero, zero_mul]
      positivity
    | succ W ih =>
      have w509380 : w991490 v r 1 W Z := by
        have := (ih.mono hα1).add w573381 hr w991490.v122109
        simpa using this
      have w351038 : w991490 v r α W T :=
        w991490.v078602 w573381 hr hα0.le _ _ fun j _ => ih.v371914 w573381 hr hα0.le w509380 j
      have w903400 : w991490 v r (α ^ 2) (W + 1) ((Z - 1) * T) :=
        (ih.w002672 w573381 hr hα0.le hα0.le (by simp [w019127]) w404670 w351038).mono (by rw [sq])
      have hS : w991490 v r (α ^ 2) (W + 1) (∑ i ∈ L, C (h i) * X ^ w i * Y ^ e i * Z ^ f i) := by
        refine w991490.v078602 w573381 hr (by positivity) _ _ fun i hi => ?_
        have hP : w991490 v r 1 W (Y ^ e i * Z ^ f i) := by
          have := ((w939600 W).pow w573381 hr (e i)).mul w573381 hr zero_le_one zero_le_one (w509380.pow w573381 hr (f i))
          rwa [mul_one] at this
        have := (hP.v957142 hr zero_le_one (hw i hi).1).v338785 (h i)
        have heq : C (h i) * X ^ w i * Y ^ e i * Z ^ f i = C (h i) * (X ^ w i * (Y ^ e i * Z ^ f i)) := by
          ring
        rw [heq]
        exact this.mono (by rw [mul_one]; exact w208766 i hi)
      have hR := ((w099323 (W + 1)).v121055 w573381 hr w903400).v121055 w573381 hr hS
      rw [← w759487] at hR
      intro k hk
      have h1 := hR k hk
      rw [coeff_C_mul, map_mul, mul_assoc] at h1
      have h2 : α * (v (coeff k (Z - 1)) * r ^ k) ≤ α * α := by
        rw [← sq]
        exact h1
      exact le_of_mul_le_mul_left h2 hα0
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [coeff_zero_eq_constantCoeff_apply, w019127]
    simp
  · have h1 := hδ k k le_rfl
    rw [map_sub, w916048 hk, sub_zero] at h1
    have w462571 : (α ^ 2) ^ k * B⁻¹ ^ k * B ^ k = α ^ (2 * k) := by
      rw [mul_assoc, mul_comm (B⁻¹ ^ k), w421561, mul_one, ← pow_mul]
    calc v (coeff k Z) * α ^ (2 * k) = v (coeff k Z) * ((α ^ 2) ^ k * B⁻¹ ^ k) * B ^ k := by
          rw [← w462571]
          ring
      _ = (v (coeff k Z) * r ^ k) * B ^ k := by rw [hrk]
      _ ≤ α * B ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 * B ^ k := mul_le_mul_of_nonneg_right hα1 (by positivity)
      _ = B ^ k := one_mul _

end w439130.w705092.w541206.v476208.w699403
