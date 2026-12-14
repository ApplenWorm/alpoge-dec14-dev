module
public import P.M62496
public import P.M67256

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w458571

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem v544855 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos

theorem w459553 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem w344183 (w : v973332 dep → ℝ) (s : v174850 dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype s (fun i c => c • w i) fun _ => zero_smul ℕ _]
  exact Finset.sum_congr rfl fun _ _ => nsmul_eq_mul _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w180756 (ω : ι → ℝ) (s s' : v174850 dep) : w935783 p ω (s + s') = w935783 p ω s + w935783 p ω s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w439098 (s s' : v174850 dep) : v818239 p (s + s') = v818239 p s + v818239 p s' :=
  (Finsupp.weight _).map_add s s'

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w451943 (ω : ι → ℝ) (β : v973332 dep) (e : ℕ) :
    w935783 p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  rw [w935783, Finsupp.weight_single, nsmul_eq_mul]

omit [Fact p.Prime] [Fintype ι] in
theorem w740835 (l l' : ι) : w502878 {l} l' = if l' = l then 1 else 0 := by
  unfold w502878; by_cases h : l' = l <;> simp [h]

omit [Fact p.Prime] [Fintype ι] in
theorem w014659 (l l' : ι) : 0 ≤ w502878 {l} l' := by
  unfold w502878; split_ifs <;> norm_num

theorem w402336 {s : v174850 dep} {β : v973332 dep} (h : s β ≠ 0) :
    1 / (p : ℝ) ^ β.1.2 ≤ w935783 p (w502878 {β.1.1}) s := by
  have hp := v544855 (p := p)
  have hs : (1 : ℝ) ≤ s β := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h
  calc 1 / (p : ℝ) ^ β.1.2 ≤ s β * (w502878 {β.1.1} β.1.1 / (p : ℝ) ^ β.1.2) := by
        rw [w740835, if_pos rfl]; exact le_mul_of_one_le_left (by positivity) hs
    _ ≤ w935783 p (w502878 {β.1.1}) s := by
        rw [w935783, w344183]
        exact Finset.single_le_sum
          (f := fun γ : v973332 dep => (s γ : ℝ) * (w502878 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
          (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (w014659 _ _) (by positivity)))
          (Finset.mem_univ β)

variable (p) in
def w145762 (u : ι → ℕ) (s : v174850 dep) : Prop :=
  ∀ l, w935783 p (w502878 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def w875984 (u : ι → ℕ) (s : v174850 dep) : Prop := w145762 p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem w877300 : w038336 (w145762 p (dep := dep)) :=
  ⟨fun l => by rw [w935783, map_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, zero_div],
    fun u u' s s' h h' l => by
      rw [w180756, h l, h' l, Pi.add_apply, Nat.cast_add, add_mul, add_div]⟩

omit [Fintype ι] in
theorem w145762.w342775 {u : ι → ℕ} {s : v174850 dep} (h : w145762 p u s) (hu : u ≠ 0) :
    1 ≤ s.degree := by
  have hp := v544855 (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have h1 := h l
  rw [show s = 0 by simpa [Finsupp.degree_eq_zero_iff] using h0, w935783, map_zero] at h1
  have hul : (0 : ℝ) < u l := by exact_mod_cast Nat.pos_of_ne_zero hl
  linarith [show (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l by positivity]

omit [Fintype ι] in
theorem w007495 (u u' : ι → ℕ) (s s' : v174850 dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : w145762 p u s)
    (h' : w145762 p u' s') : w875984 p (u + u') (s + s') := by
  have h1 := h.w342775 hu
  have h2 := h'.w342775 hu'
  exact ⟨w877300.add _ _ _ _ h h', by rw [map_add]; omega⟩

omit [Fintype ι] in
theorem w273482 (β : v973332 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    w145762 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := v544855 (p := p)
  intro l
  rw [w451943, w740835]
  by_cases hl : β.1.1 = l
  · subst hl
    rw [if_pos rfl, Pi.single_eq_same]
    push_cast
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity), ← pow_succ, ← pow_add,
      ← pow_add]
    have := β.2
    congr 1; omega
  · simp [hl, Pi.single_apply, Ne.symm hl]

variable (p) in
def w449706 (a s : v174850 dep) : Prop :=
  (∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) a) ∧ v818239 p a ≤ v818239 p s

variable (p) in
def w657223 (a s : v174850 dep) : Prop :=
  (∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) a) ∧ v818239 p a < v818239 p s

omit [Fact p.Prime] [Fintype ι] in
theorem w941058 : w038336 (w449706 p (dep := dep)) :=
  ⟨⟨fun _ => rfl, le_rfl⟩, fun a b s s' h h' =>
    ⟨fun l => by simp only [w180756, h.1 l, h'.1 l],
      by simpa only [w439098] using add_le_add h.2 h'.2⟩⟩

omit [Fact p.Prime] [Fintype ι] in
theorem w372362 (a b s s' : v174850 dep) (h : w657223 p a s) (h' : w449706 p b s') : w657223 p (a + b) (s + s') :=
  ⟨fun l => by simp only [w180756, h.1 l, h'.1 l],
    by simpa only [w439098] using add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem w875984.w890937 {β : v973332 dep} {s : v174850 dep}
    (h : w875984 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    w657223 p (Finsupp.single β 1) s := by
  have hp := v544855 (p := p)
  have w795580 : ∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) (Finsupp.single β 1) := fun l => by
    have h1 := w273482 (p := p) β (le_refl β.1.2) l
    rw [Nat.sub_self, pow_zero, ← h.1 l] at h1; exact h1.symm
  have hβ : w935783 p (w502878 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [w795580, w451943, w740835, if_pos rfl, Nat.cast_one, one_mul]
  have hsupp : ∀ γ : v973332 dep, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := w402336 (p := p) hγ
    have w102971 : γ.1.1 = β.1.1 := by
      by_contra w713276
      rw [w795580, w451943, w740835, if_neg (Ne.symm w713276), zero_div, mul_zero] at h1
      linarith [show (0 : ℝ) < 1 / (p : ℝ) ^ γ.1.2 by positivity]
    refine ⟨w102971, not_lt.1 fun hlt => ?_⟩
    rw [w102971, hβ] at h1
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < (p : ℝ) ^ γ.1.2)
      (pow_lt_pow_right₀ w459553 hlt)]
  have w220495 : ∀ γ : v973332 dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (w502878 {β.1.1} γ.1.1 /
      (p : ℝ) ^ γ.1.2)) = s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [w740835, if_pos (hsupp γ hγ).1]
    ring
  obtain ⟨γ₀, w730233, w974735⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra! hno
    have hsum : w935783 p (w502878 {β.1.1}) s = (s.degree : ℝ) * (1 / (p : ℝ) ^ β.1.2) := by
      rw [w935783, w344183, Finsupp.degree_eq_sum, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rcases eq_or_ne (s γ) 0 with h0 | h0
      · simp [h0]
      rw [w740835, if_pos (hsupp γ h0).1, le_antisymm (hno γ h0) (hsupp γ h0).2]
    have h2 : (2 : ℝ) ≤ s.degree := by exact_mod_cast h.2
    have hx : (0 : ℝ) < 1 / (p : ℝ) ^ β.1.2 := by positivity
    rw [hβ] at hsum
    nlinarith
  refine ⟨w795580, ?_⟩
  have w800715 : v818239 p (Finsupp.single β 1) = β.1.2 * w935783 p (w502878 {β.1.1}) s := by
    rw [hβ, v818239, Finsupp.weight_single, one_smul, mul_one_div]
  rw [w800715, w935783, v818239, w344183, w344183, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ₀, Finset.mem_univ _, ?_⟩
  · rcases eq_or_ne (s γ) 0 with h0 | h0
    · simp [h0]
    have : (β.1.2 : ℝ) ≤ γ.1.2 := by exact_mod_cast (hsupp γ h0).2
    rw [w220495 γ h0]; gcongr
  · have : (0 : ℝ) < s γ₀ := by exact_mod_cast Nat.pos_of_ne_zero w730233
    have : (β.1.2 : ℝ) < γ₀.1.2 := by exact_mod_cast w974735
    rw [w220495 γ₀ w730233]; gcongr

theorem w145762.v660036 {l : ι} {n : ℕ} {s : v174850 dep} (h : w145762 p (Pi.single l n) s) (hn : p ^ dep l ≤ n)
    (D : ℕ) : (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := v544855 (p := p)
  have hn' : (p : ℝ) ^ dep l ≤ n := by exact_mod_cast hn
  have h1 : (p : ℝ) ≤ w935783 p (w502878 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right hn' hp.le
  refine h1.trans ?_
  rw [w935783, w344183]
  refine Finset.sum_le_sum fun β _ => ?_
  have hle : w502878 {l} β.1.1 ≤ 1 := by rw [w740835]; split_ifs <;> norm_num
  rw [Nat.cast_mul, Nat.cast_pow, pow_add, mul_div_mul_left _ _ (by positivity)]
  rw [← mul_one_div (s β : ℝ)]; gcongr

theorem w824084 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, show p ^ (j + 1) * p ^ D = p ^ (D + j) * p by ring,
      show p ^ (D + 1 + j) = p ^ (D + j) * p by ring]
    have h3 : p ^ (D + j) * 2 ≤ p ^ (D + j) * p := Nat.mul_le_mul_left _ hp2
    omega

end w357961.w560388.w846893.w458571
