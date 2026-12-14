module
public import P.M62496
public import P.M67256

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w458571

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem v544855 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos

theorem w459553 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt

omit [Fact p.Prime] [DecidableEq ι] in
theorem w344183 (w : v973332 dep → ℝ) (s : v174850 dep) : Finsupp.weight w s = ∑ β, s β * w β := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w180756 (ω : ι → ℝ) (s s' : v174850 dep) : w935783 p ω (s + s') = w935783 p ω s + w935783 p ω s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w439098 (s s' : v174850 dep) : v818239 p (s + s') = v818239 p s + v818239 p s' := map_add _ _ _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem w451943 (ω : ι → ℝ) (β : v973332 dep) (e : ℕ) :
    w935783 p ω (Finsupp.single β e) = e * (ω β.1.1 / (p : ℝ) ^ β.1.2) := by
  simp [w935783, Finsupp.weight_single]

omit [Fact p.Prime] [Fintype ι] in
theorem w740835 (l l' : ι) : w502878 {l} l' = if l' = l then 1 else 0 := by simp [w502878]

omit [Fact p.Prime] [Fintype ι] in
theorem w014659 (l l' : ι) : 0 ≤ w502878 {l} l' := by
  rw [w740835]
  split_ifs <;> norm_num

theorem w402336 {s : v174850 dep} {β : v973332 dep} (h : s β ≠ 0) : 1 / (p : ℝ) ^ β.1.2 ≤ w935783 p (w502878 {β.1.1}) s := by
  have hp := v544855 (p := p)
  rw [w935783, w344183]
  refine le_trans ?_ (Finset.single_le_sum (f := fun γ : v973332 dep => s γ * (w502878 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2))
    (fun γ _ => mul_nonneg (Nat.cast_nonneg _) (div_nonneg (w014659 _ _) (by positivity))) (Finset.mem_univ β))
  rw [w740835, ite_eq_left rfl]
  exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero h))

variable (p) in
def w145762 (u : ι → ℕ) (s : v174850 dep) : Prop := ∀ l, w935783 p (w502878 {l}) s = (u l : ℝ) * p / (p : ℝ) ^ dep l

variable (p) in
def w875984 (u : ι → ℕ) (s : v174850 dep) : Prop := w145762 p u s ∧ 2 ≤ s.degree

omit [Fact p.Prime] [Fintype ι] in
theorem w877300 : w038336 (w145762 p (dep := dep)) where
  zero l := by simp [w935783]
  add u u' s s' h h' l := by
    rw [w180756, h l, h' l, Pi.add_apply, Nat.cast_add]
    ring

omit [Fintype ι] in
theorem w145762.w342775 {u : ι → ℕ} {s : v174850 dep} (h : w145762 p u s) (hu : u ≠ 0) : 1 ≤ s.degree := by
  have hp := v544855 (p := p)
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hu
  rw [Nat.one_le_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
  rintro rfl
  have h1 : (0 : ℝ) < (u l : ℝ) * p / (p : ℝ) ^ dep l := by
    have : (0 : ℝ) < u l := Nat.cast_pos.2 (Nat.pos_of_ne_zero hl)
    positivity
  rw [← h l] at h1
  simp [w935783] at h1

omit [Fintype ι] in
theorem w007495 (u u' : ι → ℕ) (s s' : v174850 dep) (hu : u ≠ 0) (hu' : u' ≠ 0) (h : w145762 p u s) (h' : w145762 p u' s') :
    w875984 p (u + u') (s + s') :=
  ⟨w877300.add _ _ _ _ h h', by
    rw [map_add]
    exact add_le_add (h.w342775 hu) (h'.w342775 hu')⟩

omit [Fintype ι] in
theorem w273482 (β : v973332 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    w145762 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k))) (Finsupp.single β (p ^ (β.1.2 - k))) := by
  have hp := v544855 (p := p)
  intro l
  rw [w451943, w740835]
  split_ifs with h
  · subst h
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hk
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt β.2
    have e1 : β.1.2 - k = a := by omega
    have e2 : dep β.1.1 - 1 - k = a + b := by omega
    rw [Pi.single_eq_same, e1, e2, hb, ha]
    push_cast
    field_simp
    ring
  · rw [Pi.single_eq_of_ne' h]
    simp

variable (p) in
def w449706 (a s : v174850 dep) : Prop := (∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) a) ∧ v818239 p a ≤ v818239 p s

variable (p) in
def w657223 (a s : v174850 dep) : Prop := (∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) a) ∧ v818239 p a < v818239 p s

omit [Fact p.Prime] [Fintype ι] in
theorem w941058 : w038336 (w449706 p (dep := dep)) where
  zero := ⟨fun _ => rfl, le_rfl⟩
  add a b s s' h h' := ⟨fun l => by rw [w180756, w180756, h.1, h'.1], by
    rw [w439098, w439098]
    exact add_le_add h.2 h'.2⟩

omit [Fact p.Prime] [Fintype ι] in
theorem w372362 (a b s s' : v174850 dep) (h : w657223 p a s) (h' : w449706 p b s') : w657223 p (a + b) (s + s') :=
  ⟨fun l => by rw [w180756, w180756, h.1, h'.1], by
    rw [w439098, w439098]
    exact add_lt_add_of_lt_of_le h.2 h'.2⟩

theorem w875984.w890937 {β : v973332 dep} {s : v174850 dep} (h : w875984 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2))) s) :
    w657223 p (Finsupp.single β 1) s := by
  have hp := v544855 (p := p)
  have w795580 : ∀ l, w935783 p (w502878 {l}) s = w935783 p (w502878 {l}) (Finsupp.single β 1) := fun l => by
    have := w273482 (p := p) β le_rfl l
    rw [Nat.sub_self, pow_zero] at this
    rw [h.1 l, this]
  have hβ : w935783 p (w502878 {β.1.1}) s = 1 / (p : ℝ) ^ β.1.2 := by
    rw [w795580, w451943, w740835, ite_eq_left rfl, Nat.cast_one, one_mul]
  have w337813 : ∀ γ, s γ ≠ 0 → γ.1.1 = β.1.1 ∧ β.1.2 ≤ γ.1.2 := fun γ hγ => by
    have h1 := w402336 (p := p) hγ
    have hl : γ.1.1 = β.1.1 := by
      by_contra w713276
      rw [w795580, w451943, w740835, ite_eq_right (Ne.symm w713276), zero_div, mul_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    rw [hl, hβ, one_div_le_one_div (by positivity) (by positivity), pow_le_pow_iff_right₀ w459553] at h1
    exact ⟨hl, h1⟩
  obtain ⟨γ, hγ, hlt⟩ : ∃ γ, s γ ≠ 0 ∧ β.1.2 < γ.1.2 := by
    by_contra hn
    have hs : s = Finsupp.single β (s β) := by
      ext γ
      by_cases e : γ = β
      · simp [e]
      · rw [Finsupp.single_eq_of_ne e]
        by_contra hγ
        exact e (Subtype.ext (Prod.ext (w337813 γ hγ).1 (le_antisymm (not_lt.1 fun hlt => hn ⟨γ, hγ, hlt⟩)
          (w337813 γ hγ).2)))
    have h2 := h.2
    rw [hs, Finsupp.degree_single] at h2
    rw [hs, w451943, w740835, ite_eq_left rfl, mul_eq_right₀ (by positivity), Nat.cast_eq_one] at hβ
    omega
  refine ⟨w795580, ?_⟩
  have e : v818239 p (Finsupp.single β 1) = β.1.2 * w935783 p (w502878 {β.1.1}) s := by
    rw [hβ, v818239, Finsupp.weight_single, one_smul, mul_one_div]
  have key : ∀ γ : v973332 dep, s γ ≠ 0 → (β.1.2 : ℝ) * (s γ * (w502878 {β.1.1} γ.1.1 / (p : ℝ) ^ γ.1.2)) =
      s γ * (β.1.2 / (p : ℝ) ^ γ.1.2) := fun γ hγ => by
    rw [w740835, ite_eq_left (w337813 γ hγ).1]
    ring
  rw [e, w935783, v818239, w344183, w344183, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun γ _ => ?_) ⟨γ, Finset.mem_univ _, ?_⟩
  · by_cases h0 : s γ = 0
    · simp [h0]
    · rw [key γ h0]
      gcongr
      exact (w337813 γ h0).2
  · rw [key γ hγ]
    have : (0 : ℝ) < s γ := Nat.cast_pos.2 (Nat.pos_of_ne_zero hγ)
    gcongr

theorem w145762.v660036 {l : ι} {n : ℕ} {s : v174850 dep} (h : w145762 p (Pi.single l n) s) (hn : p ^ dep l ≤ n) (D : ℕ) :
    (p : ℝ) ≤ ∑ β, ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
  have hp := v544855 (p := p)
  have h1 : (p : ℝ) ≤ w935783 p (w502878 {l}) s := by
    rw [h l, Pi.single_eq_same, le_div_iff₀ (by positivity), mul_comm]
    gcongr
    exact_mod_cast hn
  rw [w935783, w344183] at h1
  refine h1.trans (Finset.sum_le_sum fun β _ => ?_)
  have e : ((p ^ D * s β : ℕ) : ℝ) / (p : ℝ) ^ (D + β.1.2) = s β * (1 / (p : ℝ) ^ β.1.2) := by
    push_cast
    rw [pow_add]
    field_simp
  rw [e, w740835]
  gcongr
  split_ifs <;> norm_num

theorem w824084 (D j : ℕ) : ∑ i ∈ Finset.range D, p ^ (j + 1) * p ^ i ≤ 2 * p ^ (D + j) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h2 : 2 * p ^ (D + j) ≤ p * p ^ (D + j) := Nat.mul_le_mul_right _ (Fact.out : p.Prime).two_le
    have e1 : p ^ (j + 1) * p ^ D = p * p ^ (D + j) := by ring
    have e2 : p ^ (D + 1 + j) = p * p ^ (D + j) := by ring
    rw [Finset.sum_range_succ, e1, e2]
    omega

end w357961.w560388.w846893.w458571
