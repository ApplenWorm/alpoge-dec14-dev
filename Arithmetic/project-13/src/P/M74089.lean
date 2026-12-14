module

public import P.M45230

@[expose] public section

open Filter Finset
noncomputable section
namespace w357961.w561779

def w302391 (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem w784488 (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(w302391 F (q * q')) ≤ #(w302391 F q) + #(w302391 F q') := by
  have inj : #(w302391 F (q * q') \ w302391 F q) ≤ #(w302391 F q') := by
    refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_right hq.bot_lt e
    simp only [w302391, coe_sdiff, coe_filter, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at hd ⊢
    exact ⟨hd.2 hd.1.1, by rw [mul_assoc]; exact hd.1.2⟩
  have := le_card_sdiff (w302391 F q) (w302391 F (q * q'))
  omega

theorem w255629 {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(w302391 N.divisors p) * (n + 1) ≤ #N.divisors := by
  have mem : ∀ {d}, d ∈ w302391 N.divisors p → d ∣ N ∧ N ≠ 0 ∧ ¬d * p ∣ N := fun hd => by
    simp only [w302391, mem_filter, Nat.mem_divisors, not_and, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, fun e => hd.1.2 (hd.2 e)⟩
  have dvd : ∀ {d k}, d ∈ w302391 N.divisors p → k < n + 1 → p ^ k ∣ d := fun {d k} hd hk => by
    obtain ⟨⟨e, rfl⟩, -, out⟩ := mem hd
    have w073250 : Nat.Coprime p e := hp.coprime_iff_not_dvd.2 fun h => out (mul_dvd_mul_left d h)
    exact (pow_dvd_pow p (Nat.lt_succ_iff.1 hk)).trans ((w073250.pow_left n).dvd_of_dvd_mul_right h)
  have le : ∀ {c k k'}, p ^ k * c ∈ w302391 N.divisors p → p ^ k' * c ∈ w302391 N.divisors p → k' ≤ k :=
    fun {c k k'} hk hk' => not_lt.1 fun lt => (mem hk).2.2 (Dvd.dvd.trans (by
      rw [mul_right_comm, ← pow_succ]
      exact mul_dvd_mul_right (pow_dvd_pow p lt) c) (mem hk').1)
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) ?_ ?_
  · rintro ⟨d, k⟩ hz
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd (dvd hd (mem_range.1 hk))).trans (mem hd).1, (mem hd).2.1⟩
  · rintro ⟨d, k⟩ hz ⟨d', k'⟩ hz' e
    obtain ⟨hd, hk⟩ := mem_product.1 hz
    obtain ⟨hd', hk'⟩ := mem_product.1 hz'
    obtain ⟨c, rfl⟩ : p ^ k ∣ d := dvd hd (mem_range.1 hk)
    obtain ⟨c', rfl⟩ : p ^ k' ∣ d' := dvd hd' (mem_range.1 hk')
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    subst e
    rw [le_antisymm (le hd hd') (le hd' hd)]

def w659759 (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem w471504 (i : ℕ) : 1 ∈ w659759 i := Nat.one_mem_divisors.2 (by positivity)

theorem w857079 {i d : ℕ} (h : d ∈ w659759 i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem w190028 {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(w302391 (w659759 i) p) * (i + 1) ≤ #(w659759 i) :=
  w255629 hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

theorem w264788 {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(w302391 (w659759 i) q) : ℝ) ≤ δ * #(w659759 i) := by
  induction q using Nat.recOnMul with
  | zero => exact absurd rfl hq
  | one =>
    refine fun δ hδ => .of_forall fun i => ?_
    rw [w302391, filter_false_of_mem (by simp), card_empty, Nat.cast_zero]
    positivity
  | prime p hp =>
    intro δ hδ
    filter_upwards [eventually_ge_atTop p, tendsto_natCast_atTop_atTop.eventually_ge_atTop δ⁻¹] with i hi hi'
    have bound : (#(w302391 (w659759 i) p) : ℝ) * (i + 1) ≤ #(w659759 i) := by exact_mod_cast w190028 hp hi
    have w641148 : 1 ≤ δ * (i + 1) := by
      rw [← inv_le_iff_one_le_mul₀' hδ]
      linarith
    calc (#(w302391 (w659759 i) p) : ℝ) ≤ δ * (i + 1) * #(w302391 (w659759 i) p) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) w641148
      _ ≤ δ * #(w659759 i) := by
          rw [mul_assoc, mul_comm (i + 1 : ℝ)]
          exact mul_le_mul_of_nonneg_left bound hδ.le
  | mul q q' ih ih' =>
    intro δ hδ
    filter_upwards [ih (left_ne_zero_of_mul hq) _ (half_pos hδ), ih' (right_ne_zero_of_mul hq) _ (half_pos hδ)]
      with i h h'
    have sub : (#(w302391 (w659759 i) (q * q')) : ℝ) ≤ #(w302391 (w659759 i) q) + #(w302391 (w659759 i) q') := by
      exact_mod_cast w784488 _ (left_ne_zero_of_mul hq) q'
    linarith

theorem w185080 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(w659759 i) := by
  filter_upwards [w264788 two_ne_zero δ hδ] with i hi
  refine le_trans ?_ hi
  have ne : (w659759 i).Nonempty := ⟨1, w471504 i⟩
  have top : (w659759 i).max' ne ∈ w302391 (w659759 i) 2 := mem_filter.2 ⟨max'_mem _ _, fun h => by
    have := le_max' _ _ h
    have := w857079 (max'_mem _ ne)
    omega⟩
  exact_mod_cast card_pos.2 ⟨_, top⟩

def w351979 (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem w617380 {F : Finset ℕ} {c : ℕ} : c ∈ w351979 F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [w351979, mem_image, mem_sigma, mem_range]
  refine ⟨?_, fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩⟩
  rintro ⟨z, h, rfl⟩
  simpa only [Nat.unpair_pair] using h

def v668546 (i c : ℕ) : ℝ := 1 / √(#(w659759 i) * c.unpair.1)

theorem w879576 (i : ℕ) {F : Finset ℕ} (hF : F ⊆ w659759 i) :
    ∑ c ∈ w351979 F, v668546 i c ^ 2 = #F / #(w659759 i) := by
  rw [w351979, sum_image fun z _ z' _ e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Sigma.ext e₁ (heq_of_eq e₂), sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have pos : (0 : ℝ) < d := Nat.cast_pos.2 (w857079 (hF hd))
  simp only [v668546, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul]
  rw [div_pow, Real.sq_sqrt (by positivity)]
  field_simp
  simp

private theorem w619909 (i : ℕ) : (0 : ℝ) < #(w659759 i) := Nat.cast_pos.2 (card_pos.2 ⟨1, w471504 i⟩)

theorem v195959 {i c : ℕ} (hc : c ∈ w351979 (w659759 i)) : 0 < v668546 i c := by
  have := w619909 i
  have : (0 : ℝ) < c.unpair.1 := Nat.cast_pos.2 (w857079 (w617380.1 hc).1)
  rw [v668546]
  positivity

def v333374 (i : ℕ) : w816265 where
  s := w351979 (w659759 i)
  w := v668546 i
  pos _ := v195959
  sq := by rw [w879576 i Subset.rfl, div_self (w619909 i).ne']

theorem w219195 : w816265.w514595 v333374 := by
  intro ε hε
  filter_upwards [w185080 (pow_pos hε 2)] with i hi c hc
  have one : (1 : ℝ) ≤ c.unpair.1 := Nat.one_le_cast.2 (w857079 (w617380.1 hc).1)
  have pos := w619909 i
  refine le_of_sq_le_sq ?_ hε.le
  change v668546 i c ^ 2 ≤ _
  rw [v668546, div_pow, Real.sq_sqrt (by positivity), one_pow, div_le_iff₀ (by positivity), ← mul_assoc]
  exact hi.trans (le_mul_of_one_le_right (by positivity) one)

structure v153725 (W : w816265) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  w433116 : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem w158017 {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, v153725 (v333374 i) q δ T e := by
  filter_upwards [w264788 hq.ne' δ hδ] with i hi
  refine ⟨(v333374 i).s \ w351979 (w302391 (w659759 i) q),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + z.1), sdiff_subset, fun k c hc => ?_, ?_,
    fun k c _ => ?_, ?_⟩
  · simp only [v333374, Finset.mem_sdiff, w617380, w302391, mem_filter, Nat.unpair_pair] at hc ⊢
    refine ⟨by tauto, ?_⟩
    calc c.unpair.2 * q + k < (c.unpair.2 + 1) * q := by rw [add_one_mul]; exact Nat.add_lt_add_left k.2 _
      _ ≤ c.unpair.1 * q := Nat.mul_le_mul_right q hc.1.2
  · rintro ⟨k, c⟩ ⟨k', c'⟩ e
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    have hk : k = k' := Fin.ext (by
      simpa only [Nat.mul_add_mod_of_lt k.2, Nat.mul_add_mod_of_lt k'.2] using congrArg (· % q) e₂)
    subst hk
    have hc : c.unpair = c'.unpair := Prod.ext (Nat.eq_of_mul_eq_mul_right hq e₁)
      (Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel e₂))
    rw [← Nat.pair_unpair c, hc, Nat.pair_unpair]
  · simp only [v333374, v668546, Nat.unpair_pair, Nat.cast_mul]
    rw [← mul_assoc, Real.sqrt_mul' _ (Nat.cast_nonneg q), one_div_mul_one_div]
  · have sub : w351979 (w302391 (w659759 i) q) ⊆ (v333374 i).s := fun c hc =>
      w617380.2 ⟨filter_subset _ _ (w617380.1 hc).1, (w617380.1 hc).2⟩
    rw [Finset.sdiff_sdiff_eq_self sub]
    exact (w879576 i (filter_subset _ _)).trans_le ((div_le_iff₀ (w619909 i)).2 hi)

end w357961.w561779
