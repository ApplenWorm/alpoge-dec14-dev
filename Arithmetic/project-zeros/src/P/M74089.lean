module
public import P.M45230

@[expose] public section

open Filter Finset
noncomputable section
namespace w357961.w561779

def w302391 (F : Finset ℕ) (q : ℕ) : Finset ℕ := F.filter fun d => d * q ∉ F

theorem w784488 (F : Finset ℕ) {q : ℕ} (hq : q ≠ 0) (q' : ℕ) :
    #(w302391 F (q * q')) ≤ #(w302391 F q) + #(w302391 F q') := by
  have hsub : w302391 F (q * q') ⊆ w302391 F q ∪ (w302391 F (q * q')).filter (· * q ∈ F) := by
    intro d hd
    by_cases d * q ∈ F <;> simp_all [w302391]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_le_card_of_injOn (· * q) (fun d hd => ?_) fun a _ b _ h => mul_right_cancel₀ hq h
  simp_all [w302391, mul_assoc]

theorem w255629 {N p n : ℕ} (hp : p.Prime) (h : p ^ n ∣ N) :
    #(w302391 N.divisors p) * (n + 1) ≤ #N.divisors := by
  have key : ∀ d ∈ w302391 N.divisors p, p ^ n ∣ d ∧ ¬ d * p ∣ N ∧ d ∣ N ∧ N ≠ 0 := by
    intro d hd
    obtain ⟨hd, w350140⟩ := mem_filter.1 hd
    obtain ⟨⟨m, rfl⟩, hN⟩ := Nat.mem_divisors.1 hd
    have w527694 : Nat.Coprime p m :=
      hp.coprime_iff_not_dvd.2 fun ⟨r, hr⟩ => w350140 (Nat.mem_divisors.2 ⟨⟨r, by rw [hr]; ring⟩, hN⟩)
    exact ⟨(w527694.pow_left n).dvd_of_dvd_mul_right h,
      fun h' => w350140 (Nat.mem_divisors.2 ⟨h', hN⟩), dvd_mul_right d m, hN⟩
  have up : ∀ {a b j j' : ℕ}, p ^ j ∣ a → p ^ j' ∣ b → a / p ^ j = b / p ^ j' → j < j' → a * p ∣ b := by
    intro a b j j' ⟨x, ha⟩ ⟨y, hb⟩ e hj
    subst ha hb
    simp only [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] at e
    rw [e, mul_right_comm, ← pow_succ]
    exact mul_dvd_mul_right (pow_dvd_pow p hj) _
  rw [← card_range (n + 1), ← card_product]
  refine card_le_card_of_injOn (fun z => z.1 / p ^ z.2) (fun z hz => ?_) fun z hz z' hz' e => ?_
  · simp only [mem_coe, mem_product, mem_range] at hz
    obtain ⟨hd, -, w490760, hN⟩ := key _ hz.1
    exact Nat.mem_divisors.2 ⟨(Nat.div_dvd_of_dvd ((pow_dvd_pow p (by omega)).trans hd)).trans w490760, hN⟩
  · obtain ⟨a, j⟩ := z
    obtain ⟨b, j'⟩ := z'
    simp only [mem_coe, mem_product, mem_range] at hz hz' e
    have hd := key _ hz.1
    have hd' := key _ hz'.1
    have hk : p ^ j ∣ a := (pow_dvd_pow p (by omega)).trans hd.1
    have hk' : p ^ j' ∣ b := (pow_dvd_pow p (by omega)).trans hd'.1
    rcases lt_trichotomy j j' with hl | rfl | hl
    · exact absurd ((up hk hk' e hl).trans hd'.2.2.1) hd.2.1
    · rw [(Nat.div_left_inj hk hk').1 e]
    · exact absurd ((up hk' hk e.symm hl).trans hd.2.2.1) hd'.2.1

def w659759 (i : ℕ) : Finset ℕ := (i.factorial ^ i).divisors

theorem w471504 (i : ℕ) : 1 ∈ w659759 i :=
  Nat.mem_divisors.2 ⟨one_dvd _, pow_ne_zero _ (Nat.factorial_ne_zero i)⟩
theorem w857079 {i d : ℕ} (h : d ∈ w659759 i) : 0 < d := Nat.pos_of_mem_divisors h

private theorem w190028 {p i : ℕ} (hp : p.Prime) (hi : p ≤ i) :
    #(w302391 (w659759 i) p) * (i + 1) ≤ #(w659759 i) :=
  w255629 hp (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hi) i)

private theorem v983619 {q : ℕ} (hq : q ≠ 0) :
    ∃ C m : ℕ, ∀ i ≥ m, #(w302391 (w659759 i) q) * (i + 1) ≤ C * #(w659759 i) := by
  induction q using induction_on_primes with
  | zero => exact absurd rfl hq
  | one => exact ⟨0, 0, fun i _ => by simp [w302391]⟩
  | prime_mul p a hp ih =>
    obtain ⟨C, m, h⟩ := ih (right_ne_zero_of_mul hq)
    refine ⟨C + 1, max m p, fun i hi => ?_⟩
    have := Nat.mul_le_mul_right (i + 1) (w784488 (w659759 i) hp.ne_zero a)
    nlinarith [w190028 hp (le_of_max_le_right hi), h i (le_of_max_le_left hi)]

theorem w264788 {q : ℕ} (hq : q ≠ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, (#(w302391 (w659759 i) q) : ℝ) ≤ δ * #(w659759 i) := by
  intro δ hδ
  obtain ⟨C, m, h⟩ := v983619 hq
  filter_upwards [eventually_ge_atTop m,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C / δ)] with i hm hi
  have h1 : (#(w302391 (w659759 i) q) : ℝ) * (i + 1) ≤ C * #(w659759 i) := by exact_mod_cast h i hm
  rw [div_le_iff₀ hδ] at hi
  exact le_of_mul_le_mul_right (by nlinarith [Nat.cast_nonneg (α := ℝ) #(w659759 i)])
    (by positivity : (0 : ℝ) < i + 1)

theorem w185080 {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, 1 ≤ δ * #(w659759 i) := by
  filter_upwards [w264788 two_ne_zero δ hδ] with i hi
  have hN : 0 < i.factorial ^ i := pow_pos (Nat.factorial_pos i) i
  have hmem : i.factorial ^ i ∈ w302391 (w659759 i) 2 :=
    mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, hN.ne'⟩,
    fun h' => by have := Nat.le_of_dvd hN (Nat.mem_divisors.1 h').1; omega⟩
  exact le_trans (Nat.one_le_cast.2 (card_pos.2 ⟨_, hmem⟩)) hi

def w351979 (F : Finset ℕ) : Finset ℕ := (F.sigma range).image fun z => Nat.pair z.1 z.2

theorem w617380 {F : Finset ℕ} {c : ℕ} : c ∈ w351979 F ↔ c.unpair.1 ∈ F ∧ c.unpair.2 < c.unpair.1 := by
  simp only [w351979, mem_image, mem_sigma, mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    simpa using h
  · exact fun h => ⟨⟨_, _⟩, h, Nat.pair_unpair c⟩

def v668546 (i c : ℕ) : ℝ := 1 / √(#(w659759 i) * c.unpair.1)

private theorem w127840 (i c : ℕ) : v668546 i c ^ 2 = 1 / (#(w659759 i) * c.unpair.1) := by
  rw [v668546, div_pow, one_pow, Real.sq_sqrt (by positivity)]
private theorem w619909 (i : ℕ) : (0 : ℝ) < #(w659759 i) := by
  exact_mod_cast card_pos.2 ⟨1, w471504 i⟩

theorem w879576 (i : ℕ) {F : Finset ℕ} (hF : F ⊆ w659759 i) :
    ∑ c ∈ w351979 F, v668546 i c ^ 2 = #F / #(w659759 i) := by
  have hinj : Set.InjOn (fun z : (_ : ℕ) × ℕ => Nat.pair z.1 z.2) ↑(F.sigma range) := by
    rintro ⟨a, b⟩ - ⟨a', b'⟩ - h
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h
    rfl
  rw [w351979, sum_image hinj, sum_sigma, card_eq_sum_ones F, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun a ha => ?_
  have : (a : ℝ) ≠ 0 := by exact_mod_cast (w857079 (hF ha)).ne'
  have := (w619909 i).ne'
  simp only [w127840, Nat.unpair_pair, sum_const, card_range, nsmul_eq_mul, Nat.cast_one]
  field_simp

theorem v195959 {i c : ℕ} (hc : c ∈ w351979 (w659759 i)) : 0 < v668546 i c := by
  exact one_div_pos.2 (Real.sqrt_pos.2 (mul_pos (w619909 i)
    (by exact_mod_cast w857079 (w617380.1 hc).1)))

def v333374 (i : ℕ) : w816265 where
  s := w351979 (w659759 i)
  w := v668546 i
  pos _ := v195959
  sq := by rw [w879576 i subset_rfl, div_self (w619909 i).ne']

theorem w219195 : w816265.w514595 v333374 := by
  intro ε hε
  filter_upwards [w185080 (pow_pos hε 2)] with i hi c hc
  have ha : (1 : ℝ) ≤ c.unpair.1 := by exact_mod_cast w857079 (w617380.1 hc).1
  have hN := w619909 i
  refine (pow_le_pow_iff_left₀ (v195959 hc).le hε.le two_ne_zero).1 ?_
  show v668546 i c ^ 2 ≤ ε ^ 2
  rw [w127840, div_le_iff₀ (by positivity)]
  nlinarith

structure v153725 (W : w816265) (q : ℕ) (δ : ℝ) (T : Finset ℕ) (e : Fin q × ℕ → ℕ) : Prop where
  sub : T ⊆ W.s
  mem : ∀ k, ∀ c ∈ T, e (k, c) ∈ W.s
  inj : Function.Injective e
  weight : ∀ k, ∀ c ∈ T, W.w (e (k, c)) = W.w c * (1 / √q)
  w433116 : ∑ c ∈ W.s \ T, W.w c ^ 2 ≤ δ

theorem w158017 {q : ℕ} (hq : 0 < q) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∃ T e, v153725 (v333374 i) q δ T e := by
  filter_upwards [w264788 hq.ne' δ hδ] with i hi
  refine ⟨w351979 ((w659759 i).filter (· * q ∈ w659759 i)),
    fun z => Nat.pair (z.2.unpair.1 * q) (z.2.unpair.2 * q + (z.1 : ℕ)), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp_all [w617380, v333374]
  · intro k c hc
    show Nat.pair (c.unpair.1 * q) (c.unpair.2 * q + k) ∈ w351979 (w659759 i)
    obtain ⟨h1, h2⟩ := w617380.1 hc
    have h3 := Nat.succ_mul _ q ▸ Nat.mul_le_mul_right q (Nat.succ_le_of_lt h2)
    rw [w617380, Nat.unpair_pair]
    exact ⟨(mem_filter.1 h1).2, by have := k.isLt; omega⟩
  · rintro ⟨k, c⟩ ⟨k', c'⟩ h
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
    rw [add_comm, add_comm (c'.unpair.2 * q)] at h2
    have e1 := congrArg (· % q) h2
    have e2 := congrArg (· / q) h2
    simp [Nat.add_mul_div_right _ _ hq, Nat.mod_eq_of_lt, Nat.div_eq_of_lt] at e1 e2
    refine Prod.ext (Fin.ext e1) ?_
    rw [← Nat.pair_unpair c, ← Nat.pair_unpair c', Nat.eq_of_mul_eq_mul_right hq h1, e2]
  · intro k c _
    show v668546 i _ = v668546 i c * (1 / √q)
    rw [v668546, v668546, Nat.unpair_pair, Nat.cast_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
      one_div_mul_one_div]
  · have hsub : (v333374 i).s \ w351979 ((w659759 i).filter (· * q ∈ w659759 i)) ⊆
        w351979 (w302391 (w659759 i) q) := by
      intro c hc
      have := mem_sdiff.1 hc
      simp only [v333374, w617380, mem_filter, w302391] at this ⊢
      tauto
    refine (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _).trans ?_
    exact (w879576 i (filter_subset _ _)).trans_le ((div_le_iff₀ (w619909 i)).2 hi)

end w357961.w561779
