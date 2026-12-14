module
public import P.M92612
import P.M71062

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R) {u : ℕ → ℕ}

theorem v728558 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ v928440 m ↔ (ℓ : ℕ) ∈ m.primeFactors := by
  unfold v928440
  exact Finset.mem_subtype

private theorem w987527 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ v928440 m) :
    (0 : ℝ) < m.factorization ℓ := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.1 (v728558.1 h)
  exact_mod_cast hp.factorization_pos_of_dvd hm hd

theorem v195959 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ v928440 m) : 0 < Real.log ℓ / m.factorization ℓ :=
  div_pos (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)) (w987527 h)

theorem w430912 (m : ℕ) : ∑ ℓ ∈ v928440 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold v928440
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

private theorem v508280 (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ / m.factorization ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem w341060 (i : ℕ) : 0 ≤ Real.log (u i) * (S.lam i : ℝ) ^ 2 :=
  mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)

theorem w330368 (n n' : S.w703009) (i : ℕ) : 0 ≤ S.w506045 u n n' i :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (v508280 _ ℓ) (sq_nonneg _))
    (S.w341060 i)

theorem w552625 (n n' n'' : S.w703009) (i : ℕ) : S.w506045 u n n'' i ≤ 2 * S.w506045 u n n' i + 2 * S.w506045 u n' n'' i := by
  unfold w506045
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ _ => ?_) (S.w341060 i)
  have hw := v508280 (u i) ℓ
  have ht := dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)
  have h₀ := dist_nonneg (x := n i ℓ) (y := n'' i ℓ)
  have h2 : dist (n i ℓ) (n'' i ℓ) ^ 2 ≤
      2 * dist (n i ℓ) (n' i ℓ) ^ 2 + 2 * dist (n' i ℓ) (n'' i ℓ) ^ 2 := by
    nlinarith [sq_nonneg (dist (n i ℓ) (n' i ℓ) - dist (n' i ℓ) (n'' i ℓ))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem w759580 (n n' : S.w703009) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ v928440 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.w506045 u n n' i := by
  have w463900 : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  have hcs := Finset.sq_sum_div_le_sum_sq_div (v928440 (u i))
    (fun ℓ => dist (n i ℓ) (n' i ℓ) * Real.log ℓ)
    (g := fun ℓ : Nat.Primes => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    fun ℓ hℓ => mul_pos (w987527 hℓ) (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))
  rw [w430912, div_le_iff₀ w463900] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hsum : ∑ ℓ ∈ v928440 (u i), (dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 /
      (((u i).factorization ℓ : ℝ) * Real.log ℓ) =
      ∑ ℓ ∈ v928440 (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)).ne'
    have w573381 := (w987527 hℓ).ne'
    field_simp
  unfold w506045
  rw [hsum]
  field_simp

private theorem w409500 {a b : ℕ} (h : Nat.Coprime a b) {ℓ : Nat.Primes} (ha : ℓ ∈ v928440 a)
    (hb : ℓ ∈ v928440 b) : False :=
  ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors (v728558.1 ha))
    (Nat.dvd_of_mem_primeFactors (v728558.1 hb)))

theorem _root_.w357961.w075803.w088337 {A : v746865} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).w907786 (n k ℓ) = 0) :
    ∃ (ν : v746865.v001272 A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ v928440 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ v928440 (v k), f ℓ (n k ℓ)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → Fin m, ∀ ℓ k, ℓ ∈ v928440 (v k) → ℓ ∈ v928440 (v (c ℓ)) :=
    ⟨fun ℓ => if h : ∃ k, ℓ ∈ v928440 (v k) then h.choose else ⟨0, hm⟩, fun ℓ k hk => by
      have h : ∃ k, ℓ ∈ v928440 (v k) := ⟨k, hk⟩
      simpa only [h, ↓reduceDIte] using h.choose_spec⟩
  refine ⟨⟨Finset.univ.biUnion fun k => v928440 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c,
    fun ℓ hℓ => ?_, fun _ => rfl, fun w573381 f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have key : ∀ k, ∀ ℓ ∈ v928440 (v k), c ℓ = k := fun k ℓ hℓ => by
      by_contra w713276
      exact w409500 (w573381 w713276) (hc ℓ k hℓ) hℓ
    rw [Finset.sum_biUnion fun k _ k' _ hkk' =>
      Finset.disjoint_left.2 fun ℓ h h' => w409500 (w573381 hkk') h h']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => by
      dsimp only
      rw [key k ℓ hℓ]

variable (hu : (v921748.fin u).v364617 R)
include hu

theorem w019688 :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((v921748.fin u).depth R)) :=
  (w913560.v860484.w457222 hu.2.1).1

theorem w369750 : S.w768461 u (fun _ _ => v887503.o) ∧ (S.v485645 (.fin u)).ν 0 = S.v749107 u fun _ _ => v887503.o := by
  refine ⟨⟨fun _ ℓ => w877358.w464316 _, 0, .of_forall fun i => by simp [w506045]⟩, ?_⟩
  have h := ((S.w797018 hu).w284144 0 _ S.w647756).2
  simpa [w877358.w016002] using h

theorem w283330 (Γ : ℕ → Subgroup w354531) (p : (S.v485645 (.fin u)).B)
    (hp : ∀ h : w675311, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.w768461 u n ∧ S.v749107 u n = p ∧ ∀ i, ∀ ℓ ∈ v928440 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  obtain ⟨n₀, hn₀, rfl⟩ := (S.w797018 hu).surj p
  have step : ∀ i, ∃ (q : ∀ ℓ, S.A.X ℓ) (g₀ : Γ i), (∀ ℓ, (S.A.pl ℓ).w907786 (q ℓ) = 0) ∧
      (∀ ℓ ∈ v928440 (u i), ∀ h ∈ Γ i, h • q ℓ = q ℓ) ∧
      ∑ ℓ ∈ v928440 (u i), Real.log ℓ / (u i).factorization ℓ * dist (q ℓ) (n₀ i ℓ) ^ 2 ≤
        2 * ∑ ℓ ∈ v928440 (u i),
          Real.log ℓ / (u i).factorization ℓ * dist ((g₀ : w354531) • n₀ i ℓ) (n₀ i ℓ) ^ 2 := by
    intro i
    have : ∀ ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun ℓ =>
      ⟨fun g => isometry_smul (S.A.X ℓ) (g : w354531)⟩
    obtain ⟨q, g₀, hK, hfix, hle⟩ := v767560.w950084 (G := Γ i) (v928440 (u i))
      (w := fun ℓ => Real.log ℓ / (u i).factorization ℓ) (fun ℓ hℓ => v195959 hℓ)
      (K := fun ℓ => {n | n ∈ (S.A.pl ℓ).B ∧ (S.A.pl ℓ).w907786 n = 0}) (fun ℓ => w877358.w456682 _)
      (fun _ => v887503.o) (fun g ℓ => (S.A.w713460 ℓ g v887503.o).2) (n₀ i)
      (fun g ℓ => ⟨by rw [S.A.w174101]; trivial, (S.A.w713460 ℓ g _).1.trans (hn₀.1 i ℓ)⟩)
    exact ⟨q, g₀, fun ℓ => (hK ℓ).2, fun ℓ hℓ h hh => hfix ⟨h, hh⟩ ℓ hℓ, hle⟩
  choose q g₀ hq hfix hle using step
  let h : w675311 := fun i => (g₀ i : w354531)
  obtain ⟨w427098, w167635⟩ := (S.w797018 hu).w827110 h n₀ hn₀
  rw [hp h fun i => (g₀ i).2] at w167635
  have w399197 := (S.w797018 hu).w832431 _ _ w427098 hn₀
  rw [← w167635, dist_self, sq, zero_mul] at w399197
  have w337904 : Tendsto (S.w506045 u q n₀) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using w399197.const_mul 2) (fun i => S.w330368 _ _ i) fun i => ?_
    unfold w506045
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hle i) (S.w341060 i)
  have hq' : S.w768461 u q := by
    obtain ⟨C, hC⟩ := hn₀.2
    refine ⟨hq, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, w337904.eventually (ge_mem_nhds one_pos)] with i hi hi'
    exact (S.w552625 q n₀ _ i).trans (by linarith)
  refine ⟨q, hq', ?_, hfix⟩
  have hd := (S.w797018 hu).w832431 q n₀ hq' hn₀
  have h0 := tendsto_nhds_unique hd w337904
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

theorem w010153 {x : S.X} {y} {n : S.w703009} (hy : S.v208099 y x.1) (hn : S.w768461 u n) :
    Tendsto (fun i => (∑ ℓ ∈ v928440 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((v921748.fin u).depth R * (S.v485645 (.fin u)).w427330 x (S.v749107 u n))) := by
  refine ((w019688 hu).mul ((S.w797018 hu).w949475 x y n hy hn)).congr' ?_
  filter_upwards [hu.1, S.w627796] with i hi hs
  have hL : Real.log (u i) ≠ 0 := (Real.log_pos (by exact_mod_cast hi)).ne'
  obtain ⟨hl, w513829⟩ := mul_ne_zero_iff.1 hs.ne'
  field_simp

theorem w044953 {n : S.w703009} (hn : S.w768461 u n) {a : ℝ}
    (ha : (v921748.fin u).depth R * dist (S.v749107 u n) ((S.v485645 (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ v928440 (u i), dist (n i ℓ) v887503.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  obtain ⟨ho, hν⟩ := S.w369750 hu
  have hw := (S.w797018 hu).w832431 n _ hn ho
  rw [← hν] at hw
  have hlim := (w019688 hu).mul (hw.sqrt)
  rw [Real.sqrt_sq dist_nonneg] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds ha), hu.1, S.w627796] with i hi h2 hs
  obtain ⟨hl, w513829⟩ := mul_ne_zero_iff.1 hs.ne'
  have w605702 : 0 < (S.lam i : ℝ) :=
    (Nat.cast_nonneg _).lt_of_ne' (pow_ne_zero_iff two_ne_zero |>.1 hl)
  have hJ' : 0 < R.J i := by
    have := hs
    rw [mul_comm] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hcs := S.w759580 n (fun _ _ => v887503.o) h2 w605702
  have hX : 0 ≤ Real.log (u i) * S.lam i := mul_nonneg (Real.log_natCast_nonneg _) w605702.le
  have hle : ∑ ℓ ∈ v928440 (u i), dist (n i ℓ) v887503.o * Real.log ℓ ≤
      Real.log (u i) * S.lam i * √(S.w506045 u n (fun _ _ => v887503.o) i) := by
    rw [← Real.sqrt_sq hX, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  refine hle.trans ?_
  have : Real.log (u i) * S.lam i * √(S.w506045 u n (fun _ _ => v887503.o) i) =
      Real.log (u i) / R.J i * √(S.w506045 u n (fun _ _ => v887503.o) i) * (S.lam i * R.J i) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hi.le (by positivity)

end v232698
end w357961.w075803
