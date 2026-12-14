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

theorem v728558 {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ v928440 m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem v195959 {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ v928440 m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (v728558.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem w430912 (m : ℕ) : ∑ ℓ ∈ v928440 m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem w330368 (n n' : S.w703009) (i : ℕ) : 0 ≤ S.w506045 u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (v195959 h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem w552625 (n n' n'' : S.w703009) (i : ℕ) : S.w506045 u n n'' i ≤ 2 * S.w506045 u n n' i + 2 * S.w506045 u n' n'' i := by
  simp only [w506045, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have w881442 := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := w881442.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (v195959 h).le]

theorem w759580 (n n' : S.w703009) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ v928440 (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.w506045 u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (v928440 (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (v195959 h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using v195959 h
    field_simp
  · rw [w430912, w506045]
    field_simp

theorem _root_.w357961.w075803.w088337 {A : v746865} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).w907786 (n k ℓ) = 0) :
    ∃ (ν : v746865.v001272 A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ v928440 (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ v928440 (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ v928440 (v k') → ℓ ∈ v928440 (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ v928440 (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => v928440 (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun w073250 f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have w821279 : Pairwise fun k k' => Disjoint (v928440 (v k)) (v928440 (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (w073250 h).disjoint_primeFactors (v728558.1 h₁) (v728558.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => w821279 h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (w821279 h) (hc ℓ k hℓ) hℓ
    rw [← e]

variable (hu : (v921748.fin u).v364617 R)
include hu

theorem w019688 :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((v921748.fin u).depth R)) :=
  hu.2.1.w457222.1

theorem w369750 : S.w768461 u (fun _ _ => v887503.o) ∧ (S.v485645 (.fin u)).ν 0 = S.v749107 u fun _ _ => v887503.o := by
  simpa only [w903466.v171606, w877358.w016002] using (S.w797018 hu).w284144 0 _ w647756

theorem w283330 (Γ : ℕ → Subgroup w354531) (p : (S.v485645 (.fin u)).B)
    (hp : ∀ h : w675311, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.w768461 u n ∧ S.v749107 u n = p ∧ ∀ i, ∀ ℓ ∈ v928440 (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.w797018 hu
  obtain ⟨n, w236842, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => v767560.w950084 (G := Γ i) (X := S.A.X) (v928440 (u i)) (fun _ => v195959)
    (fun ℓ => (S.A.pl ℓ).w456682) (fun _ => v887503.o) (fun g ℓ => (S.A.w713460 ℓ g.1 v887503.o).2) (n i)
    fun g ℓ => ⟨S.A.w174101 ℓ ▸ Set.mem_univ _, (S.A.w713460 ℓ g.1 _).1.trans (w236842.1 i ℓ)⟩
  choose n' h mem fix w305471 using one
  obtain ⟨w160935, w766643⟩ := link.w827110 (fun i => h i) n w236842
  have w043798 := link.w832431 _ _ w160935 w236842
  rw [← w766643, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at w043798
  have close : Tendsto (S.w506045 u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.w330368 _ _) (fun i => ?_) (by simpa using w043798.const_mul 2)
    rw [w506045, w506045, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (w305471 i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have w612395 : S.w768461 u n' := by
    obtain ⟨C, hC⟩ := w236842.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.w552625 (u := u) n' n (fun _ _ => v887503.o) i]
  refine ⟨n', w612395, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.w832431 _ _ w612395 w236842) close))

theorem w010153 {x : S.X} {y} {n : S.w703009} (hy : S.v208099 y x.1) (hn : S.w768461 u n) :
    Tendsto (fun i => (∑ ℓ ∈ v928440 (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((v921748.fin u).depth R * (S.v485645 (.fin u)).w427330 x (S.v749107 u n))) := by
  refine ((w019688 hu).mul ((S.w797018 hu).w949475 x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem w044953 {n : S.w703009} (hn : S.w768461 u n) {a : ℝ}
    (ha : (v921748.fin u).depth R * dist (S.v749107 u n) ((S.v485645 (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ v928440 (u i), dist (n i ℓ) v887503.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (v921748.fin u).depth R * dist (S.v749107 u n) ((S.v485645 (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.w457222.2 dist_nonneg
  have lim := ((w019688 hu).pow 2).mul ((S.w797018 hu).w832431 _ _ hn (S.w369750 hu).1)
  rw [← (S.w369750 hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.w506348]
    with i hi h2 ⟨hl, w513829, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.w759580 (u := u) n (fun _ _ => v887503.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end v232698
end w357961.w075803
