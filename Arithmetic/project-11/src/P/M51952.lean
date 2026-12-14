module

public import P.M54562
public import P.M22145
import P.M10547
import P.M52947
import P.M88122

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v622112
open v746865
variable {A : v746865} (d : v622112 A) (C : ℝ)

def _root_.w357961.w945367 (s : Finset Nat.Primes) (u : ℤ) : ℝ := ∑ ℓ ∈ s, padicValInt ℓ u * Real.log ℓ

def w719626 : Prop :=
  ∀ {k} (E : w494126 A k) (p : ℤ × ℤ) (ν : v001272 A) (𝔓 : Fin k → Finset Nat.Primes), IsCoprime p.1 p.2 →
    E.w932892 (v385319 p) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) → (∀ v, Disjoint (𝔓 v) ν.supp) →
    (d.w733565 ν (E.w915440 (2 * E.w492462)) + ht p * (w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2) +
        (E.w492462 + (E.v892529 (v385319 p)).v463997) * ∑ v, (E.R v - (E.z v).v463997) * w945367 (𝔓 v) (E.u v p) -
        C * E.w492462 ^ 2 * Real.log (2 * E.w492462) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) - d.w664959 ν (E.v892529 (v385319 p))) ∧
    ∀ v₀, E.w858857 v₀ = 1 → p.1.natAbs < p.2.natAbs →
      d.w733565 ν (E.w915440 (2 * E.w492462)) + ht p * (w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2) +
        (E.w492462 + (E.v892529 (v385319 p)).v463997) * (∑ v, (E.R v - (E.z v).v463997) * w945367 (𝔓 v) (E.u v p) +
          (E.R v₀ - (E.z v₀).v463997) * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) - C * E.w492462 ^ 2 * Real.log (2 * E.w492462) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) +
        d.w731718 (E.v892529 (v385319 p)) (E.z v₀) E.w492462 (E.R v₀) (p.2 / p.1) - d.w664959 ν (E.v892529 (v385319 p))

private theorem w901520 (n : ℕ) : 0 ≤ Real.log (2 * n) := by
  exact_mod_cast Real.log_natCast_nonneg (2 * n)

theorem w873677 : ∀ᶠ C in atTop, d.w719626 C := by
  filter_upwards [eventually_ge_atTop 200] with C hC k E p ν 𝔓 hc hp hd hν
  have w194281 := mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.w492462 : ℝ)) (w901520 E.w492462))
  refine ⟨?_, fun v w573381 h => ?_⟩
  · have sum := w668174.v812981 d E ν hc hp hd hν (fun _ => 0) fun _ => w668174.w565553 d E hc hp
    rw [Finset.sum_const_zero] at sum
    simp only [w945367]
    linarith
  · have sum := w668174.v812981 d E ν hc hp hd hν _ fun _ => w668174.w921741 d E hp w573381 h
    rw [w668174.w819661 d (w668174.w093978 E hp)] at sum
    simp only [w945367]
    linarith

section w739280
variable {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

private theorem w639017 (v : Fin k) (i j : Fin 2) : |E.w858857 v i j| ≤ E.H := by
  rw [← Int.natCast_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.w858857 v q.1 q.2).natAbs) (Finset.mem_univ (i, j))).trans
    (E.bound v)

private theorem w587268 (v : Fin k) : 1 ≤ E.H := by
  by_contra h
  have zero : E.w858857 v = 0 := by
    ext i j
    exact abs_nonpos_iff.1 ((w639017 E v i j).trans (by omega))
  simpa [zero] using E.one v

private theorem w453655 : E.w492462 = 0 ∨ (1 : ℝ) ≤ E.w492462 ∧ (1 : ℝ) ≤ E.H := by
  refine E.w492462.eq_zero_or_pos.imp_right fun h => ?_
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨by exact_mod_cast h, by exact_mod_cast w587268 E v⟩

private theorem w288214 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  have hH := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul ha hb (abs_nonneg _) hH
  have h₂ := mul_le_mul hc he (abs_nonneg _) hH
  have h₃ := abs_add_le (a * b) (c * e)
  rw [abs_mul, abs_mul] at h₃
  linarith

private theorem w539078 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  have hN : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast w668174.w991282 hc
  have hH : (0 : ℝ) < E.H := by exact_mod_cast w587268 E v
  have le : |E.u v p| ≤ 2 * E.H * (max p.1.natAbs p.2.natAbs : ℕ) :=
    w288214 (w639017 E v 0 0) (by rw [← Int.natCast_natAbs]; omega) (w639017 E v 0 1)
      (by rw [← Int.natCast_natAbs]; omega)
  rw [ht, add_comm, ← Real.log_mul (by positivity) hN.ne']
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 (w668174.w746958 E hp v)))
    (by simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast, Int.cast_two] using (Int.cast_le (R := ℝ)).2 le)

private theorem w724149 (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := fun v w h => by
  have ne : E.w858857 v 0 0 * E.w858857 w 0 1 - E.w858857 v 0 1 * E.w858857 w 0 0 ≠ 0 := fun e => E.w560302 h <| by
    simp only [E.cast, w837720, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.1 e
  have le : |E.w858857 v 0 0 * E.w858857 w 0 1 - E.w858857 v 0 1 * E.w858857 w 0 0| ≤ (2 * E.H) ^ 2 := by
    have := w288214 (w639017 E v 0 0) (w639017 E w 0 1) (w639017 E v 0 1)
      ((abs_neg _).trans_le (w639017 E w 0 0))
    rw [mul_neg, ← sub_eq_add_neg] at this
    nlinarith
  refine ⟨_, ne, ?_, fun m => w668174.w588497 hc⟩
  rw [← Nat.cast_two (R := ℝ), ← Real.log_pow]
  exact Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) (by exact_mod_cast le)

private theorem w495577 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ w945367 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) y z ≤
        A.w464261 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (w225675 z.w219048 * w225675 y.w219048) := by
  classical
  obtain ⟨𝔓, 𝔔, hd, h⟩ := w668174.w495577 (w668174.w746958 E hp)
    (mul_nonneg zero_le_two (w901520 E.H)) (w724149 E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨w821279, mem, w456622⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (mem ℓ).2 (.inl hℓ), ?_, fun y z => ?_⟩
  · rw [← w668174.w534353 all, Finset.sum_union w821279, w945367]
    linarith
  · have low := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ 𝔔 v) => (neg_le_abs _).trans (w668174.w029468 ℓ (E.u v p) y z)
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at low
    rw [w119051 (w668174.w746958 E hp v) y z _ all, Finset.sum_union w821279]
    linarith [mul_le_mul_of_nonneg_right w456622 (mul_nonneg (w603083 z.w219048) (w603083 y.w219048))]

variable {d C} in
private theorem w234850.w493523 (h : d.w234850 C) (ν : v001272 A) :
    -∑ v, d.w664959 ν (E.z v) - 4 * C * (E.w492462 ^ 2 * Real.log (2 * E.H) + E.w492462 ^ 2 * Real.log (2 * E.w492462)) ≤
      d.w733565 ν (E.w915440 (2 * E.w492462)) := by
  refine le_of_eq_of_le ?_ (h E ν _ le_rfl)
  rw [Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_two]
  rcases w453655 E with h₀ | ⟨hR, hH⟩
  · simp [h₀]
  · rw [Real.log_mul (x := 2 * E.H) (by positivity) (by positivity)]
    ring

private theorem w889944 (hp : E.w932892 (v385319 p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * w225675 (E.v892529 (v385319 p)).w219048 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2) +
      (E.w492462 + (E.v892529 (v385319 p)).v463997) * ∑ v, (E.R v - (E.z v).v463997) * ln v := by
  have w492462 : (E.w492462 : ℝ) = k * R := by simp [w904492.v999155.w492462, hR]
  have inner : t * (E.w492462 - (E.v892529 (v385319 p)).v463997) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).v463997) * ln v := by
    rw [w668174.w818702 E hp, w904492.v999155.w492462, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (w668174.w491130 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (w668174.w491130 (w668174.w093978 E hp))
  have w542889 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [w560912.w643623 (show v296260 (A.M.Sub Unit) = 1 from A.mass)]
  rw [w492462] at w542889 range ⊢
  linarith
end w739280

theorem w280056 : ∀ᶠ C in atTop, d.w279483 C := by
  obtain ⟨C₁, w868153, h₁⟩ := (d.w154510.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.w873677.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC k E p hc hp
  have low := w868153.w493523 E (v001272.triv A)
  have main := (star E p (v001272.triv A) (fun _ => ∅) hc hp (fun _ _ _ => by simp) fun _ => by simp).1
  have height := mul_nonneg (Real.log_natCast_nonneg (max p.1.natAbs p.2.natAbs)) (sq_nonneg (w225675 (E.v892529 (v385319 p))))
  simp only [w945367, Finset.sum_empty, mul_zero, Finset.sum_const_zero, w115126] at low main
  rw [← ht] at height
  rcases w453655 E with h₀ | ⟨hR, hH⟩
  · simp only [h₀, Nat.cast_zero] at low main ⊢
    linarith
  have w378594 : Real.log (2 * E.H) ≤ Real.log (2 * E.H * E.w492462) := Real.log_le_log (by positivity) (by nlinarith)
  have w423802 : Real.log (2 * E.w492462) ≤ Real.log (2 * E.H * E.w492462) := Real.log_le_log (by positivity) (by nlinarith)
  have sq := sq_nonneg (E.w492462 : ℝ)
  linarith [mul_le_mul_of_nonneg_left w378594 (mul_nonneg h₁ sq), mul_le_mul_of_nonneg_left w423802 (mul_nonneg h₁ sq),
    mul_le_mul_of_nonneg_left w423802 (mul_nonneg h₂ sq),
    mul_le_mul_of_nonneg_right hC (mul_nonneg sq ((w901520 E.w492462).trans w423802))]

private theorem w354428 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * ((k * R : ℕ) ^ 2 * Real.log (2 * H) + (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ))) +
      C₂ * (k * R : ℕ) ^ 2 * Real.log (2 * (k * R : ℕ)) + 10 * (k ^ 3 * R ^ 2 * Real.log (2 * H)) ≤ w023137 C k R H := by
  have w778835 : (k : ℝ) ^ 2 ≤ k ^ 3 := by
    rw [pow_succ _ 2, sq]
    exact_mod_cast Nat.mul_le_mul_right k (Nat.le_mul_self k)
  have X := mul_nonneg (sq_nonneg (R : ℝ)) (w901520 H)
  have Y := mul_nonneg (sq_nonneg ((k * R : ℕ) : ℝ)) (w901520 (k * R))
  have X' := mul_nonneg (pow_nonneg k.cast_nonneg 3) X
  rw [w023137, mul_assoc 2 (k : ℝ)]
  rw [Nat.cast_mul] at Y ⊢
  linarith [mul_le_mul_of_nonneg_right hC X', mul_le_mul_of_nonneg_right hC Y, mul_nonneg h₂ X',
    mul_le_mul_of_nonneg_right w778835 (mul_nonneg h₁ X)]

theorem w638768 : ∀ᶠ C in atTop, d.w801447 C := by
  obtain ⟨C₁, w868153, h₁⟩ := (d.w154510.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, star, h₂⟩ := (d.w873677.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC k E R p ν hR hc hp hν
  have w492462 : E.w492462 = k * R := by simp [w904492.v999155.w492462, hR]
  obtain ⟨𝔓, hd, share⟩ := w495577 E hc hp
  obtain ⟨fin, inf⟩ := star E p ν 𝔓 hc hp hd fun v =>
    Finset.disjoint_left.2 fun ℓ hℓ w534591 => hν ℓ w534591 v ((share v).1 ℓ hℓ)
  have low := w868153.w493523 E ν
  have err := w492462 ▸ w354428 h₁ h₂ hC k R E.H
  have w378594 := w901520 E.H
  have w297015 : ∀ v, w225675 (E.z v).w219048 * w225675 (E.v892529 (v385319 p)).w219048 ≤ k * R ^ 2 := fun v => by
    have := mul_le_mul (w668174.w257955 (E.int v)) (w668174.w257955 (w668174.w093978 E hp)) (w603083 _) (by positivity)
    rw [hR, w492462, Nat.cast_mul] at this
    linarith
  have w607123 : ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) ≤
      ∑ v, A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) + 2 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) := by
    refine (Finset.sum_le_sum fun v _ => ((share v).2.2 _ _).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (w297015 v) (by positivity)) _)).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have mid : ∀ ln w514497 : Fin k → ℝ, (∀ v, 0 ≤ w514497 v) →
      (∀ v, ht p - w514497 v ≤ Real.log |(E.u v p : ℝ)| + ln v) →
      ht p * w225675 (E.v892529 (v385319 p)).w219048 ^ 2 - 4 * k * R ^ 2 * ∑ v, w514497 v - 8 * (k ^ 3 * R ^ 2 * Real.log (2 * E.H)) ≤
        ht p * (w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2) + (E.w492462 + (E.v892529 (v385319 p)).v463997) *
          (∑ v, (E.R v - (E.z v).v463997) * w945367 (𝔓 v) (E.u v p) + ∑ v, (E.R v - (E.z v).v463997) * ln v) := by
    intro ln w514497 pos h
    have := w889944 E hp hR (ht p) (ln := fun v => w945367 (𝔓 v) (E.u v p) + ln v)
      (δ := fun v => w514497 v + k * (2 * Real.log (2 * E.H))) (fun v => add_nonneg (pos v) (by positivity))
      fun v => by linarith [(share v).2.1, h v]
    simp only [mul_add (E.R _ - _ : ℝ), Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at this
    linarith
  have w514497 : ∀ v, ht p - max (ht p - Real.log |(E.u v p : ℝ)|) 0 ≤ Real.log |(E.u v p : ℝ)| + 0 := fun v => by
    linarith [le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0]
  refine ⟨?_, fun v => ?_, fun v₀ w573381 h => ?_⟩
  · have := mid (fun _ => 0) _ (fun v => le_max_right _ 0) w514497
    simp only [mul_zero, Finset.sum_const_zero, add_zero] at this
    linarith
  · have w464261 := (le_abs_self _).trans (w884901 (w668174.w746958 E hp v) (E.v892529 (v385319 p)) (E.z v))
    have err := w354428 (C := C) le_rfl le_rfl (by linarith) k R E.H
    have w778835 : (k : ℝ) ≤ k ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero k
    have X := mul_nonneg (sq_nonneg (R : ℝ)) w378594
    linarith [mul_le_mul_of_nonneg_right (w539078 E hc hp v)
        (mul_nonneg (w603083 (E.z v).w219048) (w603083 (E.v892529 (v385319 p)).w219048)),
      mul_le_mul_of_nonneg_left (w297015 v) w378594, mul_le_mul_of_nonneg_right w778835 X,
      mul_nonneg (pow_nonneg k.cast_nonneg 3) X]
  ·
    have node : ht p = Real.log |(E.u v₀ p : ℝ)| + Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
      have u : E.u v₀ p = p.1 := by simp [w494126.u, w573381]
      have h₁ : (p.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (u ▸ w668174.w746958 E hp v₀)
      have h₂ : (p.2 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
      simp [u, w668174.w965530 h, Real.log_div h₂ h₁]
    have := mid (fun v => if v = v₀ then Real.log |((p.2 / p.1 : ℚ) : ℝ)| else 0)
      (fun v => if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) (fun v => by positivity) fun v => by
        by_cases e : v = v₀
        · simp [e, node]
        · simpa only [ne_eq, e, not_false_eq_true, ite_true, ite_false] using w514497 v
    have main := inf v₀ w573381 h
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_filter] at this
    rw [show d.w731718 (E.v892529 (v385319 p)) (E.z v₀) (k * R) R = d.w731718 _ _ E.w492462 (E.R v₀) by rw [w492462, hR]]
    linarith

end v622112
end w357961
