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
  filter_upwards [eventually_ge_atTop 200] with C hC
  intro k E p ν 𝔓 hc hp hd hν
  have hm := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (sq_nonneg (E.w492462 : ℝ)) (w901520 E.w492462))
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := w668174.v812981 d E ν hc hp hd hν (fun _ => 0)
      fun j hj => w668174.w565553 d E hc hp hj
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold w945367
    linarith
  · have h := w668174.v812981 d E ν hc hp hd hν _
      fun j hj => w668174.w921741 d E hp hv₀ hlt hj
    rw [w668174.w819661 d (w668174.w093978 E hp)] at h
    unfold w945367
    linarith

section w739280
variable {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

private theorem w639017 (v : Fin k) (i j : Fin 2) : |E.w858857 v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.w858857 v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

private theorem w453655 : E.w492462 = 0 ∨ (1 : ℝ) ≤ E.w492462 ∧ (1 : ℝ) ≤ E.H := by
  rcases Nat.eq_zero_or_pos E.w492462 with h | h
  · exact Or.inl h
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := E.R) h.ne'
  refine Or.inr ⟨by exact_mod_cast h, Nat.one_le_cast.2 (Nat.pos_of_ne_zero fun hH => ?_)⟩
  have h0 : ∀ i j, E.w858857 v i j = 0 := fun i j =>
    abs_nonpos_iff.mp (by have := w639017 E v i j; omega)
  simpa [Matrix.det_fin_two, h0] using E.one v

private theorem w288214 {a b c e H N : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ N) (hc : |c| ≤ H) (he : |e| ≤ N) :
    |a * b + c * e| ≤ 2 * H * N := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg e]

private theorem w539078 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) (v : Fin k) :
    Real.log |(E.u v p : ℝ)| ≤ ht p + Real.log (2 * E.H) := by
  set N := max p.1.natAbs p.2.natAbs with hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w668174.w991282 hc
  have h1 : |p.1| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_left _ _
  have h2 : |p.2| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
  have hb : |(E.u v p : ℝ)| ≤ 2 * (E.H : ℝ) * N := by
    exact_mod_cast w288214 (w639017 E v 0 0) h1 (w639017 E v 0 1) h2
  have hu : (1 : ℝ) ≤ |(E.u v p : ℝ)| := by
    exact_mod_cast Int.one_le_abs (w668174.w746958 E hp v)
  have hH : (0 : ℝ) < 2 * E.H := by nlinarith
  calc Real.log |(E.u v p : ℝ)| ≤ Real.log (2 * E.H * N) := Real.log_le_log (by linarith) hb
    _ = ht p + Real.log (2 * E.H) := by
        rw [Real.log_mul hH.ne' (by positivity), ht, ← hN, add_comm]

private theorem w724149 (hc : IsCoprime p.1 p.2) : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧
    Real.log |(D : ℝ)| ≤ 2 * Real.log (2 * E.H) ∧ ∀ m, m ∣ E.u v p → m ∣ E.u w p → m ∣ D := by
  intro v w hvw
  set D := E.w858857 v 0 0 * E.w858857 w 0 1 - E.w858857 v 0 1 * E.w858857 w 0 0
  have hD : D ≠ 0 := fun h0 => E.w560302 hvw (by
    rw [E.cast v, E.cast w]
    simp only [w837720, Matrix.map_apply]
    exact_mod_cast sub_eq_zero.mp h0)
  refine ⟨D, hD, ?_, fun m w573381 hw => w668174.w588497 hc w573381 hw⟩
  have hb : |D| ≤ 2 * (E.H : ℤ) * E.H := by
    have := w288214 (w639017 E v 0 0) (w639017 E w 0 1)
      (by rw [abs_neg]; exact w639017 E v 0 1) (w639017 E w 0 0)
    rwa [neg_mul, ← sub_eq_add_neg] at this
  have w751357 : |(D : ℝ)| ≤ (2 * E.H) ^ 2 := by
    have : |(D : ℝ)| ≤ 2 * (E.H : ℝ) * E.H := by exact_mod_cast hb
    nlinarith [sq_nonneg (E.H : ℝ)]
  calc Real.log |(D : ℝ)| ≤ Real.log ((2 * E.H) ^ 2) :=
        Real.log_le_log (abs_pos.mpr (Int.cast_ne_zero.mpr hD)) w751357
    _ = 2 * Real.log (2 * E.H) := by rw [Real.log_pow]; norm_num

end w739280

variable {d C} in
private theorem w234850.w493523 (h : d.w234850 C) {k : ℕ} (E : w494126 A k) (ν : v001272 A) :
    -∑ v, d.w664959 ν (E.z v) - 4 * C * (E.w492462 ^ 2 * Real.log (2 * E.H) + E.w492462 ^ 2 * Real.log (2 * E.w492462)) ≤
      d.w733565 ν (E.w915440 (2 * E.w492462)) := by
  refine le_trans (le_of_eq ?_) (h E ν (2 * E.w492462) le_rfl)
  rw [Finset.sum_neg_distrib]; push_cast
  rcases w453655 E with h0 | ⟨hR, hH⟩
  · simp [h0]
  · rw [Real.log_mul (x := 2 * (E.H : ℝ)) (y := 2 * (E.w492462 : ℝ)) (by positivity) (by positivity)]
    ring

theorem w280056 : ∀ᶠ C in atTop, d.w279483 C := by
  obtain ⟨C₁, hC₁, hg⟩ := ((eventually_ge_atTop 0).and d.w154510).exists
  obtain ⟨C₂, hC₂, hpe⟩ := ((eventually_ge_atTop 0).and d.w873677).exists
  filter_upwards [eventually_ge_atTop (8 * C₁ + C₂)] with C hC
  intro k E p hc hp
  have h₁ := hg.w493523 E (v001272.triv A)
  have h₂ := (hpe E p (v001272.triv A) (fun _ => ∅) hc hp
    (fun _ _ _ => Finset.disjoint_empty_left _) fun _ => Finset.disjoint_empty_left _).1
  simp only [w945367, Finset.sum_empty, mul_zero, Finset.sum_const_zero, d.w115126,
    d.w772610] at h₁ h₂
  have hn : 0 ≤ ht p * w225675 (E.v892529 (v385319 p)) ^ 2 :=
    mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)
  have hL : 4 * C₁ * (E.w492462 ^ 2 * Real.log (2 * E.H) + E.w492462 ^ 2 * Real.log (2 * E.w492462)) +
      C₂ * E.w492462 ^ 2 * Real.log (2 * E.w492462) ≤ C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by
    rcases w453655 E with h0 | ⟨hR, hH⟩
    · simp [h0]
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.H : ℝ) ≤ 2 * E.H * E.w492462)
    have := Real.log_le_log (by positivity) (by nlinarith : 2 * (E.w492462 : ℝ) ≤ 2 * E.H * E.w492462)
    have := w901520 E.w492462
    calc _ ≤ 4 * C₁ * (E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) +
            E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) +
          C₂ * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by gcongr
      _ = (8 * C₁ + C₂) * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by ring
      _ ≤ _ := by gcongr; exact Real.log_nonneg (by nlinarith)
  nlinarith

private theorem w495577 {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ} (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ w945367 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) y z ≤
        A.w464261 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (w225675 z.w219048 * w225675 y.w219048) := by
  have hu := w668174.w746958 E hp
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    w668174.w495577 hu (mul_nonneg zero_le_two (w901520 E.H)) (w724149 E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, w157548, hQ⟩ := h v
  have hs (ℓ : Nat.Primes) (hℓ : ((ℓ : ℕ) : ℤ) ∣ E.u v p) : ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    Finset.mem_union.2 ((w157548 ℓ).1 hℓ)
  refine ⟨fun ℓ hℓ => (w157548 ℓ).2 (Or.inl hℓ), ?_, fun y z => ?_⟩
  · have := w668174.w534353 hs
    rw [Finset.sum_union hPQ] at this
    unfold w945367
    linarith
  · rw [v746865.w119051 (hu v) y z _ hs, Finset.sum_union hPQ]
    have : ∑ ℓ ∈ 𝔔 v, -A.w087282 ℓ (E.u v p) y z ≤
        ∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ * (w225675 z.w219048 * w225675 y.w219048) :=
      Finset.sum_le_sum fun ℓ _ => (neg_le_abs _).trans (w668174.w029468 ℓ _ y z)
    rw [← Finset.sum_mul, Finset.sum_neg_distrib] at this
    nlinarith [mul_le_mul_of_nonneg_right hQ
      (mul_nonneg dist_nonneg dist_nonneg : 0 ≤ w225675 z.w219048 * w225675 y.w219048)]

private theorem w889944 {k R : ℕ} (t : ℝ) (mv : Fin k → ℝ) (w495259 : ∀ v, |mv v| ≤ R) (m : ℝ) (hm : m = ∑ v, mv v)
    (hm' : |m| ≤ (k : ℝ) * R) (ln δ : Fin k → ℝ) (hδ : ∀ v, 0 ≤ δ v) (hln : ∀ v, t - δ v ≤ ln v) :
    t * (((k : ℝ) * R) ^ 2 - m ^ 2) - 4 * k * R ^ 2 * ∑ v, δ v ≤
      ((k : ℝ) * R + m) * ∑ v, ((R : ℝ) - mv v) * ln v := by
  have hsum : t * ((k : ℝ) * R - m) - 2 * R * ∑ v, δ v ≤
      ∑ v, ((R : ℝ) - mv v) * ln v := by
    calc _ = ∑ v, (((R : ℝ) - mv v) * t - 2 * R * δ v) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hm]
          ring
      _ ≤ _ := Finset.sum_le_sum fun v _ => by
          obtain ⟨h1, h2⟩ := abs_le.1 (w495259 v)
          nlinarith [mul_le_mul_of_nonneg_left (hln v) (by linarith : (0 : ℝ) ≤ R - mv v),
            mul_le_mul_of_nonneg_right (by linarith : (R : ℝ) - mv v ≤ 2 * R) (hδ v)]
  obtain ⟨h1, h2⟩ := abs_le.1 hm'
  have w006139 : 0 ≤ 2 * (R : ℝ) * ∑ v, δ v :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => hδ v)
  nlinarith [mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ k * R + m),
    mul_le_mul_of_nonneg_right (by linarith : (k : ℝ) * R + m ≤ 2 * (k * R)) w006139]

private theorem w354428 {C C₁ C₂ : ℝ} (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) (hC : 4 * C₁ + C₂ + 10 ≤ C) (k R H : ℕ) :
    4 * C₁ * (((k : ℝ) * R) ^ 2 * Real.log (2 * H) + ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R))) +
        C₂ * ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) + 10 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) ≤
      w023137 C k R H ∧ Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤ w023137 C k R H := by
  have hL := w901520 H
  have hM : 0 ≤ Real.log (2 * ((k : ℝ) * R)) := by exact_mod_cast w901520 (k * R)
  have hk : (k : ℝ) ≤ k ^ 3 ∧ (k : ℝ) ^ 2 ≤ k ^ 3 := by
    norm_cast
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    exact ⟨Nat.le_self_pow (by norm_num) k, Nat.pow_le_pow_right hk (by norm_num)⟩
  have b : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := mul_nonneg (by positivity) hL
  have c : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * ((k : ℝ) * R)) := mul_nonneg (sq_nonneg _) hM
  have a : ((k : ℝ) * R) ^ 2 * Real.log (2 * H) ≤ (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2 (sq_nonneg _)) hL
  have a' : Real.log (2 * H) * (R * ((k : ℝ) * R)) ≤
      (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * H) := by
    nlinarith [mul_le_mul_of_nonneg_right hk.1 (mul_nonneg (sq_nonneg (R : ℝ)) hL)]
  unfold w023137
  rw [show (2 : ℝ) * k * R = 2 * (k * R) by ring]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hC b, mul_le_mul_of_nonneg_right hC c,
    mul_le_mul_of_nonneg_left a h₁, mul_nonneg h₂ b]

theorem w638768 : ∀ᶠ C in atTop, d.w801447 C := by
  obtain ⟨C₁, hG, hC₁⟩ := (d.w154510.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, w647901, hC₂⟩ := (d.w873677.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (4 * C₁ + C₂ + 10)] with C hC
  intro k E R p ν hR hc hp hν
  have w181890 : E.w492462 = k * R := by simp [w904492.v999155.w492462, hR]
  have hF := w668174.w093978 E hp
  rw [w181890] at hF
  have w815141 (v) : w225675 (E.z v).w219048 ≤ R := by simpa [hR v] using w668174.w257955 (E.int v)
  have w172296 (v) : |(E.z v).v463997| ≤ R := by simpa [hR v] using w668174.w491130 (E.int v)
  have hFn : w225675 (E.v892529 (v385319 p)).w219048 ≤ (k : ℝ) * R := by exact_mod_cast w668174.w257955 hF
  have w115941 : |(E.v892529 (v385319 p)).v463997| ≤ (k : ℝ) * R := by exact_mod_cast w668174.w491130 hF
  have hL := w901520 E.H
  have w191572 (v) : w225675 (E.z v).w219048 * w225675 (E.v892529 (v385319 p)).w219048 ≤ R * (k * R) :=
    mul_le_mul (w815141 v) hFn dist_nonneg (by positivity)
  have w829029 := w560912.w643623 (by exact A.mass) (E.v892529 (v385319 p))
  obtain ⟨𝔓, hd, w800729⟩ := w495577 E hc hp
  have w323554 (v) : Disjoint (𝔓 v) ν.supp :=
    Finset.disjoint_left.2 fun {ℓ} hℓ hs => hν ℓ hs v ((w800729 v).1 ℓ hℓ)
  have hg : ∑ v, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) (E.v892529 (v385319 p)) (E.z v) ≤
      ∑ v, A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) +
        2 * (k : ℝ) ^ 3 * R ^ 2 * Real.log (2 * E.H) := by
    calc _ ≤ ∑ v, (A.w464261 (E.u v p) (E.v892529 (v385319 p)) (E.z v) +
            k * (2 * Real.log (2 * E.H)) * (R * (k * R))) :=
          Finset.sum_le_sum fun v _ => ((w800729 v).2.2 _ _).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (w191572 v)
              (mul_nonneg k.cast_nonneg (mul_nonneg zero_le_two hL))))
      _ = _ := by rw [Finset.sum_add_distrib]; simp; ring
  obtain ⟨w370927, w665088⟩ := w647901 E p ν 𝔓 hc hp hd w323554
  have w707371 := hG.w493523 E ν
  have w072677 := w354428 hC₁ hC₂ hC k R E.H
  rw [w181890] at w370927 w665088 w707371
  push_cast at w370927 w665088 w707371
  simp only [hR] at w370927 w665088
  have w850081 := w668174.w818702 E hp
  have w522544 (v) : 0 ≤ max (ht p - Real.log |(E.u v p : ℝ)|) 0 := le_max_right _ _
  refine ⟨?_, fun v => ?_, fun v₀ hg1 hlt => ?_⟩
  · have hmid := w889944 (ht p) _ w172296 _ w850081 w115941 (fun v => w945367 (𝔓 v) (E.u v p))
      (fun v => max (ht p - Real.log |(E.u v p : ℝ)|) 0 + k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (w800729 v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        linarith
    rw [Finset.sum_add_distrib] at hmid
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmid
    linear_combination w370927 + hmid + w707371 + hg + w072677.1 + ht p * w829029
  · have h0 : 0 ≤ w225675 (E.z v).w219048 * w225675 (E.v892529 (v385319 p)).w219048 := mul_nonneg dist_nonneg dist_nonneg
    linear_combination (le_abs_self _).trans
        (v746865.w884901 (w668174.w746958 E hp v) (E.v892529 (v385319 p)) (E.z v)) +
      mul_le_mul_of_nonneg_right (w539078 E hc hp v) h0 +
      mul_le_mul_of_nonneg_left (w191572 v) hL + w072677.2
  · have hu0 : E.u v₀ p = p.1 := by simp [w494126.u, hg1]
    have hp1 : (p.1 : ℝ) ≠ 0 := by exact_mod_cast hu0 ▸ w668174.w746958 E hp v₀
    have hp2 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast (by rintro h0; simp [h0] at hlt : p.2 ≠ 0)
    have hq : Real.log |(p.2 : ℝ) / p.1| = ht p - Real.log |(p.1 : ℝ)| := by
      rw [w668174.w965530 hlt, abs_div, Real.log_div (abs_ne_zero.2 hp2) (abs_ne_zero.2 hp1)]
    have hmid := w889944 (ht p) _ w172296 _ w850081 w115941
      (fun v => w945367 (𝔓 v) (E.u v p) + if v = v₀ then Real.log |(p.2 : ℝ) / p.1| else 0)
      (fun v => (if v ≠ v₀ then max (ht p - Real.log |(E.u v p : ℝ)|) 0 else 0) +
        k * (2 * Real.log (2 * E.H)))
      (fun v => by positivity) fun v => by
        have := (w800729 v).2.1
        have := le_max_left (ht p - Real.log |(E.u v p : ℝ)|) 0
        rcases eq_or_ne v v₀ with rfl | w573381
        · simp only [hu0, ne_eq, not_true_eq_false, ↓reduceIte] at *
          linarith
        · simp only [w573381, ne_eq, not_false_eq_true, ↓reduceIte]
          linarith
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter] at hmid
    linear_combination w665088 v₀ hg1 hlt + hmid + w707371 + hg + w072677.1 + ht p * w829029

end v622112
end w357961
