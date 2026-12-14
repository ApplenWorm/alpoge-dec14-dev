module

public import P.M44465
public import P.M96269

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865 w903466

variable {A : v746865} {k : ℕ} (E : w494126 A k) {p : ℤ × ℤ}

theorem w811495 (hc : IsCoprime p.1 p.2) (hp : E.w932892 (v385319 p)) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      (∀ ℓ ∈ 𝔓 v, ((ℓ : ℕ) : ℤ) ∣ E.u v p) ∧
      Real.log |(E.u v p : ℝ)| - k * (2 * Real.log (2 * E.H)) ≤ w945367 (𝔓 v) (E.u v p) ∧
      ∀ y z, ∑ ℓ ∈ 𝔓 v, A.w087282 ℓ (E.u v p) y z ≤
        A.w464261 (E.u v p) y z + k * (2 * Real.log (2 * E.H)) * (w225675 z.w219048 * w225675 y.w219048) := by
  obtain ⟨𝔓, 𝔔, hd, h⟩ := w668174.w495577 (u := fun v => E.u v p)
    (fun v => w668174.w746958 E hp v) (mul_nonneg (by norm_num) (w598265 E.H))
    (w724149 E hc)
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨hPQ, hiff, hQ⟩ := h v
  have hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ E.u v p → ℓ ∈ 𝔓 v ∪ 𝔔 v :=
    fun ℓ hl => Finset.mem_union.mpr ((hiff ℓ).mp hl)
  have hu := w668174.w746958 E hp v
  refine ⟨fun ℓ hl => (hiff ℓ).mpr (Or.inl hl), ?_, fun y z => ?_⟩
  · have := w668174.w534353 hs
    rw [Finset.sum_union hPQ] at this
    unfold w945367
    linarith
  · rw [v746865.w119051 hu y z _ hs, Finset.sum_union hPQ]
    have hQ' : -∑ ℓ ∈ 𝔔 v, A.w087282 ℓ (E.u v p) y z ≤
        (∑ ℓ ∈ 𝔔 v, padicValInt ℓ (E.u v p) * Real.log ℓ) * (w225675 z.w219048 * w225675 y.w219048) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro ℓ _
      have h1 := w668174.w029468 ℓ (E.u v p) y z
      have h2 := neg_le_abs (A.w087282 ℓ (E.u v p) y z)
      linarith
    have hnn : 0 ≤ w225675 z.w219048 * w225675 y.w219048 := mul_nonneg dist_nonneg dist_nonneg
    have := mul_le_mul_of_nonneg_right hQ hnn
    linarith

theorem w343390 {R : ℕ} (hR : ∀ v, E.R v = R) : E.w492462 = k * R := by
  simp [w904492.v999155.w492462, hR]

theorem w889944 (hp : E.w932892 (v385319 p)) {R : ℕ} (hR : ∀ v, E.R v = R) (t : ℝ) {ln δ : Fin k → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * w225675 (E.v892529 (v385319 p)).w219048 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (w225675 (E.v892529 (v385319 p)) ^ 2 - E.w492462 ^ 2) +
      (E.w492462 + (E.v892529 (v385319 p)).v463997) * ∑ v, (E.R v - (E.z v).v463997) * ln v := by
  have w829029 := w560912.w643623 ((w322504.w948958 (M := A.M)).trans A.mass) (E.v892529 (v385319 p))
  have w850081 := w668174.w818702 E hp
  have w181890 : (E.w492462 : ℝ) = k * R := by exact_mod_cast w343390 E hR
  have w766740 : (E.w492462 : ℝ) = ∑ v, (E.R v : ℝ) := by simp [w904492.v999155.w492462]
  have ha : ∀ v, 0 ≤ (E.R v : ℝ) - (E.z v).v463997 ∧ (E.R v : ℝ) - (E.z v).v463997 ≤ 2 * R := by
    intro v
    have := w668174.w491130 (E.int v)
    rw [abs_le, hR v] at this
    obtain ⟨h1, h2⟩ := this
    rw [hR v]
    constructor <;> linarith
  have hb : 0 ≤ (E.w492462 : ℝ) + (E.v892529 (v385319 p)).v463997 ∧ (E.w492462 : ℝ) + (E.v892529 (v385319 p)).v463997 ≤ 2 * E.w492462 := by
    have := w668174.w491130 (w668174.w093978 E hp)
    rw [abs_le] at this
    obtain ⟨h1, h2⟩ := this
    constructor <;> linarith
  have hsa : ∑ v, ((E.R v : ℝ) - (E.z v).v463997) = E.w492462 - (E.v892529 (v385319 p)).v463997 := by
    rw [Finset.sum_sub_distrib, w850081, w766740]
  have hX : ∑ v, ((E.R v : ℝ) - (E.z v).v463997) * (t - δ v) ≤ ∑ v, ((E.R v : ℝ) - (E.z v).v463997) * ln v :=
    Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h v) (ha v).1
  have hX' : ∑ v, ((E.R v : ℝ) - (E.z v).v463997) * (t - δ v) =
      t * (E.w492462 - (E.v892529 (v385319 p)).v463997) - ∑ v, ((E.R v : ℝ) - (E.z v).v463997) * δ v := by
    rw [← hsa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hX'] at hX
  have w597482 : 0 ≤ ∑ v, ((E.R v : ℝ) - (E.z v).v463997) * δ v :=
    Finset.sum_nonneg fun v _ => mul_nonneg (ha v).1 (hδ v)
  have hY : ∑ v, ((E.R v : ℝ) - (E.z v).v463997) * δ v ≤ 2 * R * ∑ v, δ v := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (ha v).2 (hδ v)
  have e1 := mul_le_mul_of_nonneg_left hX hb.1
  have e2 := mul_le_mul hb.2 hY w597482 (by positivity)
  have w694113 : (2 * (E.w492462 : ℝ)) * (2 * R * ∑ v, δ v) = 4 * k * R ^ 2 * ∑ v, δ v := by rw [w181890]; ring
  rw [w829029]
  nlinarith

end w883580.v602443
