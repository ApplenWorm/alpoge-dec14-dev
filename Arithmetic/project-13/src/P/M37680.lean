import P.M63122
import P.M79913
import P.M13400
import P.M52947
import P.M73340

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w220247
variable {A : v166225} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem w149314 (C : A.w569116 k R H N z) (u : ℕ) (v : Fin k) :
    w237942.w615795 C.E v ((u : ℤ), 1) = u - N v := by
  simp [w237942.w615795, C.w858857 v, w353126.v272779, sub_eq_add_neg]

theorem w847700 {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) : w225675 y ≤ R :=
  (w438137.2 hy).w694196.w847700 R.cast_nonneg A.v296260.le

theorem w257955 {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) : w225675 y.w219048 ≤ R :=
  (w560912.w257955 (L := A.M.Sub Unit) A.v296260 y).trans (w847700 hy)

theorem w491130 {y : A.M.F} {R : ℕ} (hy : w904492.w327685 y R) : |y.v463997| ≤ R :=
  (w560912.w446041 (L := A.M.Sub Unit) A.v296260 y).trans (w847700 hy)

theorem w782071 (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.v132842 ℓ).b y ((A.v132842 ℓ).v885041 ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (w225675 x.w219048 * w225675 y.w219048) := by
  have h := (A.v132842 ℓ).w459121 y ((A.v132842 ℓ).v885041 ((m : ℝ≥0) • x))
  rw [w877358.w128974, w560912.w500733, w889675, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.v132842 ℓ).b y ((A.v132842 ℓ).v885041 ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (w225675 y.w219048 * (m * w225675 x.w219048)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (w225675 x.w219048 * w225675 y.w219048) := by ring

theorem w889944 {E : A.B.w494126 k} {q : A.F × A.F} (hp : E.w932892 q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * w225675 (E.v892529 q).w219048 ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (w225675 (E.v892529 q) ^ 2 - E.w492462 ^ 2) +
      (E.w492462 + (E.v892529 q).v463997) * ∑ v, (E.R v - (E.z v).v463997) * ln v := by
  have w492462 : (E.w492462 : ℝ) = k * R := by simp [w904492.v999155.w492462, hR]
  have w833458 : w904492.w327685 (E.v892529 q) E.w492462 := E.w775319 hp ▸ E.w093978 hp.1
  have w850081 : (E.v892529 q).v463997 = ∑ v, (E.z v).v463997 := E.w775319 hp ▸ E.w818702 hp.1
  have inner : t * (E.w492462 - (E.v892529 q).v463997) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).v463997) * ln v := by
    rw [w850081, w904492.v999155.w492462, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (w491130 (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (w491130 w833458)
  have w542889 := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [w560912.w643623 (show v296260 (A.M.Sub Unit) = 1 from A.v296260)]
  rw [w492462] at w542889 range ⊢
  linarith

theorem w495577 (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    w668174.w495577 hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨w821279, mem, w456622⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← w668174.w534353 all, Finset.sum_union w821279]
  linarith

theorem w607482 {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (w274705 : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have w837062 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 w274705).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem w387716 {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem w711638 {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end w220247

open w220247 in
theorem w907180 (w462405 : w237942.w443116) (w123472 : w237942.w897541) : w261128 := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.v129527) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.v129527 => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have w167635 : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.v129527) : A.F), 1) := by simp [p]
  have hp : E.w932892 ((p.1 : A.F), (p.2 : A.F)) := w167635 ▸ w514021.w098432.v187697 C hs
  have w423081 : C.v892529 u = E.v892529 ((p.1 : A.F), (p.2 : A.F)) := by rw [w167635]; rfl
  have w181890 : (E.w492462 : ℝ) = k * R := by simp [E, w904492.v999155.w492462, C.range]
  have w833458 : w904492.w327685 (E.v892529 ((p.1 : A.F), (p.2 : A.F))) E.w492462 := E.w775319 hp ▸ E.w093978 hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.w285291 (C.w501155 v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have w032394 : 0 ≤ w023137 2000 k R H := by unfold w023137; positivity
  have w471273 : w023137 2000 k R H ≤ (k + 1) * w023137 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) w032394]
  have hny := w257955 w833458
  have w083915 := w603083 (E.v892529 ((p.1 : A.F), (p.2 : A.F))).w219048
  rw [w423081]
  rcases Nat.eq_zero_or_pos E.w492462 with h0 | hR1
  · have hD := w237942.w514045 A _ E.w492462 (w423081 ▸ w514021.w098432.fin C hs) w833458
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : w225675 (E.v892529 ((p.1 : A.F), (p.2 : A.F))).w219048 = 0 := le_antisymm hny w083915
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.w492462 = 0 := by simp [E, w904492.v999155.w492462, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← w181890]; exact_mod_cast hR1
  have hnz : ∀ v, w225675 (E.z v).w219048 ≤ R := fun v => (w257955 (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := w495577 (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have w733006 : ∀ v, w237942.w615795 E v p = u - N v := w149314 C u
  have main := w462405 A E p 𝔓 isCoprime_one_right hp hd
  have sec := w123472 A E (2 * E.w492462) (by omega) hR1
  simp only [w733006] at main
  rw [w711638 hu] at main
  set y := E.v892529 ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := w889944 hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := w387716 hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have w607123 : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.v132842 ℓ).b y ((A.v132842 ℓ).v885041 ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (w225675 y.w219048 * ∑ v, w225675 (E.z v).w219048) + L * (w225675 y.w219048 * ∑ v, w225675 (E.z v).w219048) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.v132842 ℓ).b y ((A.v132842 ℓ).v885041 ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (w225675 (E.z v).w219048 * w225675 y.w219048) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => w782071 ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (w603083 _) w083915)
      exact (w668174.w959417 _ _).trans (w607482 hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, w225675 (E.z v).w219048 ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => w225675 (E.z v).w219048) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, w225675 (E.z v).w219048 := Finset.sum_nonneg fun v _ => w603083 _
  have prod : L * (w225675 y.w219048 * ∑ v, w225675 (E.z v).w219048) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq w181890) hS hS0 (by positivity)) hL
  have w725312 : Real.log (2 * E.H * E.w492462) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.w634693, w181890, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have w423802 : Real.log (2 * (E.w492462 : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [w181890, mul_assoc]
  rw [w423802, w181890] at main
  rw [w181890] at mid sec w725312
  simp only [← hy] at mid
  have w501155 : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.w501155]
  have w515386 : ∀ v, w225675 (E.z v).w219048 = w225675 (z v).w219048 := fun v => by rw [C.w501155]
  simp only [Finset.sum_neg_distrib, w501155] at sec
  simp only [w515386] at w607123 prod hS0 ⊢
  have w778835 : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have w277312 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have w965977 := mul_le_mul_of_nonneg_right w725312 (sq_nonneg ((k : ℝ) * R))
  have w760858 : w023137 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold w023137; ring
  have w433055 : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end w439130.w906888.v602443
