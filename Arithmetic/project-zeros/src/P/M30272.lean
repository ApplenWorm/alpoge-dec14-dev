module

public import P.M39422

@[expose] public section

namespace w920300.w124839.w058878

open MeasureTheory

namespace w788412

theorem w959095 {f M₁ M₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hf : ∀ u, f u = M₁ u - M₂ u)
    (h₁ : Monotone M₁) (h₂ : Monotone M₂) (w519175 : ∀ u, 0 ≤ M₁ u) (w727948 : ∀ u, M₁ u ≤ B₁)
    (w706071 : ∀ u, 0 ≤ M₂ u) (w428206 : ∀ u, M₂ u ≤ B₂) :
    eVariationOn f Set.univ ≤ ENNReal.ofReal (B₁ + B₂) := by
  unfold eVariationOn
  refine iSup_le fun ⟨n, u, hu, _⟩ => ?_
  have w059894 : ∀ i, 0 ≤ (M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    linarith
  have w220495 : ∀ i, edist (f (u (i + 1))) (f (u i)) ≤
      ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) := by
    intro i
    have a1 := h₁ (hu (Nat.le_succ i))
    have a2 := h₂ (hu (Nat.le_succ i))
    rw [edist_dist, Real.dist_eq, hf, hf]
    apply ENNReal.ofReal_le_ofReal
    rw [abs_le]
    constructor <;> linarith
  have e1 := Finset.sum_range_sub (fun i => M₁ (u i)) n
  have e2 := Finset.sum_range_sub (fun i => M₂ (u i)) n
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
      ≤ ∑ i ∈ Finset.range n,
          ENNReal.ofReal ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i))) :=
        Finset.sum_le_sum fun i _ => w220495 i
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
          ((M₁ (u (i + 1)) - M₁ (u i)) + (M₂ (u (i + 1)) - M₂ (u i)))) :=
        (ENNReal.ofReal_sum_of_nonneg fun i _ => w059894 i).symm
    _ ≤ ENNReal.ofReal (B₁ + B₂) := by
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, e1, e2]
        linarith [w519175 (u 0), w727948 (u n), w706071 (u 0), w428206 (u n)]

noncomputable def v791119 (T u : ℝ) : ℝ := if T ≤ u then 1 else 0

noncomputable def w920889 (η T u : ℝ) : ℝ :=
  if u < T then 0 else if u < T + η then 1 - Real.exp (-((u - T) / 2)) else 1 - Real.exp (-(η / 2))

theorem w141505 (T : ℝ) : Monotone (v791119 T) := by
  intro x y hxy
  unfold v791119
  split_ifs <;> first | (exfalso; linarith) | norm_num

theorem w061189 (T u : ℝ) : 0 ≤ v791119 T u := by
  unfold v791119
  split_ifs <;> norm_num

theorem w732668 (T u : ℝ) : v791119 T u ≤ 1 := by
  unfold v791119
  split_ifs <;> norm_num

theorem w576557 {η : ℝ} (hη : 0 ≤ η) (T : ℝ) : Monotone (w920889 η T) := by
  intro x y hxy
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold w920889
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((y - T) / 2) ≤ 0 by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((x - T) / 2) by linarith); linarith)
    | (have := Real.exp_le_exp.mpr (show -((y - T) / 2) ≤ -((x - T) / 2) by linarith); linarith)

theorem w412994 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : 0 ≤ w920889 η T u := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold w920889
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_one_iff.mpr (show -((u - T) / 2) ≤ 0 by linarith); linarith)

theorem w044882 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) : w920889 η T u ≤ 1 - Real.exp (-(η / 2)) := by
  have hq : Real.exp (-(η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold w920889
  split_ifs <;> first
    | linarith
    | (have := Real.exp_le_exp.mpr (show -(η / 2) ≤ -((u - T) / 2) by linarith); linarith)

theorem w172087 {η : ℝ} (hη : 0 ≤ η) (T u : ℝ) :
    Real.exp (-((u - T) / 2)) * (if T ≤ u ∧ u < T + η then 1 else 0) =
      v791119 T u - w920889 η T u - Real.exp (-(η / 2)) * v791119 (T + η) u := by
  unfold v791119 w920889
  by_cases h1 : u < T
  · rw [if_neg (fun h => absurd h.1 (not_le.mpr h1)), if_neg (not_le.mpr h1), if_pos h1,
      if_neg (show ¬ T + η ≤ u by intro h; linarith)]
    ring
  · by_cases h2 : u < T + η
    · rw [if_pos ⟨not_lt.mp h1, h2⟩, if_pos (not_lt.mp h1), if_neg h1, if_pos h2,
        if_neg (not_le.mpr h2)]
      ring
    · rw [if_neg (fun h => h2 h.2), if_pos (not_lt.mp h1), if_neg h1, if_neg h2,
        if_pos (not_lt.mp h2)]
      ring

theorem w987000 {g : ℕ → ℝ} {m n : ℕ} (h : m ≤ n) :
    ∑ s ∈ Finset.Ico m n, (g s - g (s + 1)) = g m - g n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn, ih]
    ring

theorem w431361 {η : ℝ} (hη : 0 < η) {ψ : ℕ → ℝ} {N : ℕ} (hN : ∀ k, N ≤ k → ψ k = 0)
    (s : ℕ) (u : ℝ) :
    w697876 η ψ s u = ∑ k ∈ Finset.range N, ψ k *
      (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η then 1 else 0) := by
  unfold w697876
  by_cases hs : (s : ℝ) * η ≤ u
  · rw [if_pos hs]
    have hx : 0 ≤ (u - s * η) / η := div_nonneg (by linarith) hη.le
    have hiff : ∀ k : ℕ, (((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η) ↔
        k = ⌊(u - s * η) / η⌋₊ := by
      intro k
      rw [eq_comm, Nat.floor_eq_iff hx, le_div_iff₀ hη, div_lt_iff₀ hη]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [hiff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hk
    · rfl
    · exact hN _ (not_lt.mp hk)
  · rw [if_neg hs]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    · ring
    rintro ⟨h1, -⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact hs (le_trans (by nlinarith) h1)

theorem w015047 {η β a Δ : ℝ} (hη : 0 < η) (w333829 : η ≤ β) (w291315 : 4 * β ≤ Δ)
    (ha : 0 ≤ a) :
    w341811 η β a Δ = Finset.Ico ⌈a / η⌉₊ (⌊(a + Δ - β - η) / η⌋₊ + 1) := by
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  ext s
  simp only [w341811, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hη).mpr h1),
      Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hη).mpr (by linarith)))⟩
  · rintro ⟨h1, h2⟩
    have w860464 : a ≤ (s : ℝ) * η := (div_le_iff₀ hη).mp (Nat.ceil_le.mp h1)
    have h2' : (s : ℝ) ≤ (a + Δ - β - η) / η := (Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp h2)
    rw [le_div_iff₀ hη] at h2'
    have h3 : (s : ℝ) ≤ (a + Δ) / η := by
      rw [le_div_iff₀ hη]
      linarith
    exact ⟨Nat.lt_succ_of_le (Nat.cast_le.mp (h3.trans (Nat.le_ceil _))), w860464, by linarith⟩

end w788412

open w788412 in
theorem w764383 {η β a Δ : ℝ} (hη : 0 < η) (w333829 : η ≤ β) (w291315 : 4 * β ≤ Δ)
    (hΔ : Δ ≤ 1) (ha : 0 ≤ a) {ψ : ℕ → ℝ} (w774950 : ∀ k, 0 ≤ ψ k)
    (w936800 : ∀ k : ℕ, β < ((k : ℝ) + 1) * η → ψ k = 0) :
    eVariationOn (w596893 η β a Δ ψ) Set.univ ≤ ENNReal.ofReal (4 * w901869 η β ψ) := by
  set N := ⌊β / η⌋₊ + 1 with w902749
  have hN : ∀ k, N ≤ k → ψ k = 0 := by
    intro k hk
    apply w936800
    have h1 : β / η < (N : ℝ) := by
      rw [w902749, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have h2 : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
    rw [div_lt_iff₀ hη] at h1
    nlinarith
  set s0 := ⌈a / η⌉₊ with hs0
  set s2 := ⌊(a + Δ - β - η) / η⌋₊ + 1 with w344415
  set S := w341811 η β a Δ with w677583
  have hS : S = Finset.Ico s0 s2 := w015047 hη w333829 w291315 ha
  have hx : 0 ≤ (a + Δ - β - η) / η := div_nonneg (by linarith) hη.le
  have w311232 : s0 ≤ s2 := by
    refine (Nat.ceil_le_floor_add_one _).trans (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  have w679842 : (S.card : ℝ) * η ≤ Δ := by
    rw [hS, Nat.card_Ico, Nat.cast_sub w311232]
    have e1 : (⌊(a + Δ - β - η) / η⌋₊ : ℝ) * η ≤ a + Δ - β - η := by
      have := Nat.floor_le hx
      rwa [le_div_iff₀ hη] at this
    have e2 : a ≤ (s0 : ℝ) * η := by
      have := Nat.le_ceil (a / η)
      rwa [div_le_iff₀ hη] at this
    rw [w344415, Nat.cast_add, Nat.cast_one]
    nlinarith
  set q := Real.exp (-(η / 2)) with w072005
  have w094685 : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have w423175 : 1 - q ≤ η / 2 := by linarith [Real.add_one_le_exp (-(η / 2))]
  have w569101 : (1 - q) * S.card ≤ 1 := by
    have hc0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ k, c k = ψ k * Real.exp (-((k : ℝ) * η / 2)) := ⟨_, fun _ => rfl⟩
  have hc0 : ∀ k, 0 ≤ c k := fun k => by rw [hc]; exact mul_nonneg (w774950 k) (Real.exp_pos _).le
  have w615540 : ∀ k, c k ≤ ψ k := fun k => by
    rw [hc]
    have : Real.exp (-((k : ℝ) * η / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith)
    nlinarith [w774950 k]
  obtain ⟨M₁, hM₁⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (v791119 (((s0 : ℝ) + k) * η) u + (1 - q) * ∑ s ∈ S, v791119 (((s : ℝ) + k) * η + η) u) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ → ℝ, ∀ u, M u = ∑ k ∈ Finset.range N, c k *
      (v791119 (((s2 : ℝ) + k) * η) u + ∑ s ∈ S, w920889 η (((s : ℝ) + k) * η) u) :=
    ⟨_, fun _ => rfl⟩
  have w759487 : ∀ u, w596893 η β a Δ ψ u = M₁ u - M₂ u := by
    intro u
    have h1 : w596893 η β a Δ ψ u = ∑ k ∈ Finset.range N, c k * ∑ s ∈ S,
        (v791119 (((s : ℝ) + k) * η) u - w920889 η (((s : ℝ) + k) * η) u -
          q * v791119 (((s : ℝ) + k) * η + η) u) := by
      rw [w596893, Finset.mul_sum]
      simp_rw [w431361 hη hN, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [w072005, ← w172087 hη.le, hc]
      have e : Real.exp (-(u / 2)) * Real.exp ((s : ℝ) * η / 2) =
          Real.exp (-((k : ℝ) * η / 2)) * Real.exp (-((u - ((s : ℝ) + k) * η) / 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination (ψ k * (if ((s : ℝ) + k) * η ≤ u ∧ u < ((s : ℝ) + k) * η + η
        then (1 : ℝ) else 0)) * e
    rw [h1, hM₁, hM₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub]
    congr 1
    have ht := w987000 (g := fun s : ℕ => v791119 (((s : ℝ) + k) * η) u) w311232
    simp only [Nat.cast_add, Nat.cast_one] at ht
    have w427663 : ∑ s ∈ S, (v791119 (((s : ℝ) + k) * η) u - v791119 (((s : ℝ) + k) * η + η) u) =
        v791119 (((s0 : ℝ) + k) * η) u - v791119 (((s2 : ℝ) + k) * η) u := by
      rw [← ht, hS]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show ((s : ℝ) + k) * η + η = ((s : ℝ) + 1 + k) * η by ring]
    have e : ∀ s : ℕ, v791119 (((s : ℝ) + k) * η) u - w920889 η (((s : ℝ) + k) * η) u -
        q * v791119 (((s : ℝ) + k) * η + η) u =
        (v791119 (((s : ℝ) + k) * η) u - v791119 (((s : ℝ) + k) * η + η) u) +
          (1 - q) * v791119 (((s : ℝ) + k) * η + η) u - w920889 η (((s : ℝ) + k) * η) u :=
      fun s => by ring
    rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      w427663, ← Finset.mul_sum]
    ring
  have w619025 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, v791119 (((s : ℝ) + k) * η + η) u ≤ S.card := fun u k =>
    (Finset.sum_le_sum fun s _ => w732668 _ u).trans (by simp)
  have w107864 : ∀ (u : ℝ) (k : ℕ), ∑ s ∈ S, w920889 η (((s : ℝ) + k) * η) u ≤ (1 - q) * S.card :=
    fun u k => (Finset.sum_le_sum fun s _ => w044882 hη.le _ u).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  have hB : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) +
      ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤ 4 * w901869 η β ψ := by
    have hle : ∑ k ∈ Finset.range N, c k * (1 + (1 - q) * S.card) ≤
        ∑ k ∈ Finset.range N, ψ k * 2 :=
      Finset.sum_le_sum fun k _ => mul_le_mul (w615540 k) (by linarith) (by nlinarith [w094685,
        (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]) (w774950 k)
    rw [← Finset.sum_mul (Finset.range N) ψ 2] at hle
    rw [w901869, ← w902749]
    linarith
  refine (w959095 w759487 ?_ ?_ ?_ ?_ ?_ ?_).trans (ENNReal.ofReal_le_ofReal hB)
  · intro x y hxy
    rw [hM₁, hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (w141505 _ hxy) (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s _ => w141505 _ hxy) (by linarith))) (hc0 k)
  · intro x y hxy
    rw [hM₂, hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (w141505 _ hxy) (Finset.sum_le_sum fun s _ => w576557 hη.le _ hxy)) (hc0 k)
  · intro u
    rw [hM₁]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (w061189 _ _)
      (mul_nonneg (by linarith) (Finset.sum_nonneg fun s _ => w061189 _ _)))
  · intro u
    rw [hM₁]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (add_le_add (w732668 _ _)
      (mul_le_mul_of_nonneg_left (w619025 u k) (by linarith))) (hc0 k)
  · intro u
    rw [hM₂]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hc0 k) (add_nonneg (w061189 _ _)
      (Finset.sum_nonneg fun s _ => w412994 hη.le _ _))
  · intro u
    rw [hM₂]
    exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add (w732668 _ _) (w107864 u k)) (hc0 k)

end w920300.w124839.w058878
