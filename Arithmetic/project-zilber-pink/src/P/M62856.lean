module

public import P.M38292
public import P.M44795

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : w322504.{0} K} {hM : M.v296260 = 1} {L : w326873 M hM} {u : ℕ → w560912 L.S} {R D : ℝ}

theorem w624076 {S : Type*} [w694147 S] : w032032 (0 : w560912 S) 0 :=
  ⟨by simp [w560912.w767154], fun _ ha => by simp [w560912.w767154, not_le.2 ha]⟩

theorem w497068 (L : w326873 M hM) (s : K) : L.w649606 s 0 = 0 := by
  simpa only [zero_smul'] using L.w587058 s 0 0

theorem w530350 (L : w326873 M hM) : L.w991640 0 = 0 := by
  simpa only [zero_smul', ENNReal.coe_zero, zero_mul] using L.w094596 0 0

theorem w094593 (hR : 0 ≤ R)
    (hu : ∀ l, w032032 (u l) R ∧ L.w991640 (u l) ≠ ∞ ∧ (L.w991640 (u l)).toReal ≤ D) (k : ℕ) :
    w032032 (w502595 u k) (k * R) ∧ L.w991640 (w502595 u k) ≠ ∞ ∧
      (L.w991640 (w502595 u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [w502595, w530350] using w624076
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    have le : (k : ℝ) * R ≤ (k + 1 : ℕ) * R := by gcongr; simp
    have sum := w979470 (ih.1.mono le)
      (r.mono (show R ≤ (k + 1 : ℕ) * R by push_cast; nlinarith)) ih.2.1 f
    simp only [w502595]
    refine ⟨by simpa [add_mul] using ih.1.box r, sum.1, ?_⟩
    push_cast; linarith [sum.2, ih.2.2]

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem w027446 (hν : v234420 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, w032032 (u l) R ∧ L.w991640 (u l) ≠ ∞ ∧ (L.w991640 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    w369695 (fun i => dist (L.w649606 (ν i) (w502595 u k)) (w502595 (fun l => L.w649606 (ν i) (u l)) k)) ≤
      k * ε := by
  induction k with
  | zero => simp [w502595, w497068, w332280]
  | succ k ih =>
    obtain ⟨r, f, d⟩ := hu k
    obtain ⟨r', f', d'⟩ := w094593 hR hu k
    have hN : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans d
    have s : (L.w991640 (w502595 u k)).toReal + (L.w991640 (u k)).toReal ≤ N * D := by nlinarith
    have one := w778932 (R := N * R) hν (by positivity) (r'.mono (by nlinarith))
      (r.mono (by nlinarith)) f' f hε₀ <| by
        nlinarith [mul_le_mul_of_nonneg_left s (by positivity : (0 : ℝ) ≤ 4 * π * N * R)]
    refine (w977491 le_rfl (fun _ => dist_nonneg) fun i => ?_).trans
      ((add_le_add (ih (by omega)) (add_le_add le_rfl one)).trans (by push_cast; linarith))
    have := w933315 (L.w649606 (ν i) (w502595 u k)) (L.w649606 (ν i) (u k))
      (w502595 (fun l => L.w649606 (ν i) (u l)) k) (L.w649606 (ν i) (u k))
    rw [dist_self, add_zero] at this
    simp only [w502595]
    linarith [dist_triangle (L.w649606 (ν i) (w502595 u k ⊞₂ u k))
      (L.w649606 (ν i) (w502595 u k) ⊞₂ L.w649606 (ν i) (u k))
      (w502595 (fun l => L.w649606 (ν i) (u l)) k ⊞₂ L.w649606 (ν i) (u k))]

theorem w903012 (hν : v234420 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, w032032 (u l) R ∧ L.w991640 (u l) ≠ ∞ ∧ (L.w991640 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N)
    (hε₀ : 0 ≤ ε) (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) :
    L.w991640 (w114542 u N) ≠ ∞ ∧ (L.w991640 (w114542 u N)).toReal ≤ D ∧
    w369695 (fun i => dist (L.w649606 (ν i) (w114542 u N)) (w114542 (fun l => L.w649606 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, f, d⟩ := w094593 hR hu N
  have w517237 := w027446 hν hπ hR hu hε₀ hε le_rfl
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [w114542, w326873.w587058, w326873.w094596, w889043, w758403 (NNReal.coe_nonneg _)]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top f, ?_, ?_⟩
  · rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast,
      inv_mul_le_iff₀ pos]
  · rwa [NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]

end Sums

variable {W : w058570 K}

theorem w677320 (L : w326873 W.M W.mass) (g : w328301) : ∃ Ψ : w560912 L.S → w560912 L.S,
    (∀ ζ s, L.w649606 s (Ψ ζ) = g • L.w649606 s ζ) ∧ (∀ ζ, L.w991640 (Ψ ζ) ≤ L.w991640 ζ) ∧
    (∀ ζ R, w032032 ζ R → w032032 (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : w560912 L.S),
      0 ≤ ϑ → L.v210510 ν ϑ z ζ → L.v210510 ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, ev, dg, range, min⟩ := L.w577225 (W.act.hom g) (W.act.hom g⁻¹) (W.w610832 g)
    (W.w610832 g⁻¹) fun A => by rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, ev, dg, range, min⟩

variable [W.IsDense] {Γ Δ : Type} {E : w131897 → Γ} {Z : w131897 → Δ}

omit [Infinite K] in
theorem w486212 {w847231 : ℕ → w131897 → Γ} {g : ℕ → w328301} (h : w353212 Z w847231 g) (hi : Indep (w847231 0) Z)
    {x z : W.M.F} (hN : w521195 x) (hx : v050344 (w847231 0) x) (hz : v050344 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (w114542 (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ w225675 (x ⊞₂ z) ^ 2 / N := by
  have fix : v050344 (v908891 Z (w847231 0)) (x ⊞₂ z) := w005887 (hx.mono fun _ _ e => congrArg Prod.snd e)
      (hz.mono fun _ _ e => congrArg Prod.fst e)
  have w305471 := (w616886 h fix).1 N hN₀
  rwa [w106827 hi (fun _ _ e => e) hN hx hz, w606451 hz] at w305471

theorem v746011 [Fintype Γ] (L : w326873 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x w972207 z : ι → W.M.F} {ξ : w560912 L.S} (hν : v234420 ν π) (hπ : 0 ≤ π)
    (w370961 : 0 ≤ ϑ) (hR : 0 ≤ R) (hE : w369767 E) (hi : Indep E Z)
    (hx : ∀ i, w521195 (x i) ∧ v050344 E (x i) ∧ dist (w972207 i) (x i) ≤ τ) (hz : ∀ i, v050344 Z (z i))
    (hA : ∀ i, w225675 (w972207 i ⊞₂ z i) ≤ A) (h : L.v210510 ν ϑ (fun i => w972207 i ⊞₂ z i) ξ) (hξ : w032032 ξ R)
    {N : ℕ} (hN : 0 < N) (w546330 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.w991640 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.w991640 ζ ≠ ∞ ∧
      L.w707904 ν ϑ z ζ ≤ L.w707904 ν ϑ (fun i => w972207 i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨w847231, g, rfl, w483730⟩ := v654149 hE hi
  choose Ψ ev dg range _ using fun l => w677320 L (g l)
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  obtain ⟨fin, deg, fib⟩ := w903012 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  simp only [ev, dist_comm (L.w649606 _ _)] at fib
  refine ⟨_, fin, ?_⟩
  have w938749 : w938749 L ν z (w114542 (fun l => Ψ l ξ) N) ≤
      w938749 L ν (fun i => w972207 i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (w977491 (by positivity) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add le_rfl (add_le_add le_rfl fib))
    obtain ⟨n, f, d⟩ := hx i
    have move : dist (x i ⊞₂ z i) (w972207 i ⊞₂ z i) ≤ τ := by
      simpa [dist_comm] using (w933315 (x i) (z i) (w972207 i) (z i)).trans
          (by simpa [dist_comm] using d)
    have w427422 := w486212 w483730 hi n f (hz i) hN
    have w847700 : w225675 (x i ⊞₂ z i) ≤ A + τ := by
      linarith [w881970 (x i ⊞₂ z i) (w972207 i ⊞₂ z i), hA i]
    have first : dist (w114542 (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := (abs_le_of_sq_le_sq'
      (w427422.trans <| (div_le_div_of_nonneg_right (pow_le_pow_left₀ (w603083 _) w847700 2)
        (Nat.cast_nonneg N)).trans hκ) w546330).2
    have second := w178317 (fun l => g l • (x i ⊞₂ z i)) (fun l => g l • L.w649606 (ν i) ξ) N
      (δ := τ + dist (w972207 i ⊞₂ z i) (L.w649606 (ν i) ξ)) (by positivity) fun l _ => by
        rw [_root_.dist_smul]; linarith [dist_triangle (x i ⊞₂ z i) (w972207 i ⊞₂ z i) (L.w649606 (ν i) ξ)]
    rw [dist_comm] at first
    linarith [dist_triangle4 (z i) (w114542 (fun l => g l • (x i ⊞₂ z i)) N)
      (w114542 (fun l => g l • L.w649606 (ν i) ξ) N) (L.w649606 (ν i) (w114542 (fun l => Ψ l ξ) N))]
  have G := (v485862 h w370961 hA).1
  rw [w138128, w138128]
  nlinarith [pow_le_pow_left₀ (w555682 _) w938749 2, mul_le_mul_of_nonneg_left deg w370961,
    mul_le_mul_of_nonneg_right G (by positivity : 0 ≤ τ + κ + ε)]
end w357961.w080701.w565168
