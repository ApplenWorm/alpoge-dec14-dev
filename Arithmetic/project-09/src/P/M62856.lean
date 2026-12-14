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
  ⟨w560912.w747297 neg_zero.le, fun _ ha => w560912.w185575 ha⟩

theorem w497068 (L : w326873 M hM) (s : K) : L.w649606 s 0 = 0 := by simpa using L.w587058 s 0 0

theorem w530350 (L : w326873 M hM) : L.w991640 0 = 0 := by simpa using L.w094596 0 0

theorem w094593 (hR : 0 ≤ R) (hu : ∀ l, w032032 (u l) R ∧ L.w991640 (u l) ≠ ∞ ∧ (L.w991640 (u l)).toReal ≤ D) (k : ℕ) :
    w032032 (w502595 u k) (k * R) ∧ L.w991640 (w502595 u k) ≠ ∞ ∧ (L.w991640 (w502595 u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [w502595, w530350] using w624076
  | succ k ih =>
    have w942730 : 0 ≤ k * R := by positivity
    have dg := w979470 (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [w502595, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem w027446 (hν : v234420 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, w032032 (u l) R ∧ L.w991640 (u l) ≠ ∞ ∧ (L.w991640 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    w369695 (fun i => dist (L.w649606 (ν i) (w502595 u k)) (w502595 (fun l => L.w649606 (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [w502595, w497068, w369695]
  | succ k ih =>
    have w844260 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := w094593 hR hu k
    have step := w778932 (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.w991640 (w502595 u k)).toReal + (L.w991640 (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((w713443 (fun _ => dist_nonneg) fun i => ?_).trans (w287493 _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.w649606 (ν i) (w502595 u k) ⊞₂ L.w649606 (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [w502595] using w933315 (L.w649606 (ν i) (w502595 u k)) (L.w649606 (ν i) (u k))
      (w502595 (fun l => L.w649606 (ν i) (u l)) k) (L.w649606 (ν i) (u k))

theorem w903012 (hν : v234420 ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, w032032 (u l) R ∧ L.w991640 (u l) ≠ ∞ ∧ (L.w991640 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.w991640 (w114542 u N) ≠ ∞ ∧ (L.w991640 (w114542 u N)).toReal ≤ D ∧
    w369695 (fun i => dist (L.w649606 (ν i) (w114542 u N)) (w114542 (fun l => L.w649606 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := w094593 hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [w114542, L.w094596, L.w587058, w903466.v039638, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [w758403 (by positivity), inv_mul_le_iff₀ hN']
  exact w027446 hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : w058570 K}

theorem w677320 (L : w326873 W.M W.mass) (g : w328301) : ∃ Ψ : w560912 L.S → w560912 L.S,
    (∀ ζ s, L.w649606 s (Ψ ζ) = g • L.w649606 s ζ) ∧ (∀ ζ, L.w991640 (Ψ ζ) ≤ L.w991640 ζ) ∧ (∀ ζ R, w032032 ζ R → w032032 (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : w560912 L.S), 0 ≤ ϑ →
      L.v210510 ν ϑ z ζ → L.v210510 ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.w577225 (W.act.hom g) (W.act.hom g⁻¹) (W.w610832 g) (W.w610832 g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : w131897 → Γ} {Z : w131897 → Δ}

omit [Infinite K] in
theorem w486212 {w847231 : ℕ → w131897 → Γ} {g : ℕ → w328301} (h : w353212 Z w847231 g) (hi : Indep (w847231 0) Z) {x z : W.M.F}
    (hN : w521195 x) (hx : v050344 (w847231 0) x) (hz : v050344 Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (w114542 (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ w225675 (x ⊞₂ z) ^ 2 / N := by
  have fix : v050344 (v908891 Z (w847231 0)) (x ⊞₂ z) :=
    w005887 (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (w616886 h fix).1 N hN₀
  rwa [w106827 hi (fun _ _ e => e) hN hx hz, w606451 hz] at mean

theorem v746011 [Fintype Γ] (L : w326873 W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x w972207 z : ι → W.M.F} {ξ : w560912 L.S} (hν : v234420 ν π) (hπ : 0 ≤ π) (w370961 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : w369767 E) (hi : Indep E Z) (hx : ∀ i, w521195 (x i) ∧ v050344 E (x i) ∧ dist (w972207 i) (x i) ≤ τ) (hz : ∀ i, v050344 Z (z i))
    (hA : ∀ i, w225675 (w972207 i ⊞₂ z i) ≤ A) (h : L.v210510 ν ϑ (fun i => w972207 i ⊞₂ z i) ξ) (hξ : w032032 ξ R) {N : ℕ}
    (hN : 0 < N) (w546330 : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.w991640 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.w991640 ζ ≠ ∞ ∧
      L.w707904 ν ϑ z ζ ≤ L.w707904 ν ϑ (fun i => w972207 i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨w847231, g, rfl, w483730⟩ := v654149 hE hi
  choose Ψ ev dg range _ using fun l => w677320 L (g l)
  obtain ⟨fin, w416448, fib⟩ := w903012 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have w454467 : ∀ i, dist (x i ⊞₂ z i) (w972207 i ⊞₂ z i) ≤ τ := fun i =>
    (w933315 _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have w881442 : w938749 L ν z (w114542 (fun l => Ψ l ξ) N) ≤ w938749 L ν (fun i => w972207 i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (w977491 (add_nonneg hτ w546330) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : w225675 (x i ⊞₂ z i) ≤ A + τ := by linarith [w881970 (x i ⊞₂ z i) (w972207 i ⊞₂ z i), w454467 i, hA i]
    have w351979 : dist (w114542 (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((w486212 w483730 hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) w546330).2
      gcongr
      exact w603083 _
    have w084097 : dist (w114542 (fun l => g l • (x i ⊞₂ z i)) N) (w114542 (fun l => L.w649606 (ν i) (Ψ l ξ)) N) ≤
        τ + dist (w972207 i ⊞₂ z i) (L.w649606 (ν i) ξ) := w178317 _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (w972207 i ⊞₂ z i) (L.w649606 (ν i) ξ), w454467 i]
    beta_reduce
    linarith [dist_triangle4_left (w114542 (fun l => g l • (x i ⊞₂ z i)) N) (w114542 (fun l => L.w649606 (ν i) (Ψ l ξ)) N) (z i)
      (L.w649606 (ν i) (w114542 (fun l => Ψ l ξ) N)), dist_comm (L.w649606 (ν i) (w114542 (fun l => Ψ l ξ) N))
      (w114542 (fun l => L.w649606 (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (w555682 _) w881442 2
  have cross := mul_le_mul_of_nonneg_right (v485862 h w370961 hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have w356377 := mul_le_mul_of_nonneg_left w416448 w370961
  rw [w138128, w138128]
  linarith

end w357961.w080701.w565168
