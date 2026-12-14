module
public import P.M15198
public import P.M48670
public import P.M06503
public import P.M95445
public import P.M94695
public import P.M69479
public import P.M25981
public import P.M27083
public import P.M65488

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
variable [w439130.v113175.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ} (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.w439130.v113175.w443008
    [w439130.v113175.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ), j < n → ∀ (B : w852595 s n C₀ j) (G y : A.M.F)
    (R D D' ε ε' ς e : ℝ), v010282 d 𝒮 B G ε' D' → v750023 d 𝒮 B y R D ε → w492574 B y G ς e →
    w953472 (ε + ε' + ς) fun p => ∃ yo, w681938 (𝒮 p).T j (ε * s.lam) yo ∧
      w949109 (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.v115716 n C₀ (ex n j)) yo ∧
      dist (A.w420401 p.1 y) ((𝒮 p).v133105 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [w439130.v113175.w803629,
    w439130.v113175.w348425 n h₀] with s hs hat 𝒮 j hj B G y R D D' ε ε' ς e hG hy move
  refine ((hy.shadow.v873474 hG.lift).v873474 move).mono le_rfl ?_
  rintro p ⟨⟨⟨yo, sh, -, w305471⟩, lift⟩, move⟩
  obtain ⟨E, hE⟩ := hat _ B.w369714 (w503898 n j) p
  have weight := mul_le_mul_of_nonneg_right hs.w521046 (dist_nonneg.trans (lift E hE))
  exact ⟨yo, sh, (w628469 (𝒮 p) (s.w361384 n C₀ _) (s.w361384 n C₀ _) B hj.le sh.eqv w305471 lift move).mono
    (by linarith), w305471⟩
include hA
theorem _root_.w439130.v113175.iterate (b : ℕ) (hb : 0 < b)
    [w439130.v113175.w488775 (n : ℝ)] [w439130.v113175.w488775 (C₀ : ℝ)] [w439130.v113175.w488775 (C : ℝ)] (w191378 : 9 * b + 18 ≤ w439130.v113175.v080436.al) : ∃ a : ℕ, a = 12 * b + 21 ∧ (∀ c : ℕ, 2 * c + 900 ≤ w439130.v113175.v080436.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (∀ᶠ s : Sc in w439130.v113175.v620471, ∀ (𝒮 : w889322 A n C₀ s) (j : ℕ),
    j < n → ∀ (B : w852595 s n C₀ j) (G : A.M.F), v010282 d 𝒮 B G (s.w485201 a) (s.lam ^ c) →
    ∃ y, v750023 d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.w485201 b) ∧ w492574 B y G (s.w485201 b) (3 * (s.w485201 b * s.lam) + 1))) := by
  obtain ⟨a₁, w382823, w313712⟩ := w439130.v113175.v122109 (n := n) hA h₀ (b + (2 * b + 3)) (w439130.v113175.v836415 (by intro _ _; omega))
  obtain ⟨a₂, w104022, w424931⟩ := w439130.v113175.w744846 (n := n) hA h₀ (b + (2 * b + 3)) (w439130.v113175.v836415 (by intro _ _; omega))
  refine ⟨a₁ + a₂, by omega, fun c w297025 => ?_⟩
  obtain ⟨C₁, w052863, w313712⟩ := w313712 c (w439130.v113175.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w985332, w424931⟩ := w424931 c (w439130.v113175.v836415 (by intro _ _; omega))
  refine ⟨C₁ + C₂ + 2, by omega, ?_⟩
  filter_upwards [w439130.v113175.w803629,
    w313712,
    w424931,
    w439130.v113175.w861565 1 (2 * b + 3) (w439130.v113175.w056155 (by norm_num)) (w439130.v113175.v836415 (by intro _ _; omega)),
    w439130.v113175.w687751 1 (C₁ + C₂ + 2) (w439130.v113175.w056155 (by norm_num)) (w439130.v113175.v836415 (by intro _ _; omega))]
    with s hs w313712 w424931 w605702 w513829 𝒮 j hj B G hG
  clear w191378 w297025 w382823 w104022 w052863 w985332
  set ε := s.w485201 (b + (2 * b + 3)) with hε
  have hl := hs.w885716
  have ht := hs.t
  have hε0 : 0 < ε := hs.w317451 _
  set M := ⌊2 * s.t ^ (2 * b + 2)⌋₊ + 1 with hM
  have w462571 : 1 ≤ s.t ^ (2 * b + 2) := one_le_pow₀ (by linarith)
  have w440388 : 2 * s.t ^ (2 * b + 2) < M := by rw [hM]; push_cast; exact Nat.lt_floor_add_one _
  have w219237 : (M : ℝ) ≤ s.t ^ (2 * b + 3) := by
    have := Nat.floor_le (a := 2 * s.t ^ (2 * b + 2)) (by linarith)
    rw [hM, pow_succ s.t (2 * b + 2)]
    push_cast
    nlinarith
  have w483221 : ∀ i < M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₁ + i * s.lam ^ C₂ ≤ s.lam ^ (C₁ + C₂ + 2) ∧ (i + 1) * ε ≤ s.w485201 b := by
    intro i hi
    have hi₁ : (i : ℝ) + 1 ≤ s.t ^ (2 * b + 3) := le_trans (by exact_mod_cast hi) w219237
    have hi₂ : (i : ℝ) ≤ s.lam := by linarith
    refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hi₁ hε0.le).trans_eq (hs.w318629 _ _)⟩
    · have h₁ : (i : ℝ) * (4 * s.lam * s.t) ≤ s.lam * (4 * s.lam * s.t) := by gcongr
      have h₂ : s.lam ^ 2 * (100 * s.t) ≤ s.lam ^ 2 * s.lam := by gcongr; nlinarith [hs.lam]
      linarith [hs.w165315 (show 2 < 3 by omega), hs.v523752 3]
    · have h₁ : (i : ℝ) * s.lam ^ C₂ ≤ s.lam ^ (C₂ + 1) := by rw [pow_succ']; gcongr
      linarith [hs.w720961 (show C₁ < C₁ + C₂ + 2 by omega)    (show C₂ + 1 < C₁ + C₂ + 2 by omega)]
  have sq : s.w485201 b ^ 2 = s.w485201 (2 * b) := by rw [Sc.w485201, Sc.w485201, ← pow_mul, mul_comm]
  refine (w767399 (M := M) (N := fun y => w225675 y ^ 2) (N₀ := (s.t * s.lam) ^ 2)
    (κ := s.w485201 (2 * b) * s.lam ^ 2 / 2)
    (St := fun i y => v750023 d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t)) (s.lam ^ C₁ + i * s.lam ^ C₂) ((i + 1) * ε))
    (w767388 := fun y => w492574 B y G (s.w485201 b) (3 * (s.w485201 b * s.lam) + 1))
    (by have := hs.w317451 (2 * b); positivity) (fun _ => sq_nonneg _) ?_ ?_ ?_).elim
    fun i ⟨hi, y, hy, move⟩ => ⟨y, w786642 hs hy (w483221 i hi).1 (w483221 i hi).2.1 (w483221 i hi).2.2, move⟩
  · have h₁ : s.t ^ (2 * b + 2) * s.w485201 (2 * b) = s.t ^ 2 := by
      have := hs.w318629 (2 * b) 0
      rw [zero_add, Sc.w485201, Sc.w485201, pow_zero] at this
      rw [pow_add, mul_right_comm, Sc.w485201, this, one_mul]
    have h₂ := mul_lt_mul_of_pos_right w440388 (half_pos (mul_pos (hs.w317451 (2 * b)) (pow_pos hl 2)))
    refine lt_of_eq_of_lt ?_ h₂
    rw [mul_pow, ← h₁]
    ring
  · obtain ⟨y, hy, w254702⟩ := w313712 𝒮 j hj B G (w907474 hG (hs.w841343 (by omega)))
    exact ⟨y, by simpa using hy, pow_le_pow_left₀ (w603083 _) w254702 2⟩
  · intro i hi y hy w254702
    obtain ⟨hR, hD, he⟩ := w483221 i hi
    have w929615 : w225675 y ≤ s.t * s.lam := (abs_le_of_sq_le_sq' w254702 (by positivity)).2
    obtain ⟨y', Ψ, hΨ, hy', w517091, move⟩ := w424931 𝒮 j hj B G y _ _ _ (w907474 hG (hs.w841343 (by omega))) hy hR
      (by linarith) (by linarith [hs.w952470 hb]) (by nlinarith)
    rcases le_or_gt Ψ ((s.w485201 b * s.lam) ^ 2) with small | w865349
    · have : √Ψ ≤ s.w485201 b * s.lam := Real.sqrt_le_iff.2 ⟨(mul_pos (hs.w317451 b) hl).le, small⟩
      exact .inl (w953472.mono move (hs.w841343 (by omega)) fun _ hp => hp.trans (by linarith))
    · refine .inr ⟨y', w786642 hs hy' ?_ ?_ ?_, ?_⟩
      iterate 3 exact le_of_eq (by push_cast; ring)
      rw [mul_pow, sq] at w865349
      linarith [mul_le_mul_of_nonneg_right (hs.w644248 (show 2 * b < b + (2 * b + 3) by omega)) (sq_nonneg s.lam),
        mul_pos hε0 (pow_pos hl 2)]
theorem _root_.w439130.v113175.v224196 {j : ℕ} (hj : j < n) (a' : ℕ)
    [w439130.v113175.w488775 (n : ℝ)] [w439130.v113175.w488775 (C₀ : ℝ)] [w439130.v113175.w488775 (C : ℝ)] (w191378 : 9 * a' + 27 ≤ w439130.v113175.v080436.al) :
    ∃ a : ℕ, a = 13 * a' + 34 ∧ (∀ c : ℕ, 2 * c + 900 ≤ w439130.v113175.v080436.be → ∃ C' : ℕ, C' = 2 * c + 899 ∧ (w439130.v113175.w647204 d n C₀ j a c → w439130.v113175.v033979 d n C₀ j a' C')) := by
  obtain ⟨a, w382823, w571671⟩ := w439130.v113175.iterate (n := n) hA h₀ (a' + 1) a'.succ_pos (w439130.v113175.v836415 (by intro _ _; omega))
  refine ⟨a + (a' + 1), by omega, fun c w297025 => ?_⟩
  obtain ⟨C', w104022, w571671⟩ := w571671 c (w439130.v113175.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, fun h => ?_⟩
  filter_upwards [w439130.v113175.w803629,
    w439130.v113175.w474631 (n := n) h₀ h,
    w571671,
    w439130.v113175.w443008 (d := d) (n := n) h₀,
    w439130.v113175.w825825 (a' + 1) (w439130.v113175.v836415 (by intro _ _; omega))]
    with s hs w577284 w571671 hper one 𝒮
  clear w191378 w297025 w382823 w104022
  obtain ⟨B, G, hG⟩ := w577284 𝒮
  obtain ⟨y, hy, move⟩ := w571671 𝒮 j hj B G (w907474 hG (hs.w841343 (by omega)))
  have small := mul_le_mul_of_nonneg_right (hs.w086418 a') hs.w885716.le
  refine ⟨B.w688841, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ (w907474 hG (hs.w841343 (show a' + 1 ≤ _ by omega)))
    hy move).mono (by linarith [hs.w086418 a', hs.w317451 (a' + 1)]) fun p ⟨yo, sh, hp, w305471⟩ =>
      ⟨yo, sh.mono (by linarith), hp.mono (by linarith), w305471.trans (by linarith)⟩⟩
end w357961.w080701.v887503
