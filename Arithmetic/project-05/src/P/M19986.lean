module
public import P.M19196
public import P.M28148
public import P.M32147
public import P.M37775
public import P.M94919

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem w174757 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (w254510 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x ≠ 0) :
    w032363 L T w254510 w461042 x = -Real.log (lhs L T w254510 w461042 x) / (Module.finrank ℚ K : ℝ) := by
  rw [w064631 L T w254510 w461042 hx hI hT]
  unfold w032363
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (w467041 w x / w (L (w254510 w i) ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (w254510 w i) ⬝ᵥ x)) - Real.log (w467041 w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (w204008 w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (w369295 v x / v (L (w461042 v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (w461042 v i) ⬝ᵥ x)) - Real.log (w369295 v x)) := by
    intro v w573381
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (w640715 v hx).ne' (FinitePlace.pos_iff.mpr (hT v w573381 i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem w847313 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (w694788 : ℕ → ℕ) (hMin : w355882) (hMk : w350318 C₃) (w902584 : w382550 C₇)
    (hSP : w975381 w694788) (w060308 : w482735 G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : w107569 (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + w224273 L)))
    (w496657 : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + w224273 L)) (T : Finset (FinitePlace K))
    (w254510 : InfinitePlace K → Fin n → Fin R) (w461042 : FinitePlace K → Fin n → Fin R)
    (hF : v249888 L T w254510 w461042) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (w414760 G C₃ C₇ Cₛ w694788 n R d t : ℝ) * w767044 L < v818239 x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), w833705 L U ∧ x ∈ U) ∨
      w032363 L T w254510 w461042 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * v818239 x +
        (n.choose 2 : ℝ) * (Real.log (w285502 T) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hHs, w068228, w831082, -, -, -, w250855, w043832⟩ := w164605
  by_cases hD0 : (∃ w i, L (w254510 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (w461042 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, w573381, i, h0⟩
    · exact ⟨w254510 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨w461042 v i, (hF.2 v w573381).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have w143865 : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (w254510 w₀ ⟨0, w143865⟩)
  have w372449 : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, w690640, w262360, -⟩ := w250855 K n R L T
  obtain ⟨w499321, w131401⟩ := w831082 K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w372449
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast w143865
  have w181890 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = w767044 L := ⟨_, rfl⟩
  have w528251 : H = 1 + w224273 L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have w502788 : 1 ≤ H := by
    rw [w528251]
    linarith
  rw [← hH] at hA
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + w224273 L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have w186377 : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have w876630 : w107569 L' h₁ := by
    intro r j
    rw [w186377, hh₁]
    exact hInt r j
  have w949025 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w541892 : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [w528251]; linarith) (Nat.cast_nonneg _)
  have w649093 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact w496657 r
  have w895501 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have w617340 : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (w895501 _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : v249888 L' T w254510 w461042 := ⟨fun w => w617340 _ (hF.1 w), fun v w573381 => w617340 _ (hF.2 v w573381)⟩
  obtain ⟨μ, hμ, w494011, w953384, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (w694788 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w967557 : c ≤ (w694788 d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [w528251]; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at w953384
  rw [← hx', ← hc] at hμf
  have w235660 : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have w801698 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact w494011 j
  have w303175 : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (w254510 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [w303175]
    exact mul_ne_zero (mul_ne_zero (w895501 _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (w461042 v i) ⬝ᵥ x' ≠ 0 := fun v w573381 i => by
    rw [w303175]
    exact mul_ne_zero (mul_ne_zero (w895501 _) hμ) (hT v w573381 i)
  have w948653 : ∀ w i, L (w254510 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (w461042 v i) ⬝ᵥ x' ≠ 0 := fun v w573381 i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v w573381 i)
  have hgx' : v818239 x' = v818239 x := by
    rw [hx']
    exact hHs K n x μ hμ
  have w815257 : lhs L T w254510 w461042 x' = lhs L T w254510 w461042 x := by
    rw [hx']
    exact w068228 K n R L T w254510 w461042 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => w793941 v (L' (w461042 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (w254510 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have w119982 : x' ∈ w502884 (w911996.w539137 L' T w254510 w461042) a := by
    rw [ha]
    exact w013468 L' T w254510 w461042 (fun r j => (w876630 r j).1) w801698 hT'
  have w872332 : w121485 (w911996.w539137 L' T w254510 w461042) b x' = 1 := by
    rw [hb]
    exact w679516 L' T w254510 w461042 w143865 hI'
  have w555781 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have w316488 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = v818239 x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := w343281 w (fun j => (w876630 r j).2) x'
      have h2 := w953384 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * w467041 w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (v818239 x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, w209012⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have w030048 : 0 ≤ S₀ := by
    rw [w209012]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ v818239 x + S₀ := by
    rw [hB, w209012]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) w181890
    linarith
  have w418262 : ∀ w i, b w i ≤ v818239 x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have w361248 : -w289223 (w911996.w539137 L' T w254510 w461042) a b ≤ d * (R * v818239 x + S₀) := by
    have h1 := w265677 L' T w254510 w461042 hF' (fun r j => (w876630 r j).1) w801698 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * v818239 x + S₀) := by
          rw [hB, w209012]
          ring
  obtain ⟨xs, lam, w387345⟩ := hMin n R K L' T w254510 w461042 hF' a b
  obtain ⟨w159769, hlm⟩ := w043832 K n R L' T w254510 w461042 hF' a b xs lam w387345
  have hli : LinearIndependent K xs := w387345.1
  have htop : v347674 xs n = ⊤ := w601724 hli
  obtain ⟨w450000, w532320, w125033⟩ : ∃ w450000, x' ∈ v347674 xs w450000 ∧ ∀ k < w450000, x' ∉ v347674 xs k := by
    classical
    have hex : ∃ k, x' ∈ v347674 xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have w135309 : 1 ≤ w450000 := by
    rcases Nat.eq_zero_or_pos w450000 with h0 | h0
    · rw [h0, w453424, Submodule.mem_bot] at w532320
      exact absurd w532320 w235660
    · exact h0
  have w825617 : w450000 ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact w125033 n hcon (by rw [htop]; exact Submodule.mem_top)
  have w063005 : lam ⟨w450000 - 1, by omega⟩ ≤ 1 := by
    have h1 := (w387345.2 ⟨w450000 - 1, by omega⟩).2.2 x' w119982 (w125033 (w450000 - 1) (by omega))
    rwa [w872332] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + w694788 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have w190548 : (w414760 G C₃ C₇ Cₛ w694788 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold w414760
    push_cast
    ring
  obtain ⟨w931902, w669733, w998494, w956465, w032197⟩ := w350030 (C₃ n R d) (C₇ n R d) (Cₛ n R d) (w694788 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at w998494 w956465 w032197
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have w355498 : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have w848249 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have w649260 : (0 : ℝ) ≤ H := by linarith
  have w611673 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (w414760 G C₃ C₇ Cₛ w694788 n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [w190548]; linarith) w649260
  have hsS : w111614 K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : w111614 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have w514551 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [w528251]
      linarith
    rw [e]
    linarith
  have w076056 : w111614 K h₁ + S₀ ≤ M * H := by
    have e : w111614 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have w674330 : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + w694788 d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) w502788
      linarith
    have w399631 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + w694788 d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right w669733 w649260
    have w514551 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [w528251]
      linarith
    have w532452 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + w694788 d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + w694788 d * H) := by
      ring
    rw [e, w209012]
    linarith
  have w285666 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (w111614 K h₁ + S₀) ≤ v818239 x := by
    rw [← hg]
    have w674330 : g * (w111614 K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left w076056 hg0
    have w399631 := w611673 (g * M) w998494
    have w514551 : g * (M * H) = g * M * H := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos w143865 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos w143865 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have w160907 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have w846707 : (t : ℝ) + 1 ≠ 0 := by positivity
  have w109372 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have w609421 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, w450000 ≤ k ∧
      Real.log (w285502 T) / d + v818239 x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, w166420, w328243⟩ := hE
    have w578897 : 1 ≤ k := le_trans w135309 w166420
    have hω := w060308 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ w876630 w949025 T w254510 w461042 hF' a b xs lam w387345 (v818239 x) S₀ w030048 w418262 w361248 k hk w578897 w328243
      w285666
    rw [hu₁] at hω
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * v818239 x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        v818239 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * v818239 (v633096 (w209229 xs k hk.le)) ≤
        v818239 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω w355498
    have w694113 : (C₇ n R d : ℝ) * w111614 K h₁ < v818239 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have w674330 : (C₇ n R d : ℝ) * w111614 K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have w399631 := mul_le_mul_of_nonneg_right w674330
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have w532452 := w611673 _ w956465
      linarith
    rw [hs₁] at w328243
    have hN1 : 0 ≤ Real.log (w285502 T) / d := div_nonneg w690640 (by linarith)
    have w315002 := w902584 n R d K hd L' h₁ w876630 w949025 T w254510 w461042 hF' a b xs lam w387345 k hk w578897
      (by linarith)
    refine ⟨v347674 xs k, w907734 L hli hk w578897 ?_, ?_⟩
    · have e := w879615 L w895501 (v633096 (w209229 xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact w315002
    · have h1 : x' ∈ v347674 xs k := w819590 xs w166420 w532320
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    right
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = v818239 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (w285502 T) / d := ⟨_, rfl⟩
    have w579870 : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have w190203 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg w131401 hq.le
    have w221587 : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg w690640 (by linarith)
    have w745764 : ∀ k (hk : k < n), w450000 ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk w166420
      have := hE k hk w166420
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := w867415 lam w159769 hlm w135309 w825617 (fun _ => w063005)
      (add_nonneg w221587 w190203) w745764
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = v818239 x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have w036682 : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have w687296 : (d : ℝ) * ν = Real.log (w285502 T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have w317364 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (w285502 T) + d * (ε' / 2) := by
      have w674330 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have w399631 := mul_le_mul_of_nonneg_left w036682 (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [w687296] at e
      linarith
    have w062960 := hMk n R d K hd L' h₁ w876630 w949025 T w254510 w461042 hF' a b xs lam w387345
    rw [Real.log_prod (fun j _ => (w159769 j).ne')] at w062960
    have w342583 := (abs_le.mp w062960).1
    have hV := w578792 L L' m w186377 (fun r j => (w876630 r j).1) T w254510 w461042 w235660 w801698 hm
      w649093 w948653 hT''
    rw [← ha, ← hb, hd] at hV
    have hip : 0 < ∏ w : InfinitePlace K, w467041 w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (w204008 w w235660) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, w369295 v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x') ≤ d * v818239 x + c := by
      have h1 : Real.log (w126728 x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w467041 w x') +
          Real.log (∏ᶠ v : FinitePlace K, w369295 v x') := by
        unfold w126728
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (w204008 w w235660) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (w126728 x') = d * v818239 x := by
        have e : v818239 x' = Real.log (w126728 x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, w369295 v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have w858299 := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have w630743 : (C₃ n R d : ℝ) * w111614 K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have w674330 := mul_le_mul_of_nonneg_left hsS h3
      have w399631 : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have w367541 : (n : ℝ) * c ≤ d * ((n : ℝ) * w694788 d * H) := by
      have w674330 := mul_le_mul_of_nonneg_left w967557 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have w399631 : (n : ℝ) * w694788 d * H ≤ d * ((n : ℝ) * w694788 d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have w437510 : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have w674330 := mul_le_mul_of_nonneg_left w541892 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, w512847⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (w694788 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have w081952 : 2 * ((t : ℝ) + 1) * Z * H ≤ v818239 x := by
      have := w611673 _ w032197
      rw [w512847]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have w934531 := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have w019326 : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * w694788 d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [w512847]
      linarith
    have w137697 : -Real.log (lhs L T w254510 w461042 x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * v818239 x) + (n.choose 2 : ℝ) * Real.log (w285502 T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * v818239 x) = n * (d * v818239 x) + d * ε' := by
        rw [hε']
        ring
      rw [← w815257, e]
      linarith
    rw [w174757 L T w254510 w461042 hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (w285502 T) / d) * d = (n.choose 2 : ℝ) * Real.log (w285502 T) := by
      rw [mul_assoc, div_mul_cancel₀ _ w579870]
    rw [add_mul, e]
    linarith

theorem w689525 : w768717 := by
  intro G C₃ C₇ Cₛ w694788 hMin hMk w902584 w051453 w912555 hSc hSP w060308 n R d t hn K _ _ hd L x hx hno hA T w254510 w461042
    hF
  obtain ⟨-, -, -, -, -, w115941, w250855, -⟩ := w164605
  obtain ⟨-, -, w262360, -⟩ := w250855 K n R L T
  obtain ⟨m, hm, hInt, w496657⟩ := hSc n R d K hd L
  have hB : ((w494386 n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold w494386
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases w847313 G C₃ C₇ Cₛ w694788 hMin hMk w902584 hSP w060308 hn hd L m hm hInt w496657 T w254510
    w461042 hF hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨h1, h2⟩ := w115941 K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + w224273 L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := w912555 n K U hU.2.1
    have w504075 := w051453 n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : w224273 L + n ≤ ((n : ℝ) + 1) * (1 + w224273 L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h

end w439130.v447140.v804606
