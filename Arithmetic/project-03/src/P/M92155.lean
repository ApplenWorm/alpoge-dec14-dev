module
public import P.M94934
public import P.M32147
public import P.M37775
public import P.M94919

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}


set_option maxHeartbeats 600000 in
theorem w428890 : w783505 := by
  intro G C₃ C₇ Cₛ w694788 hMin hMk w902584 hSc hSP w060308 n R d t hn K _ _ hd L T w254510 w461042 hF x hx hlhs hA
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
  obtain ⟨hD, w690640, w262360, w502788⟩ := w250855 K n R L T
  obtain ⟨w499321, w131401⟩ := w831082 K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast w372449
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast w143865
  have w181890 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hhh' : v674267 L T = 1 + w224273 L + Real.log |(discr K : ℝ)| + Real.log (w285502 T) := rfl
  obtain ⟨m, hm, hInt, w496657⟩ := hSc n R d K hd L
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
  have w541892 : h₁ ≤ (Cₛ n R d : ℝ) * v674267 L T := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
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
  have w967557 : c ≤ (w694788 d : ℝ) * v674267 L T := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) (Nat.cast_nonneg _)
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
  have w649260 : (0 : ℝ) ≤ v674267 L T := by linarith
  have w611673 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * v674267 L T ≤ (w414760 G C₃ C₇ Cₛ w694788 n R d t : ℝ) * v674267 L T := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [w190548]; linarith) w649260
  have hsS : w111614 K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * v674267 L T := by
    have e : w111614 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    rw [e]
    linarith
  have w076056 : w111614 K h₁ + Real.log (w285502 T) + S₀ ≤ M * v674267 L T := by
    have e : w111614 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have w674330 : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * v674267 L T + Cₛ n R d * v674267 L T + w694788 d * v674267 L T) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * v674267 L T := le_mul_of_one_le_right (by linarith) w502788
      linarith
    have w399631 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + w694788 d)) * v674267 L T ≤ M * v674267 L T :=
      mul_le_mul_of_nonneg_right w669733 w649260
    have w514551 : 1 + Real.log |(discr K : ℝ)| + Real.log (w285502 T) ≤ v674267 L T := by
      rw [hhh']
      linarith
    have w532452 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + w694788 d)) * v674267 L T =
        v674267 L T + Cₛ n R d * v674267 L T + R * (n * v674267 L T + Cₛ n R d * v674267 L T + w694788 d * v674267 L T) := by
      ring
    rw [e, w209012]
    linarith
  have w285666 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (w111614 K h₁ + Real.log (w285502 T) + S₀) ≤ v818239 x := by
    rw [← hg]
    have w674330 : g * (w111614 K h₁ + Real.log (w285502 T) + S₀) ≤ g * (M * v674267 L T) :=
      mul_le_mul_of_nonneg_left w076056 hg0
    have w399631 := w611673 (g * M) w998494
    have w514551 : g * (M * v674267 L T) = g * M * v674267 L T := by ring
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
      v818239 x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    obtain ⟨k, hk, w166420, w328243⟩ := hE
    have w578897 : 1 ≤ k := le_trans w135309 w166420
    have hω := w060308 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ w876630 w949025 T w254510 w461042 hF' a b xs lam w387345 (v818239 x) S₀ w030048 w418262 w361248 k hk w578897 w328243
      w285666
    rw [hu₁] at hω
    rw [hs₁] at w328243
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
      have w674330 : (C₇ n R d : ℝ) * w111614 K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * v674267 L T) :=
        mul_le_mul_of_nonneg_left hsS h7
      have w399631 := mul_le_mul_of_nonneg_right w674330
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have w532452 := w611673 _ w956465
      linarith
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
    exfalso
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = v818239 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    have w190203 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg w131401 hq.le
    have w745764 : ∀ k (hk : k < n), w450000 ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q := by
      intro k hk w166420
      have := hE k hk w166420
      rwa [hs₁, ← hq'] at this
    have hsum := w867415 lam w159769 hlm w135309 w825617 (fun _ => w063005) w190203 w745764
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
    have w062960 := hMk n R d K hd L' h₁ w876630 w949025 T w254510 w461042 hF' a b xs lam w387345
    rw [Real.log_prod (fun j _ => (w159769 j).ne')] at w062960
    have w342583 := (abs_le.mp w062960).1
    have w317364 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤ d * (ε' / 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans w036682) (by linarith)
    have hV := w280814 L L' m w186377 T w254510 w461042 w235660 w801698 hm w649093 w948653 hT''
    rw [← ha, ← hb, hd] at hV
    have w579870 : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hrel : Real.log (w126728 x) = d * v818239 x := by
      have e : v818239 x = Real.log (w126728 x) / (Module.finrank ℚ K : ℝ) := rfl
      rw [e, hd]
      field_simp
    have w377836 : 0 < lhs L T w254510 w461042 x' := w534391 L T w254510 w461042 w235660 w948653 hT''
    have w831488 : Real.log (lhs L T w254510 w461042 x') ≤ -(n * (d * v818239 x)) - d * ε' := by
      have h1 := Real.log_le_log w377836 (w815257.symm ▸ hlhs)
      rw [Real.log_rpow w499321, hrel] at h1
      have e : -((n : ℝ) + 1 / ((t : ℝ) + 1)) * ((d : ℝ) * v818239 x) =
          -(n * (d * v818239 x)) - d * ε' := by
        rw [hε']
        ring
      linarith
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
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * v674267 L T) := by
      have w674330 := mul_le_mul_of_nonneg_left hsS h3
      have w399631 : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * v674267 L T ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * v674267 L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have w367541 : (n : ℝ) * c ≤ d * ((n : ℝ) * w694788 d * v674267 L T) := by
      have w674330 := mul_le_mul_of_nonneg_left w967557 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have w399631 : (n : ℝ) * w694788 d * v674267 L T ≤ d * ((n : ℝ) * w694788 d * v674267 L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have w030712 : (n : ℝ) * Real.log (w285502 T) ≤ d * ((n : ℝ) * v674267 L T) := by
      have h1 : Real.log (w285502 T) ≤ v674267 L T := by
        rw [hhh']
        linarith
      have w674330 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have w399631 : (n : ℝ) * v674267 L T ≤ d * ((n : ℝ) * v674267 L T) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have w437510 : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * v674267 L T) := by
      have w674330 := mul_le_mul_of_nonneg_left w541892 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    have w512847 : (d : ℝ) * (ε' / 2) ≤ d * (v674267 L T * ((n : ℝ) * (w694788 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by
      have e : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * v674267 L T) +
          d * ((n : ℝ) * w694788 d * v674267 L T) + d * ((n : ℝ) * v674267 L T) +
          d * ((n : ℝ) * Cₛ n R d * v674267 L T) = d * (v674267 L T * ((n : ℝ) * (w694788 d + Cₛ n R d + 1) +
            (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1))) := by ring
      have e2 : (n : ℝ) * (d * v818239 x + c) = n * (d * v818239 x) + n * c := by ring
      linarith
    have hZ' := le_of_mul_le_mul_left w512847 (by linarith : (0 : ℝ) < d)
    have hH : v818239 x ≤ 2 * ((t : ℝ) + 1) * ((n : ℝ) * (w694788 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1)) * v674267 L T := by
      have e : v818239 x = 2 * ((t : ℝ) + 1) * (ε' / 2) := by
        rw [hε']
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hZ' (by positivity : (0 : ℝ) ≤ 2 * ((t : ℝ) + 1))
      linarith
    have := w611673 _ w032197
    linarith

theorem w045777 : w396486 := by
  intro G C₃ C₇ Cₛ w694788 hMin hMk w902584 w051453 w912555 hSc hSP w060308 n R d t hn K _ _ hd L T w254510 w461042 hF x hx
    hlhs hA
  obtain ⟨-, -, -, -, -, w115941, w250855, -⟩ := w164605
  obtain ⟨hD, w690640, w262360, w502788⟩ := w250855 K n R L T
  have hhh' : v674267 L T = 1 + w224273 L + Real.log |(discr K : ℝ)| + Real.log (w285502 T) := rfl
  have hs : (0 : ℝ) ≤ Cₛ n R d := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h4 : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have w190548 : (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) ≤ (w414760 G C₃ C₇ Cₛ w694788 n R d t : ℝ) := by
    unfold w414760
    push_cast
    have : (0 : ℝ) ≤ 8 * n ^ 2 * (t + 1) * ((C₃ n R d + C₇ n R d + w694788 d + 1) * (Cₛ n R d + 1) *
        (n + R + 1) * (d + 1) * (R ^ n + 1)) * (G n R d (n ^ 2 * (t + 1) - 1)
          (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) := by positivity
    linarith
  have hK : (4 : ℝ) ^ n * n * (Cₛ n R d + n) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
    have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  have w649260 : (0 : ℝ) ≤ v674267 L T := by linarith
  rcases w428890 G C₃ C₇ Cₛ w694788 hMin hMk w902584 hSc hSP w060308 n R d t hn K hd L T w254510 w461042 hF x
    hx hlhs hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := w115941 K n R L r hr0
    have e1 : v674267 L T ≤ (w414760 G C₃ C₇ Cₛ w694788 n R d t : ℝ) * v674267 L T := by
      have : (1 : ℝ) ≤ w414760 G C₃ C₇ Cₛ w694788 n R d t := by
        have : (1 : ℝ) ≤ (4 : ℝ) ^ n * n * (2 * Cₛ n R d + n + 1) := by
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 hn1)
            (by linarith)
        linarith
      exact le_mul_of_one_le_left w649260 this
    rw [hhh'] at e1 ⊢
    linarith
  · obtain ⟨m, hm, hInt, -⟩ := hSc n R d K hd L
    have w895501 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
    have hU' : w833705 (fun r => (m r : K) • L r) U :=
      ⟨hU.1, hU.2.1, by rw [w879615 L w895501]; exact hU.2.2⟩
    have w519175 : (0 : ℝ) ≤ (Cₛ n R d : ℝ) * (1 + w224273 L) := mul_nonneg hs (by linarith)
    have w504075 := w051453 n R K (fun r => (m r : K) • L r) _ hInt w519175 U hU'
    obtain ⟨y, hy0, hyU, hyh⟩ := w912555 n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have e1 : (Cₛ n R d : ℝ) * (1 + w224273 L) ≤ Cₛ n R d * v674267 L T :=
      mul_le_mul_of_nonneg_left (by rw [hhh']; linarith) hs
    have e2 : (n : ℝ) ≤ n * v674267 L T := le_mul_of_one_le_right (by linarith) w502788
    have w694113 : (4 : ℝ) ^ n * n * ((Cₛ n R d : ℝ) * (1 + w224273 L) + n) ≤
        (4 : ℝ) ^ n * n * (Cₛ n R d + n) * v674267 L T := by
      have : (0 : ℝ) ≤ 4 ^ n * n := by positivity
      have w674330 := mul_le_mul_of_nonneg_left
        (by linarith : (Cₛ n R d : ℝ) * (1 + w224273 L) + n ≤ (Cₛ n R d + n) * v674267 L T) this
      linarith
    have w033666 := mul_le_mul_of_nonneg_right (hK.trans w190548) w649260
    linarith

end w439130.v447140.v804606
