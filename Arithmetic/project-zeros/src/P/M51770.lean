module

public import P.M00077
public import P.M88168
public import P.M67794
import P.M33010
import P.M69900

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w920300.v493898.w394665
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v493898

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000

open Classical in
theorem w154266 {w : w883580.w178017} {sc : w816080} {S G : ℝ} (hreg : w913560 sc.ω S G) (hST : S ≤ sc.T)
    (w110354 : sc.e ≤ S⁻¹ ^ 14) (w568438 : sc.τ ≤ v918804 S) {N k M r : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hr : r = 50 * k) (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ} (w054873 : w875043 sc.ω sc.n k f β₀ h η)
    {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (hcard : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) * 26 ≤ S)
    {q : ℕ} [NeZero q] (hq : Real.log q ≤ S) (w619423 : ∀ P ∈ sc.ω.S, 4 * ((P : ℕ) : ℝ) ^ sc.n * S ^ 20 ≤ q)
    {c₀ : ℝ≥0} (hc₀ : (c₀ : ℝ) = ((N * k * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (sc' : w816080) (w399353 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (hT' : S ≤ sc'.T) (w681963 : sc'.e ≤ S⁻¹ ^ 14)
    (hτ' : sc'.τ ≤ v918804 S) {R w721935 w673289 : ℝ} (hR : R ≤ S ^ 7) (hε : 0 ≤ w673289) (hε₁ : w673289 ≤ 1) (w655617 : 0 ≤ w721935)
    (w536993 : w721935 ≤ G)
    (hB : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * w721935) + S ^ 30 ≤ G)
    (he : ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (w673289 + 1 / S) ≤ 1)
    (w852486 : ∀ J : ∀ α : Fin N × Fin k × Fin M, w.w514595 sc' q (w826752 f h η α), w.w839363 J R w721935 w673289)
    (w713276 : Nonempty (∀ α : Fin N × Fin k × Fin M, w.w514595 sc' q (w826752 f h η α))) :
    w.v753664 sc.ω S sc.n (fun _ (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • w305071 (n := k) f h η r ν.1 ν.2.1) (fun _ => q)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (c₀ * w721935) + S ^ 30)
      (((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) * (w673289 + 1 / S) + 1 / S) := by
  classical
  have w532320 : 0 < k := hk
  have hS1 : (1 : ℝ) ≤ S := by have := hreg.1; linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have w643909 : 1 ≤ Fintype.card D := Fintype.card_pos
  have w753772 : 1 ≤ N * k * M := Nat.mul_pos (Nat.mul_pos hN hk) hM
  have hX : ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) ≤ S := by
    have h0 : (0 : ℝ) ≤ ((N * k * M * (r + 1) * Fintype.card D : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have w948457 : ∀ m : ℕ, m ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) → (m : ℝ) ≤ S := by
    intro m hm
    have := (Nat.cast_le (α := ℝ)).mpr hm
    push_cast at this hcard ⊢
    linarith
  have w012985 : k * (r + 1) ≤ N * k * M * (r + 1) * Fintype.card D := by
    calc k * (r + 1) = 1 * k * 1 * (r + 1) * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
  have w645331 : (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ≤ S := by
    apply w948457
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) = N * k * M * 1 * 1 := by ring
      _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr <;> omega
      _ ≤ _ := by omega
  have hσ : (Fintype.card ((Fin N × Fin k × Fin M) × Fin (r + 1) × D) : ℝ) ≤ S := by
    apply w948457
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc N * (k * M) * ((r + 1) * Fintype.card D) = N * k * M * (r + 1) * Fintype.card D := by ring
      _ ≤ _ := by omega
  have hrk : ((r + k : ℕ) : ℝ) ≤ S := by
    apply w948457
    have h2 : 2 ≤ r + 1 := by omega
    have : r + k ≤ 26 * (k * (r + 1)) := by nlinarith
    omega
  have w998374 : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ S := by
    intro P hP
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpn : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
    have w462571 : ((P : ℕ) : ℝ) ^ sc.n ≤ q := by
      have h4 := w619423 P hP
      have w264161 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
      nlinarith
    have w190203 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := by positivity
    calc (sc.n : ℝ) * Real.log P = Real.log (((P : ℕ) : ℝ) ^ sc.n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log w190203 w462571
      _ ≤ S := hq
  have w604799 : w323743 sc.ω S sc.n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) × D => q) :=
    fun _ => ⟨hq, w619423⟩
  have w844866 : w323743 sc.ω S sc.n (fun _ : Fin N × Fin k × Fin M => q) := fun _ => ⟨hq, w619423⟩
  have w088828 : ∀ (g : ℤ → ℕ) (j : ℕ) (μ : ℝ), w189047.w321324 (w189047.w225257 g) h η j μ ≤ 1 := by
    intro g j μ
    unfold w189047.w321324 w189047.w225257
    split_ifs <;> simp
  have w418262 : ∀ (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ), w826752 f h η β j μ ≤ 1 :=
    fun β j μ => w088828 _ j μ
  have w019647 : ∀ (t : Fin N) (j : ℕ) (μ : ℝ), w183593 (n := k) f h η t j μ ≤ k := by
    intro t j μ
    unfold w183593
    simp only [Finset.sum_apply]
    exact (Finset.sum_le_sum fun c _ => w088828 _ j μ).trans (by simp)
  have w351714 : (c₀ : ℝ) ≤ 1 := by
    rw [hc₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast w753772) (by norm_num)
  have w825365 : ∀ (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ),
      ((c₀ • w305071 (n := k) f h η r β i) j μ : ℝ) ≤ S := by
    intro β i j μ
    have e : (c₀ • w305071 (n := k) f h η r β i) j μ =
        c₀ * (((r - (i : ℕ) : ℕ) : ℝ≥0) * w826752 f h η β j μ + w183593 (n := k) f h η β.1 j μ) := rfl
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) * w826752 f h η β j μ + w183593 (n := k) f h η β.1 j μ ≤
        ((r + k : ℕ) : ℝ≥0) := by
      have h3 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
      calc _ ≤ (r : ℝ≥0) * 1 + k := add_le_add (mul_le_mul' h3 (w418262 β j μ)) (w019647 β.1 j μ)
        _ = ((r + k : ℕ) : ℝ≥0) := by push_cast; ring
    rw [e, NNReal.coe_mul]
    have h4 : (((r - (i : ℕ) : ℕ) : ℝ≥0) * w826752 f h η β j μ + w183593 (n := k) f h η β.1 j μ : ℝ≥0) ≤
        ((r + k : ℕ) : ℝ) := by exact_mod_cast h1
    calc (c₀ : ℝ) * _ ≤ 1 * ((r + k : ℕ) : ℝ) :=
          mul_le_mul w351714 h4 (NNReal.coe_nonneg _) zero_le_one
      _ ≤ S := by linarith
  have w325942 : w263960 sc.ω S sc.n (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => c₀ • w826752 f h η α) := by
    refine ⟨fun P _ => ⟨fun α => w925054.w591781 (w925054.w493063 w054873 α) c₀,
      fun α m μ => ?_⟩, w645331, w998374⟩
    have e : ((c₀ • w826752 f h η α) m μ : ℝ) = c₀ * w826752 f h η α m μ := rfl
    have h1 : (w826752 f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast w418262 α m μ
    rw [e]
    nlinarith [NNReal.coe_nonneg (w826752 f h η α m μ), NNReal.coe_nonneg c₀]
  have w118956 : w263960 sc.ω S sc.n
      (fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • w305071 (n := k) f h η r ν.1 ν.2.1) :=
    ⟨fun P _ => ⟨fun ν => w925054.w591781 (w925054.w083825
      (w925054.w493063 w054873 ν.1) (w925054.w399970 w054873 ν.1.1) ν.2.1) c₀,
      fun ν m μ => w825365 ν.1 ν.2.1 m μ⟩, hσ, w998374⟩
  obtain ⟨J⟩ := w713276
  haveI : Nonempty (Fin N × Fin k × Fin M) := ⟨(⟨0, hN⟩, ⟨0, hk⟩, ⟨0, hM⟩)⟩
  have w673175 : (c₀ : ℝ) = (Fintype.card (Fin N × Fin k × Fin M) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hc₀, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hst' : w263960 sc'.ω S sc'.n
      (fun (_ : Nat.Primes) (α : Fin N × Fin k × Fin M) => w826752 f h η α) := by
    rw [w399353, hn']
    refine ⟨fun P _ => ⟨fun α => w925054.w493063 w054873 α, fun α m μ => ?_⟩, w645331, w998374⟩
    have : (w826752 f h η α m μ : ℝ) ≤ 1 := by exact_mod_cast w418262 α m μ
    linarith
  have w168814 : w323743 sc'.ω S sc'.n (fun _ : Fin N × Fin k × Fin M => q) := by rw [w399353, hn']; exact w844866
  have w537471 : w913560 sc'.ω S G := by rw [w399353]; exact hreg
  have Hp := w913209 (w := w) (sc := sc') w537471 hT' w681963 hτ' w168814 hst' J hR w536993 hε hε₁ (w852486 J) w673175
  rw [w399353, hn'] at Hp
  set s : Finset (Σ _ : Fin (r + 1) × D, ℕ) :=
    Finset.univ.sigma fun x : Fin (r + 1) × D => Finset.range (r - (x.1 : ℕ) + k) with w333378
  set emb : (Σ _ : Fin (r + 1) × D, ℕ) → (Fin N × Fin k × Fin M) ↪ (Fin N × Fin k × Fin M) × Fin (r + 1) × D :=
    fun x => ⟨v485645 x.1.1 x.1.2 x.2 w532320, w947601 x.1.1 x.1.2 x.2 w532320⟩ with w246726
  have hG : ∑ i ∈ Finset.range (r + 1), (r - i) = r * (r + 1) / 2 := by
    have h1 := Finset.sum_range_reflect (fun j => j) (r + 1)
    simp only [Nat.add_sub_cancel] at h1
    rw [h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  have w897023 : s.card = Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) := by
    rw [w333378, Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => r - i + k) (r + 1), Finset.sum_add_distrib, hG]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hsN : s.card ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
    rw [w897023]
    have h1 : r * (r + 1) / 2 ≤ 25 * k * (r + 1) :=
      Nat.div_le_of_le_mul (by rw [hr]; nlinarith)
    have h2 : r * (r + 1) / 2 + (r + 1) * k ≤ 26 * (k * (r + 1)) := by nlinarith
    calc Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) ≤ Fintype.card D * (26 * (k * (r + 1))) :=
          Nat.mul_le_mul_left _ h2
      _ = 26 * (k * (r + 1) * Fintype.card D) := by ring
      _ ≤ 26 * (N * k * M * (r + 1) * Fintype.card D) := by
          have h3 : k * (r + 1) * Fintype.card D ≤ N * k * M * (r + 1) * Fintype.card D := by
            calc k * (r + 1) * Fintype.card D = 1 * k * 1 * (r + 1) * Fintype.card D := by ring
              _ ≤ N * k * M * (r + 1) * Fintype.card D := by gcongr
          omega
  have hs : (s.card : ℝ) ≤ S := w948457 _ hsN
  have hcs : (s.card : ℝ) = ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by rw [w897023]
  have hc1 : (1 : ℝ) ≤ ((Fintype.card D * (r * (r + 1) / 2 + (r + 1) * k) : ℕ) : ℝ) := by
    have : 0 < (r + 1) * k := Nat.mul_pos (Nat.succ_pos r) hk
    exact_mod_cast Nat.mul_pos w643909 (Nat.lt_of_lt_of_le this (Nat.le_add_left _ _))
  have hBs : (s.card : ℝ) * (c₀ * w721935) ≤ G := by
    rw [hcs]; linarith [pow_nonneg hS0 30]
  have hS' : (0 : ℝ) ≤ 1 / S := by positivity
  have w944894 : w673289 + 1 / S ≤ 1 := by
    have h0 : (0 : ℝ) ≤ w673289 + 1 / S := by linarith
    have := mul_le_mul_of_nonneg_right hc1 h0
    linarith
  have key : (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • w826752 f h η α) 0) =
      fun (_ : Nat.Primes) (ν : (Fin N × Fin k × Fin M) × Fin (r + 1) × D) =>
        c₀ • w305071 (n := k) f h η r ν.1 ν.2.1 := by
    funext P ν
    have hx : ∀ (y : Fin (r + 1) × D) (c : ℕ),
        Function.extend (v485645 y.1 y.2 c w532320) (fun α => c₀ • w826752 f h η α) 0 ν =
          c₀ • Function.extend (v485645 y.1 y.2 c w532320) (w826752 f h η) 0 ν := by
      intro y c
      simp only [Function.extend_def]
      split_ifs <;> simp
    rw [Finset.sum_apply, w333378, Finset.sum_sigma]
    simp only [w246726, Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => hx y c]
    have hy : ∀ y : Fin (r + 1) × D, ∑ c ∈ Finset.range (r - (y.1 : ℕ) + k),
        c₀ • Function.extend (v485645 y.1 y.2 c w532320) (w826752 f h η) 0 ν =
          c₀ • (if ν.2 = (y.1, y.2) then w305071 (n := k) f h η r ν.1 y.1 else 0) := by
      intro y
      rw [← Finset.smul_sum, w605539]
    rw [Finset.sum_congr rfl fun y _ => hy y, ← Finset.smul_sum]
    congr 1
    simp only [Prod.mk.eta]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  have hsum : w263960 sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • w826752 f h η α) 0) :=
    by rw [key]; exact w118956
  have w357067 : w.v753664 sc.ω S sc.n
      (fun (_ : Nat.Primes) => ∑ x ∈ s, Function.extend (emb x) (fun α => c₀ • w826752 f h η α) 0)
      (fun _ => q) (s.card * (c₀ * w721935) + S ^ 30) (s.card * (w673289 + 1 / S) + 1 / S) :=
    w920300.v493898.v753664.w880191 (q₀ := fun _ => q) (q := fun _ => q) hreg s hs emb (fun _ _ _ => rfl) w604799 w325942
      hsum hBs w944894 Hp
  rw [← hcs]
  rw [key] at w357067
  exact w357067

end w920300.v493898.w394665
