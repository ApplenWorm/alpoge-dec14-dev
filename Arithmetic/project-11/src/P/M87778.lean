import P.M65245
import P.M91861
import P.M64786
import P.M69522

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w982958

open w357961 w357961.w075803 w903466

def w394957 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (b C : ℕ) (J t : ℝ) (Z : σ → w226370) (z : σ → ℝ) (π : ℝ) (a : σ × Fin n → ℝ≥0),
    w222001 S b J t → w799988 n b C S.w888671 J t → (∀ α, z α ∈ S.sizes ∧ w301791 (Z
        α) (z α) π) →
        π ≤ J ^ (-1 / 2 : ℝ) →
    ((Fintype.card σ : ℝ) * n ≤ t ^ 7) → ∑ x, (a x : ℝ) ≤ t ^ 3 →
    ∃ y, A.w152852 y ∧ w904492.w327685 y ⌊t ^ (b + 16)⌋₊ ∧ S.w623600 y ∧
      d.D y ≤ (1 + 3 / √(t)) * ∑ α,
          v296260 n S.κ (fun j => a (α, j)) * z α + (S.lam : ℝ) ^ 2 * J / t ^ 13 ∧
      w660772 S Z a y (S.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4))
        (J ^ (-1 / 3 : ℝ)) (J ^ 5)

private lemma w547209 {J : ℝ} (w513829 : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have w632629 : 0 < J := by linarith
  set s := J ^ (-1 / 6 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg w632629.le _
  have w462571 (k : ℕ) : s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul w632629.le]
  have w911673 : s ^ 6 = J⁻¹ := by rw [w462571]; norm_num [Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by rw [w462571]; norm_num
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by rw [w462571]; norm_num
  have w117673 : s ≤ 1 / 2 := by
    refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
    rw [w911673]
    calc J⁻¹ ≤ 64⁻¹ := inv_anti₀ (by norm_num) w513829
      _ = (1 / 2) ^ 6 := by norm_num
  rw [← h2, ← h3, ← w911673]
  have w209487 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans w117673
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left w209487 (pow_nonneg hs0 2),
      mul_le_mul_of_nonneg_left w117673 (pow_nonneg hs0 2)]
  · nlinarith [mul_le_mul_of_nonneg_left w117673 hs0]

private lemma w957093 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, v296260 n κ (fun j => a (α, j)) * z α =
      ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [w075803.v296260, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma w603958 {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ :
    Type}
    [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    w340560 S z a =
      (1 + S.w355152) * ∑ α, v296260 n S.κ
          (fun j => a (α, j)) * z α + S.w192396 * ∑ x, (a x : ℝ) +
        Fintype.card (σ × Fin n) * (2 * S.w888671 * (S.w128037 : ℝ) ^ 2) := by
  simp only [w340560, w075803.v296260, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma w369610 {t : ℝ} {K ρ b : ℕ} (ht : 20 ≤ t) (hK : (K : ℝ) ≤ t ^ 7)
    (hρ : (ρ : ℝ) ≤ t ^ (b + 5)) : ((K * (⌈t ^ 3 * ρ⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
  have w846707 : 0 ≤ t := by linarith
  have h1 := Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 3 * (ρ : ℝ))
  have h2 : t ^ 3 * (ρ : ℝ) ≤ t ^ (b + 8) :=
    (mul_le_mul_of_nonneg_left hρ (by positivity)).trans_eq (by ring)
  have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ (by linarith) (by omega)
  push_cast
  calc (K : ℝ) * (⌈t ^ 3 * ρ⌉₊ + 1) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
        mul_le_mul hK (by linarith) (by positivity) (by positivity)
    _ = t ^ (b + 15) + 2 * t ^ 7 := by ring
    _ ≤ t ^ (b + 16) := by
        nlinarith [show t ^ (b + 16) = t * t ^ (b + 15) by ring, pow_nonneg w846707 (b + 15)]

private lemma w662279 {t J : ℝ} {b : ℕ} (ht : 1 ≤ t) (w513829 : t ^ (10 * (b + 30)) ≤ J) :
    t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ ht (by omega)).trans w513829
  calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
    _ = J ^ (1 / 4 : ℝ) := by norm_num

private lemma w022828 {R : ℕ} {J : ℝ} (w513829 : 0 ≤ J) (hR : 1 ≤ R)
    (h : (R : ℝ) ≤ J ^ (1 / 4 : ℝ)) : (R : ℝ) ^ 2 ≤ J := by
  have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  calc (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := by gcongr
    _ = J := by rw [← Real.rpow_natCast, ← Real.rpow_mul w513829]; norm_num

private lemma w519641 {t L J w967804 s K c R : ℝ} (ht : 20 ≤ t) (hL : t ^ 20 ≤ L) (w513829 : 0 ≤ J)
    (w073567 : w967804 ≤ L ^ 2 * J / t ^ 17) (hs0 : 0 ≤ s) (hs : s ≤ t ^ 3) (hK0 : 0 ≤ K)
    (hK : K ≤ t ^ 7) (hc : c ≤ t ^ 2) (hR : R ^ 2 ≤ J) :
    w967804 * s + K * (2 * c * R ^ 2) ≤ L ^ 2 * J / t ^ 13 := by
  have w846707 : 0 < t := by linarith
  set X := L ^ 2 / t ^ 14 with hX
  have w148603 : t ^ 26 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL 2
  have h1 : w967804 * s ≤ X * J :=
    calc w967804 * s ≤ L ^ 2 * J / t ^ 17 * t ^ 3 := mul_le_mul w073567 hs hs0 (by positivity)
      _ = X * J := by rw [hX]; field_simp
  have hcR : c * R ^ 2 ≤ t ^ 2 * J :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg R)).trans
      (mul_le_mul_of_nonneg_left hR (sq_nonneg t))
  have h2 : K * (2 * c * R ^ 2) ≤ 2 * t ^ 9 * J :=
    calc K * (2 * c * R ^ 2) ≤ K * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left (by linarith) hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have w004267 : 2 * t ^ 9 ≤ X * (t - 1) := by
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ t) (by norm_num : 9 ≤ 26),
      pow_nonneg w846707.le 9]
  have e : L ^ 2 * J / t ^ 13 = X * J + X * (t - 1) * J := by rw [hX]; field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_right w004267 w513829]

private lemma w151716 {t L J M h : ℝ} {b : ℕ} (ht : 20 ≤ t) (w767044 : 0 ≤ h) (hh : h ≤ 1)
    (hM : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) (w262360 : 0 ≤ L) (hL : L ≤ 2 * t ^ b)
    (w513829 : (t ^ b) ^ 2 * t ^ 7 ≤ J) (w022844 : 400 ≤ J) :
    (1 + h) * M + L ^ 2 * J / t ^ 13 ≤ J ^ 3 / 2 := by
  have w038255 : 1 ≤ t := by linarith
  have w632629 : 0 ≤ J := by linarith
  have h1 : (1 + h) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
    (mul_le_mul_of_nonneg_left hM (by linarith)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ w038255)
  have hL2 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by nlinarith
  have w000344 : 8000 ≤ t ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) ht 3]
  have w404545 : 1 ≤ t ^ 4 := one_le_pow₀ w038255
  have hB : 0 ≤ (t ^ b) ^ 2 := sq_nonneg _
  have h3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (t ^ b) ^ 2 * t ^ 7 := by
    rw [show t ^ 7 = t ^ 4 * t ^ 3 by ring]
    nlinarith [mul_le_mul_of_nonneg_left hL2 (by positivity : (0 : ℝ) ≤ 8 / 5 * t ^ 4 + 1),
      mul_le_mul_of_nonneg_left w404545 hB,
      mul_le_mul_of_nonneg_left w000344 (mul_nonneg hB (by positivity : (0 : ℝ) ≤ t ^ 4))]
  have h4 := mul_le_mul_of_nonneg_right (h3.trans w513829) w632629
  have e : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
      (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
  nlinarith [mul_self_nonneg J]

private lemma w266498 {t L s K e f tr : ℝ} (ht : 20 ≤ t) (hL : t ^ 12 ≤ L) (hs : 0 ≤ s)
    (hK0 : 0 ≤ K) (hK : K ≤ t ^ 7) (he : e ≤ L * (4 / t ^ 3 + 1 / t ^ 5)) (hf : f ≤ L / t ^ 6)
    (w592256 : tr ≤ 3) : s * (e + f) + K * (2 + tr) ≤ L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by
  have w846707 : 0 < t := by linarith
  have w262360 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ t ^ 12).trans hL
  have hu0 : 0 ≤ 1 / t := by positivity
  have hu : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) ht
  have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
    simp only [← one_div_pow]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : 1 / t + (1 / t) ^ 2 ≤ 1)
      (pow_nonneg hu0 4)]
  have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [show t ^ 12 = t * t ^ 11 by ring, pow_nonneg w846707.le 11]
  have w438255 : K * (2 + tr) ≤ 5 * t ^ 7 := by nlinarith
  calc s * (e + f) + K * (2 + tr) ≤ s * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add he hf) hs) w438255
    _ = 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
    _ ≤ 4 * (s / t ^ 3) * L + s * L * (1 / t ^ 4) + L / t ^ 4 :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg hs w262360))) h2
    _ = L * (4 * (s / t ^ 3) + (1 + s) / t ^ 4) := by ring

theorem w416235 : w394957 := by
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, w592256, w472331⟩ := w954317 S b C J t hN hB
  have w147913 : (n : ℝ) + 1 ≤ t := by linarith [hB.w959163.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have w579674 : 20 ≤ t := by linarith [hB.w959163.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have w038255 : 1 ≤ t := by linarith
  have w064040 {k l : ℕ} (h : k ≤ l) : t ^ k ≤ t ^ l := pow_le_pow_right₀ w038255 h
  have w729380 : t ^ (10 * (b + 30)) ≤ J := hB.w845750
  have hb20 : 20 ≤ b := hB.w376248
  have w022844 : 400 ≤ J := by nlinarith [(w064040 (by omega : 2 ≤ 10 * (b + 30))).trans w729380]
  have w632629 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  set L : ℝ := (S.lam : ℝ) with w842274
  have w831488 : t ^ b ≤ L := by rw [w842274, hN.lam]; exact Nat.le_ceil _
  have hL2 : L ≤ t ^ b + 1 := by
    rw [w842274, hN.lam]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hr (x) : ⌈(a x : ℝ) * S.w854715⌉₊ + 1 ≤ ⌈t ^ 3 * (S.w854715 : ℝ)⌉₊ + 1 := by
    have hax : (a x : ℝ) ≤ t ^ 3 :=
      (Finset.single_le_sum (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
    gcongr
  have hKr := w369610 w579674 hK hN.w854715
  have w907243 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.w854715 : ℝ)⌉₊ + 1) ≤ S.w128037 := by
    rw [hN.w128037]; exact Nat.le_floor (hKr.trans (w662279 w038255 w729380))
  have w037866 : (S.w128037 : ℝ) ^ 2 ≤ J := w022828 w632629.le S.w366885
    (by rw [hN.w128037]; exact Nat.floor_le (Real.rpow_nonneg w632629.le _))
  obtain ⟨w914423, w216166⟩ := w547209 (J := J) (by linarith)
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ (Real.rpow_nonneg w632629.le _)
  have w190203 : 0 ≤ S.w954447 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    linarith [hN.w954447.1, le_max_right π 0, Real.rpow_nonneg w632629.le (-1 / 3 : ℝ)]
  have w094685 : S.w954447 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) :=
      by linarith [hN.w954447.2]
  obtain ⟨y, w674138, w361177, hD, w188411⟩ := w458137 S Z z (max π 0)
    (J ^ (-1 / 3 : ℝ)) a _
    (fun α => ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩) hr w907243 (by linarith)
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hbound : w340560 S z a ≤
      (1 + 3 / √t) * ∑ α, v296260 n S.κ (fun j => a (α, j)) * z α + L ^ 2 * J / t ^ 13 := by
    rw [w603958, hN.w355152, add_assoc]
    gcongr
    exact w519641 w579674 ((w064040 hb20).trans w831488) w632629.le hN.w192396.2 ha0 ha
      (Nat.cast_nonneg _) hK hN.w888671 w037866
  have hM : ∑ α, v296260 n S.κ (fun j => a (α, j)) * z α ≤
      t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [w957093]
    calc _ ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a x).2
          have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
            have : ((x.2 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast x.2.isLt
            linarith
          have hzx := hN.sizes _ (hz x.1).1
          exact mul_le_mul (mul_le_mul hj (hN.w001460.2.1.trans hN.w001460.2.2.2) S.w963999
            (by linarith)) hzx.2 ((sq_nonneg t).trans hzx.1) (by positivity)
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity)
  have hbound' : w340560 S z a ≤ J ^ 3 / 2 := by
    have w836084 : L ≤ 2 * t ^ b := by linarith [one_le_pow₀ (n := b) w038255]
    have w531709 : (t ^ b) ^ 2 * t ^ 7 ≤ J := by
      rw [← pow_mul, ← pow_add]; exact (w064040 (by omega)).trans w729380
    exact hbound.trans (w151716 w579674 (by positivity) ((div_le_one (by linarith)).2 hsq) hM
      (by positivity) w836084 w531709 w022844)
  refine ⟨y, w674138, w361177.mono (Nat.le_floor hKr), ⟨w674138, w361177.mono w907243, ?_⟩,
    hD.trans hbound, w260491 S Z _ y _ _ _ _ _ _ w188411 ?_ le_rfl ?_⟩
  · rw [hN.w710886]; linarith [pow_pos w632629 3]
  · have w964937 : J ^ (-7 / 8 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    rw [← Finset.sum_div]
    exact w266498 w579674 ((w064040 (by omega)).trans w831488) ha0 (Nat.cast_nonneg _) hK hN.w262189
      (w472331 _ w190203 w094685)
      (w592256.trans (by linarith [w964937]))
  · rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
    nlinarith [pow_pos w632629 2]

end w403962.w982958
