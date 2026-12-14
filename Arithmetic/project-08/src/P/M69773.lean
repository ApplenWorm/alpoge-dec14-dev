module

public import P.M00679
import P.M89572
import P.M36086

@[expose] public section

namespace w387988

open Real UpperHalfPlane Finset w652107

private lemma w406739 {p : ℕ} (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      rexp (-(π * τ.im / (24 * p)) * m ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have : (2 * π * Complex.I * τ * m ^ 2 / (48 * p) : ℂ) =
      ((2 * π * m ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast
    ring
  rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma v153612 {p : ℕ} (hcop : Nat.Coprime 48 p) (hp : 0 < p) (d : ZMod 48)
    (x : ZMod p) : ∃ r : ℤ, (r : ZMod 48) = d ∧ (r : ZMod p) = x ∧ |r| ≤ 24 * p := by
  have : NeZero (48 * p) := ⟨by positivity⟩
  set z := (ZMod.chineseRemainder hcop).symm (d, x)
  refine ⟨z.valMinAbs, ?_⟩
  have h := map_intCast (ZMod.chineseRemainder hcop) z.valMinAbs
  rw [ZMod.coe_valMinAbs, RingEquiv.apply_symm_apply] at h
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg Prod.fst h
    simpa using this.symm
  · have := congrArg Prod.snd h
    simpa using this.symm
  · have := ZMod.natAbs_valMinAbs_le z
    have w310665 : 48 * p / 2 = 24 * p := by omega
    rw [w310665] at this
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this

private lemma w580925 {p : ℕ} (hcop : Nat.Coprime 48 p) {k m : ℤ}
    (w310665 : (k : ZMod 48) = m) (hp : (k : ZMod p) = m) : (48 * p : ℤ) ∣ m - k := by
  have a := (ZMod.intCast_eq_intCast_iff_dvd_sub k m 48).1 w310665
  have b := (ZMod.intCast_eq_intCast_iff_dvd_sub k m p).1 hp
  have hc : IsCoprime (48 : ℤ) (p : ℤ) := by
    rw [show (48 : ℤ) = ((48 : ℕ) : ℤ) by norm_num]
    exact Nat.isCoprime_iff_coprime.2 hcop
  exact_mod_cast hc.mul_dvd (by exact_mod_cast a) b

private lemma w310581 {p : ℕ} (hcop : Nat.Coprime 48 p) (hp : 0 < p)
    (c : ZMod 48) (τ : ℍ) (hy : 1 ≤ τ.im) (x : ZMod p) (m : ℤ) (w188951 : (m : ZMod 48) = c)
    (hmp : (m : ZMod p) = x) (hm : |m| ≤ 24 * p) :
    ‖w558251 c τ x - Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ ≤
      3 * rexp (-(12 * π * p * τ.im)) := by
  set β := π * τ.im / (24 * p) with w499597
  have w718960 : (0 : ℝ) < p := by exact_mod_cast hp
  have hβ : 0 < β := by positivity
  set e : ℤ → ℂ := fun k => Complex.exp (2 * π * Complex.I * τ * k ^ 2 / (48 * p)) with he
  set f : ℤ → ℂ := fun k => if (k : ZMod 48) = c ∧ (k : ZMod p) = x then e k else 0 with hf
  have hu : w558251 c τ x = ∑' k, f k := rfl
  have w713276 : ∀ k, ‖e k‖ = rexp (-β * k ^ 2) := fun k => w406739 τ k
  set ρ := rexp (-β)
  have w653026 : ρ < 1 := by
    have := Real.exp_lt_exp.2 (show -β < 0 by linarith)
    rwa [Real.exp_zero] at this
  have hD : Summable (fun k : ℤ => ρ ^ k.natAbs) := (w560724 (by positivity) w653026).summable
  have w044520 : ∀ k, ‖f k‖ ≤ ρ ^ k.natAbs := by
    intro k
    simp only [hf]
    split_ifs
    · rw [w713276]; exact w001461 hβ.le k
    · simp only [norm_zero]; positivity
  have w596599 : Summable f := Summable.of_norm_bounded hD w044520
  have hfm : f m = e m := by simp [hf, w188951, hmp]
  rw [hu, w596599.tsum_eq_add_tsum_ite m, hfm, add_sub_cancel_left]
  set r := rexp (-(π * τ.im / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have w367731 : r ≤ 1 / 2 := by
    have h1 : π / 2 + 1 ≤ rexp (π / 2) := by have := Real.add_one_le_exp (π / 2); linarith
    have h2 : rexp (π * τ.im / 2) ≥ rexp (π / 2) := by
      apply Real.exp_le_exp.2; nlinarith [Real.pi_pos]
    have h3 : r * rexp (π * τ.im / 2) = 1 := by
      simp only [r]; rw [← Real.exp_add]; simp
    have := Real.pi_gt_three
    nlinarith [Real.exp_pos (π * τ.im / 2)]
  have hg : ∀ k : ℤ, ‖if k = m then (0 : ℂ) else f k‖ ≤ r ^ (24 * p) * r ^ k.natAbs := by
    intro k
    split_ifs with w815056
    · simp only [norm_zero]; positivity
    simp only [hf]
    split_ifs with hk
    · rw [w713276]
      obtain ⟨w043444, hkp⟩ := hk
      have hdvd := w580925 hcop (k := k) (m := m) (by rw [w043444, w188951]) (by rw [hkp, hmp])
      obtain ⟨j, hj⟩ := hdvd
      have hj0 : j ≠ 0 := by rintro rfl; apply w815056; linarith
      have w048627 : (24 * p : ℤ) ≤ |k| := by
        rcases abs_le.1 hm with ⟨hm1, w304552⟩
        rcases lt_or_gt_of_ne hj0 with h | h
        · have : j ≤ -1 := by omega
          have : (48 * p : ℤ) * j ≤ -(48 * p) := by nlinarith
          rw [abs_of_pos (by nlinarith)]; linarith
        · have : (48 * p : ℤ) * j ≥ 48 * p := by nlinarith
          rw [abs_of_neg (by nlinarith)]; linarith
      have w325683 : (24 * p : ℝ) ≤ |(k : ℝ)| := by
        have : ((24 * p : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast w048627
        push_cast at this; exact this
      rw [← pow_add, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have h4 : (k.natAbs : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (k : ℝ) ^ 2 = |(k : ℝ)| ^ 2 := (sq_abs _).symm
      push_cast
      rw [h4, h2, w499597]
      have hy0 : 0 < τ.im := by linarith
      set t := |(k : ℝ)|
      have key : 12 * (p : ℝ) * (24 * p + t) ≤ t ^ 2 := by nlinarith
      have hc : 0 < π * τ.im / (24 * p) := by positivity
      calc -(π * τ.im / (24 * ↑p)) * t ^ 2
          ≤ -(π * τ.im / (24 * ↑p)) * (12 * p * (24 * p + t)) := by nlinarith
        _ = (24 * ↑p + t) * -(π * τ.im / 2) := by field_simp; ring
    · simp only [norm_zero]; positivity
  have hr1 : r < 1 := by linarith
  have hsum := (w560724 hr0 hr1).mul_left (r ^ (24 * p))
  have hgs : Summable (fun k : ℤ => ‖if k = m then (0 : ℂ) else f k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hsum.summable
  have h3 : (1 - r)⁻¹ + r * (1 - r)⁻¹ ≤ 3 := by
    have h1r : 0 < 1 - r := by linarith
    rw [show (1 - r)⁻¹ + r * (1 - r)⁻¹ = (1 + r) / (1 - r) by ring, div_le_iff₀ h1r]
    linarith
  calc ‖∑' k, (if k = m then (0 : ℂ) else f k)‖
      ≤ ∑' k, ‖if k = m then (0 : ℂ) else f k‖ := norm_tsum_le_tsum_norm hgs
    _ ≤ ∑' k : ℤ, r ^ (24 * p) * r ^ k.natAbs := Summable.tsum_le_tsum hg hgs hsum.summable
    _ = r ^ (24 * p) * ((1 - r)⁻¹ + r * (1 - r)⁻¹) := hsum.tsum_eq
    _ ≤ r ^ (24 * p) * 3 := by gcongr
    _ = 3 * rexp (-(12 * π * p * τ.im)) := by
      rw [mul_comm, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring

private def w209329 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma w947697 (k : ℕ) (hk : 8 ≤ k) : 2 ^ 200 ≤ w209329 k :=
  Nat.pow_le_pow_right (by norm_num)
    (le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk))

private lemma w013429 : w336002 = w209329 160 := rfl

private lemma w491405 : 2 ^ 200 ≤ w336002 :=
  w013429 ▸ w947697 160 (by norm_num)

private lemma w887273 {p : ℕ} [Fact p.Prime] (d : ZMod 48) (τ : ℍ) {β T : ℝ} (J K : ℕ)
    (hJK : 48 * J ≤ K) (w344882 : K < p) (hβ : 0 ≤ β) (w413635 : β * (K : ℝ) ^ 2 ≤ 1) (hT : T ≤ 1 / 100)
    (w800715 : ∀ (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x → |m| ≤ 24 * p →
      rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖w558251 d τ x‖) :
    (J : ℝ) / 9 ≤ ∑ x : ZMod p, ‖w558251 d τ x‖ ^ 2 := by
  set g : ℕ → ZMod p := fun j => ((d.val + 48 * j : ℕ) : ZMod p)
  have w672845 : d.val < 48 := ZMod.val_lt d
  have w242643 : ∀ j ∈ range J, d.val + 48 * j < K := by
    intro j hj; rw [mem_range] at hj; omega
  have hinj : Set.InjOn g (range J) := by
    intro i hi j hj hij
    simp only [g] at hij
    rw [ZMod.natCast_eq_natCast_iff'] at hij
    have hi' := w242643 i hi
    have hj' := w242643 j hj
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hij
    omega
  have w310665 : ((48 : ℕ) : ZMod 48) = 0 := ZMod.natCast_self 48
  have w220495 : ∀ j ∈ range J, (1 : ℝ) / 9 ≤ ‖w558251 d τ (g j)‖ ^ 2 := by
    intro j hj
    have hlt := w242643 j hj
    have w749896 : (((d.val + 48 * j : ℕ) : ℤ) : ZMod 48) = d := by
      rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, w310665, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hcp : (((d.val + 48 * j : ℕ) : ℤ) : ZMod p) = g j := by
      rw [Int.cast_natCast]
    have habs : |((d.val + 48 * j : ℕ) : ℤ)| ≤ 24 * p := by
      rw [abs_of_nonneg (by positivity)]
      have : d.val + 48 * j ≤ 24 * p := by omega
      exact_mod_cast this
    have h1 := w800715 (g j) _ w749896 hcp habs
    have h2 : ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ^ 2 ≤ (K : ℝ) ^ 2 := by
      have : ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ≤ K := by
        rw [Int.cast_natCast]; exact_mod_cast hlt.le
      exact pow_le_pow_left₀ (by positivity) this 2
    have h3 : -1 ≤ -β * ((((d.val + 48 * j : ℕ) : ℤ) : ℝ)) ^ 2 := by nlinarith
    have h4 := Real.exp_le_exp.2 h3
    have h5 := Real.exp_neg_one_gt_d9
    have w911673 : (1 : ℝ) / 3 ≤ ‖w558251 d τ (g j)‖ := by linarith
    nlinarith
  calc (J : ℝ) / 9 = ∑ j ∈ range J, (1 : ℝ) / 9 := by simp; ring
    _ ≤ ∑ j ∈ range J, ‖w558251 d τ (g j)‖ ^ 2 := sum_le_sum w220495
    _ = ∑ x ∈ (range J).image g, ‖w558251 d τ x‖ ^ 2 :=
        (sum_image (f := fun x => ‖w558251 d τ x‖ ^ 2) hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

private lemma w926866 {p : ℕ} [Fact p.Prime] (d : ZMod 48) (τ : ℍ) {β T : ℝ}
    (w921661 : 48 ≤ p) (hβ : 0 ≤ β) (hT : T ≤ rexp (-(2209 * β)) / 2)
    (w800715 : ∀ (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x → |m| ≤ 24 * p →
      rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖w558251 d τ x‖) :
    (rexp (-(2209 * β)) / 2) ^ 2 ≤ ∑ x : ZMod p, ‖w558251 d τ x‖ ^ 2 := by
  have w672845 := ZMod.val_lt d
  have habs : |((d.val : ℕ) : ℤ)| ≤ 24 * p := by
    rw [abs_of_nonneg (by positivity)]
    have : d.val ≤ 24 * p := by omega
    exact_mod_cast this
  have h1 := w800715 ((d.val : ℕ) : ZMod p) ((d.val : ℕ) : ℤ)
    (by rw [Int.cast_natCast, ZMod.natCast_zmod_val]) (by rw [Int.cast_natCast]) habs
  have h2 : rexp (-(2209 * β)) ≤ rexp (-β * (((d.val : ℕ) : ℤ) : ℝ) ^ 2) := by
    apply Real.exp_le_exp.2
    have w212397 : (((d.val : ℕ) : ℤ) : ℝ) ≤ 47 := by
      rw [Int.cast_natCast]; exact_mod_cast (by omega : d.val ≤ 47)
    have h0 : (0 : ℝ) ≤ (((d.val : ℕ) : ℤ) : ℝ) := by positivity
    have hsq : (((d.val : ℕ) : ℤ) : ℝ) ^ 2 ≤ 2209 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hβ]
  have w076856 : 0 ≤ rexp (-(2209 * β)) / 2 := by positivity
  have h3 : rexp (-(2209 * β)) / 2 ≤ ‖w558251 d τ ((d.val : ℕ) : ZMod p)‖ := by linarith
  calc (rexp (-(2209 * β)) / 2) ^ 2 ≤ ‖w558251 d τ ((d.val : ℕ) : ZMod p)‖ ^ 2 :=
        pow_le_pow_left₀ w076856 h3 2
    _ ≤ _ := single_le_sum (f := fun x => ‖w558251 d τ x‖ ^ 2) (fun _ _ => by positivity)
        (mem_univ _)

theorem w020876 : w067101 := by
  intro p _ τ a hp _ hyL w350689 w158765 hn c c' hc
  have w164283 : 2 ^ 200 ≤ p := w491405.trans hp
  clear hp
  have w921661 : 48 < p := lt_of_lt_of_le (by norm_num) w164283
  have hpp : p.Prime := Fact.out
  have hcop : Nat.Coprime 48 p := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
  obtain ⟨w194148, w180503, w913415⟩ := w453271 p w164283
  set S := Nat.sqrt (Nat.sqrt p) / 2
  have w718960 : (2 : ℝ) ^ 200 ≤ p := by exact_mod_cast w164283
  have hp0 : (0 : ℝ) < p := by linarith [pow_pos (two_pos : (0 : ℝ) < 2) 200]
  have hp1 : (1 : ℝ) ≤ p := by linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := 200)]
  have w749275 : (10 : ℝ) ^ 6 ≤ p := le_trans (by norm_num) w718960
  set L := Real.log p with w842274
  have hL : 138 ≤ L := by
    have h1 : Real.log ((2 : ℝ) ^ 200) ≤ L := Real.log_le_log (by positivity) w718960
    rw [Real.log_pow] at h1
    have := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have hLp : L ≤ p := by have := Real.log_le_sub_one_of_pos hp0; linarith
  have w262360 : 0 < L := by linarith
  set y := τ.im with w198322
  have w754496 : (138 : ℝ) ^ 20 ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL 20
  have hy1 : 1 ≤ y := le_trans (by norm_num) (w754496.trans hyL)
  have w687351 : 16 * (S : ℝ) ^ 4 ≤ p := by exact_mod_cast w194148
  have w707516 : (p : ℝ) < 256 * (S : ℝ) ^ 4 := by exact_mod_cast w180503
  have hSR : (10 : ℝ) ^ 14 ≤ S := by exact_mod_cast w913415
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) w913415
  set β := π * y / (24 * p) with w499597
  have hβ : 0 < β := by positivity
  set T := 3 * rexp (-(12 * π * p * y)) with w954161
  have hT' : T ≤ 18 / (p : ℝ) ^ 3 * rexp (-(π * y)) := w788938 hp1 hy1
  have w404670 : 0 ≤ T := by positivity
  have w865890 : rexp (-(π * y)) ≤ 1 := by
    rw [Real.exp_le_one_iff]; have := Real.pi_pos; nlinarith
  have hTs := w831862 w749275 w865890 w404670 hT'
  have hrep : ∀ (d : ZMod 48) (x : ZMod p), ∃ r : ℤ,
      (r : ZMod 48) = d ∧ (r : ZMod p) = x ∧ |r| ≤ 24 * p :=
    fun d x => v153612 hcop (by omega) d x
  choose rep w493723 w565319 w513485 using hrep
  have hsub : ∀ (d : ZMod 48) (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x →
      |m| ≤ 24 * p →
        ‖w558251 d τ x - Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ ≤ T :=
    fun d x m h1 h2 h3 => w310581 hcop (by omega) d τ hy1 x m h1 h2 h3
  have w974735 : ∀ (d : ZMod 48) (x : ZMod p),
      ‖w558251 d τ x‖ ≤ rexp (-β * (rep d x : ℝ) ^ 2) + T := by
    intro d x
    have h1 := hsub d x (rep d x) (w493723 d x) (w565319 d x) (w513485 d x)
    have h2 := norm_sub_norm_le (w558251 d τ x)
      (Complex.exp (2 * π * Complex.I * τ * (rep d x : ℤ) ^ 2 / (48 * p)))
    rw [w406739] at h2
    linarith
  have w800715 : ∀ (d : ZMod 48) (x : ZMod p) (m : ℤ), (m : ZMod 48) = d → (m : ZMod p) = x →
      |m| ≤ 24 * p → rexp (-β * (m : ℝ) ^ 2) - T ≤ ‖w558251 d τ x‖ := by
    intro d x m h1 h2 h3
    have h4 := hsub d x m h1 h2 h3
    have h5 := norm_sub_norm_le (Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)))
      (w558251 d τ x)
    rw [w406739, norm_sub_rev] at h5
    linarith
  have w740289 : ∀ d : ℤ, |d| < S → 16 * d ^ 4 ≤ p := by
    intro d hd
    have h1 : |d| ^ 4 ≤ (S : ℤ) ^ 4 := pow_le_pow_left₀ (abs_nonneg d) hd.le 4
    rw [Even.pow_abs (by decide)] at h1
    have h2 : 16 * (S : ℤ) ^ 4 ≤ p := by exact_mod_cast w194148
    linarith
  set m : ZMod p → ℤ := fun x => rep c (a * x) with w358442
  set m' : ZMod p → ℤ := fun x => rep c' x with w970148
  have w286148 : ∀ x, ((m x : ℤ) : ZMod p) = a * (m' x : ℤ) := by
    intro x; simp only [w358442, w970148, w565319]
  have hsep : ∀ x ∈ (univ : Finset (ZMod p)), ∀ x' ∈ (univ : Finset (ZMod p)),
      |m x - m x'| < S → |m' x - m' x'| < S → x = x' := by
    intro x _ x' _ h1 h2
    have hd : (((m x - m x' : ℤ)) : ZMod p) = a * ((m' x - m' x' : ℤ) : ZMod p) := by
      push_cast; rw [w286148 x, w286148 x']; ring
    obtain ⟨-, h⟩ := w572557 p a w350689 w158765 hn _ _ hd
      (w740289 _ h1) (w740289 _ h2)
    have : m' x = m' x' := by linarith
    rw [← w565319 c' x, ← w565319 c' x']
    exact congrArg (fun r : ℤ => (r : ZMod p)) this
  have w965006 : ∀ x, (S : ℝ) ^ 2 ≤ (m x : ℝ) ^ 2 + (m' x : ℝ) ^ 2 := by
    intro x
    have : (S : ℤ) ^ 2 ≤ (m x) ^ 2 + (m' x) ^ 2 := by
      by_contra hcon
      replace hcon := not_le.1 hcon
      have h1 : |m x| < S :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (m' x)]) (by positivity)
      have h2 : |m' x| < S :=
        abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (m x)]) (by positivity)
      obtain ⟨h3, -⟩ := w572557 p a w350689 w158765 hn _ _ (w286148 x)
        (w740289 _ h1) (w740289 _ h2)
      apply hc
      rw [← w493723 c (a * x)]
      have : rep c (a * x) = 0 := h3
      rw [this, Int.cast_zero]
    exact_mod_cast this
  have hN : ∀ x ∈ (univ : Finset (ZMod p)), (m x).natAbs ≤ 24 * p ∧ (m' x).natAbs ≤ 24 * p := by
    intro x _
    constructor
    · have := w513485 c (a * x); rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    · have := w513485 c' x; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
  have w668771 := w731103 univ m m' hS0 hβ (24 * p) hN hsep (fun x _ => w965006 x)
  have hv1 : ∀ r : ℤ, rexp (-β * (r : ℝ) ^ 2) ≤ 1 := fun r => by
    rw [Real.exp_le_one_iff]; have := sq_nonneg (r : ℝ); nlinarith
  have w305320 : ∑ x : ZMod p, ‖w558251 c τ (a * x)‖ * ‖w558251 c' τ x‖ ≤
      ∑ x : ZMod p, rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * p * T := by
    have h : ∀ x : ZMod p, ‖w558251 c τ (a * x)‖ * ‖w558251 c' τ x‖ ≤
        rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * T := by
      intro x
      have h1 := w974735 c (a * x)
      have h2 := w974735 c' x
      have e1 := hv1 (m x)
      have e2 := hv1 (m' x)
      have p1 := Real.exp_pos (-β * (m x : ℝ) ^ 2)
      have p2 := Real.exp_pos (-β * (m' x : ℝ) ^ 2)
      have w857782 := hTs.2
      calc ‖w558251 c τ (a * x)‖ * ‖w558251 c' τ x‖
          ≤ (rexp (-β * (m x : ℝ) ^ 2) + T) * (rexp (-β * (m' x : ℝ) ^ 2) + T) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith
    calc _ ≤ ∑ x : ZMod p, (rexp (-β * (m x : ℝ) ^ 2) * rexp (-β * (m' x : ℝ) ^ 2) + 3 * T) :=
          sum_le_sum fun x _ => h x
      _ = _ := by
          simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
          ring
  have w541570 : β * (24 * p) = π * y := by rw [w499597]; field_simp
  have w871604 : (0 : ℝ) < S := by exact_mod_cast hS0
  rcases le_or_gt β (1 / 10 ^ 4) with w168988 | w245584
  · obtain ⟨r, hr0, w394617⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = β :=
      ⟨√β, Real.sqrt_pos.2 hβ, Real.sq_sqrt hβ.le⟩
    have hr : r ≤ 1 / 100 := by
      by_contra h
      have h1 : (1 / 100 : ℝ) ^ 2 < r ^ 2 := pow_lt_pow_left₀ (not_le.1 h) (by norm_num) two_ne_zero
      norm_num at h1 w168988
      linarith
    have w889340 : 100 ≤ r⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hr0]; norm_num; linarith
    set K := ⌊r⁻¹⌋₊
    have hK1 : (K : ℝ) ≤ r⁻¹ := Nat.floor_le (by positivity)
    have hK2 : r⁻¹ - 1 < K := Nat.sub_one_lt_floor _
    set J := K / 48
    have hJK : 48 * J ≤ K := Nat.mul_div_le K 48
    have w513829 : r⁻¹ / 96 ≤ (J : ℝ) := by
      have h1 : K < 48 * (J + 1) := by omega
      have h2 : (K : ℝ) < 48 * ((J : ℝ) + 1) := by exact_mod_cast h1
      linarith
    have w227885 : r⁻¹ ≤ r⁻¹ ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by positivity) (by linarith)
    have w795875 : β * r⁻¹ ^ 2 = 1 := by rw [← w394617]; field_simp
    have w413635 : β * (K : ℝ) ^ 2 ≤ 1 := by
      have : (K : ℝ) ^ 2 ≤ r⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) hK1 2
      calc β * (K : ℝ) ^ 2 ≤ β * r⁻¹ ^ 2 := mul_le_mul_of_nonneg_left this hβ.le
        _ = 1 := w795875
    have w344882 : K < p := by
      have w634868 : (8 : ℝ) ≤ y := le_trans (by norm_num) (w754496.trans hyL)
      have h1 : (K : ℝ) * β ≤ 1 := by
        calc (K : ℝ) * β ≤ r⁻¹ ^ 2 * β := mul_le_mul_of_nonneg_right (hK1.trans w227885) hβ.le
          _ = 1 := by rw [mul_comm]; exact w795875
      have h2 : 1 < (p : ℝ) * β := by
        have h4 := mul_lt_mul_of_pos_right Real.pi_gt_three (by linarith : (0 : ℝ) < y)
        have h5 : β * (24 * p) = 24 * ((p : ℝ) * β) := by ring
        linarith
      have h3 : (K : ℝ) < p := lt_of_mul_lt_mul_right (by linarith) hβ.le
      exact_mod_cast h3
    have hnum := w773905 w749275 hL hLp hyL w541570 hr0 w394617 hr w871604 w707516 w668771 w404670
      hTs.1 w513829
    exact w102247 w262360 (by positivity)
      (w887273 c τ J K hJK w344882 hβ.le w413635 hTs.2 (w800715 c))
      (w887273 c' τ J K hJK w344882 hβ.le w413635 hTs.2 (w800715 c'))
      ((mul_le_mul_of_nonneg_right w305320 w262360.le).trans hnum)
  · obtain ⟨hfin, w756927⟩ :=
      w299460 w749275 (by linarith) hLp w541570 w245584 hSR w707516 w668771 w404670 hT'
    exact w102247 w262360 (by positivity)
      (w926866 c τ w921661.le hβ.le w756927 (w800715 c))
      (w926866 c' τ w921661.le hβ.le w756927 (w800715 c'))
      ((mul_le_mul_of_nonneg_right w305320 w262360.le).trans hfin)

end w387988
