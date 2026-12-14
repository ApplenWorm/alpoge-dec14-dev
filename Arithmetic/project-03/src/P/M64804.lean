module
public import P.M50060
public import P.M81816
public import P.M03987

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w823559 {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : w348110 a₀ y m * w274711 a₀ y m = y.natAbs) (hc : w274711 a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ v023688 (w348110 a₀ y m : ℤ) := by
  have w197608 : (0 : ℝ) < y := by exact_mod_cast hy
  have w083233 : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((w348110 a₀ y m : ℕ) : ℝ) * (w274711 a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, w083233, abs_of_pos w197608]
  have hc1 : w274711 a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have w077742 : ((w274711 a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← w083233]
    exact_mod_cast hc1
  have hcpos : 0 < ((w274711 a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (w274711 a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR w197608.ne
    · exact_mod_cast h0
  have w075072 : 0 < ((w348110 a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (w348110 a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR w197608.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((w348110 a₀ y m : ℕ) : ℝ) := by
    have : 0 < w348110 a₀ y m := by exact_mod_cast w075072
    exact_mod_cast this
  have hlu : v023688 (w348110 a₀ y m : ℤ) = Real.log ((w348110 a₀ y m : ℕ) : ℝ) := by
    rw [v023688, Int.cast_natCast, abs_of_pos w075072, max_eq_right hu1]
  have w331628 : Real.log y = Real.log ((w348110 a₀ y m : ℕ) : ℝ) + Real.log ((w274711 a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul w075072.ne' hcpos.ne', hyR]
  have hlc : Real.log ((w274711 a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos w077742
  rw [hlu]
  linarith

theorem w853024 {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : w375659 a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / w375659 a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (w375659 a₀ y m) := by
  have w083233 : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have w533691 : 0 < w375659 a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have w480655 : 0 < m.natAbs / w375659 a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have w255358 : ((w375659 a₀ y m : ℕ) : ℝ) * ((m.natAbs / w375659 a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, w083233]
  have w902959 : ((m.natAbs / w375659 a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← w083233]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have w048101 : (0 : ℝ) < (w375659 a₀ y m : ℕ) := by exact_mod_cast w533691
  have w677198 : (0 : ℝ) < ((m.natAbs / w375659 a₀ y m : ℕ) : ℝ) := by exact_mod_cast w480655
  have h1 : Real.log |(m : ℝ)| = Real.log ((w375659 a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs / w375659 a₀ y m : ℕ) : ℝ) := by
    rw [← w255358, Real.log_mul w048101.ne' w677198.ne']
  have h2 : Real.log ((m.natAbs / w375659 a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log w677198 w902959
  linarith

set_option maxHeartbeats 400000 in
theorem w803237 : w423167 := by
  intro hM hS hT hE hFG w952475 n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF w555067 x y hx hy hxy hxH w157985 hm w510243
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, w206100 F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, w424745⟩ : ∃ m : ℤ, w206100 F x y = m := ⟨_, rfl⟩
  have w122440 : a₀ ≠ 0 := ha₀ ▸ w555067
  have hm' : m ≠ 0 := w424745 ▸ hm
  by_contra hcon
  push Not at hcon
  rw [w424745] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, w430520, w143865, _, hhk, w301547, hdk, hrk, w937202, hdt, w367731, _, w795875, w397615, _⟩ := hG'
  have w578897 : 1 ≤ k := by omega
  have w053627 : 2 ≤ k := by omega
  have w499992 : d ≤ k := by omega
  have w991531 : r ^ 2 + 1 ≤ k := by linarith
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have w942730 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have w532320 : (0 : ℝ) < k := by linarith
  have w092615 : ((K : ℝ) + e) ≤ k := by exact_mod_cast w301547
  have w214348 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast w430520
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact w555067 (by simp [w206100])
  have w831488 : 1 ≤ w859874 F := w981920 hF0
  obtain ⟨w041028, w433748⟩ : ∃ w041028 : ℝ, w041028 = Real.log (w859874 F) := ⟨_, rfl⟩
  have w931658 : 0 ≤ w041028 := w433748 ▸ Real.log_nonneg w831488
  obtain ⟨H, w830699⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← w830699] at w510243 hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have w708344 : H ≤ x := w830699 ▸ min_le_left _ _
  have w471291 : H ≤ y := w830699 ▸ min_le_right _ _
  have w119855 : 1 ≤ H := w830699 ▸ le_min hx1 hy1
  have w152520 : 0 < H := by linarith
  have w518995 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [w830699, h2]
      nlinarith
    · rw [w830699, h2]
      exact h1
  have w085387 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast w157985
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [w830699, h2]
      exact h1
    · rw [w830699, h2]
      nlinarith
  obtain ⟨w844682, w273151⟩ : ∃ w844682 : ℝ, w844682 = Real.log H := ⟨_, rfl⟩
  rw [← w273151] at w510243 hcon
  unfold w283155 at w510243
  push_cast at w510243
  rw [← w433748] at w510243
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at w510243
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * w041028 = (k : ℝ) * k * w041028 + 2 * k * w041028 + w041028 := by rw [hcd]; ring
  have w960916 : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have w924275 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have w380577 : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 w924275
  have w894379 : (Q : ℝ) * w041028 * 1 ≤ Q * w041028 * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg w307765 w931658)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg w307765 hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * w041028 := mul_nonneg (mul_nonneg w924275 hc0) w931658
  have hn3 : (0 : ℝ) ≤ Q * c * w041028 := mul_nonneg (mul_nonneg w307765 hc0) w931658
  have w520164 : (0 : ℝ) ≤ c * w041028 := mul_nonneg hc0 w931658
  have w748074 : (0 : ℝ) ≤ J₀ * c := mul_nonneg w924275 hc0
  have w619423 : c * (1 + w041028) ≤ w844682 := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ w844682 := by linarith
  have hQl : (Q : ℝ) * w041028 ≤ w844682 := by linarith
  have w329040 : 1 ≤ w844682 := by linarith
  have w326091 : 0 < w844682 := by linarith
  have w657669 : (0 : ℝ) ≤ (k : ℝ) * k * w041028 := by positivity
  have w236927 : (k : ℝ) * k + 2 * k * w041028 ≤ w844682 := by linarith
  have w540760 : w041028 ≤ (k : ℝ) * w041028 := le_mul_of_one_le_left w931658 (by exact_mod_cast w578897)
  have w760782 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have w690953 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have w701380 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → v023688 v ≤ Real.log ((d : ℝ) + 2) + w844682 := by
    intro v hv1 w013285
    have w961853 : (0 : ℝ) < v := by linarith
    have w879684 : v ≠ 0 := by exact_mod_cast w961853.ne'
    have w469865 : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.w269138 w879684, abs_of_pos w961853, w273151, ← Real.log_mul w469865 w152520.ne']
    exact Real.log_le_log w961853 w013285
  have w647783 : ∀ v : ℤ, H ≤ (v : ℝ) → w844682 ≤ v023688 v := by
    intro v w573381
    have w961853 : (0 : ℝ) < v := by linarith
    have w879684 : v ≠ 0 := by exact_mod_cast w961853.ne'
    rw [Liouville.w269138 w879684, abs_of_pos w961853, w273151]
    exact Real.log_le_log w152520 w573381
  have w246520 := w701380 x hx1 w518995
  have w331628 := w701380 y hy1 w085387
  have w815257 := w647783 x w708344
  have w786353 := w647783 y w471291
  obtain ⟨J, w485398⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * w844682 := ⟨_, rfl⟩
  have w632629 : 0 < J := by
    rw [w485398]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this w326091
  have w984489 : J / 4 = ((d : ℝ) + 2) * w844682 := by rw [w485398]; ring
  have w989780 : w844682 ≤ J := by
    have := mul_nonneg w579870 w326091.le
    rw [w485398]; linarith
  obtain ⟨lam, w078005⟩ : ∃ lam : ℝ, lam = w844682 / J := ⟨_, rfl⟩
  obtain ⟨s, w361782⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [w361782]; positivity
  have w740422 : 0 ≤ lam := by
    rw [w078005]
    exact div_nonneg w326091.le w632629.le
  obtain ⟨w, w721472⟩ : ∃ w : ℝ, w = s * w844682 := ⟨_, rfl⟩
  have w100994 : ((K : ℝ) + e) * w = w844682 := by
    rw [w721472, w361782]
    field_simp
  have hw0 : 0 ≤ w := by rw [w721472]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + w041028) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + w041028)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right w092615 hw0
      linarith
    exact le_of_mul_le_mul_left h1 w532320
  have w110546 : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, w256289⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have w467818 : v023688 m = lm := by rw [w256289]; exact Liouville.w269138 hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have w427559 : 0 ≤ lm := w256289 ▸ Real.log_nonneg hm1
  have w433735 : lm ≤ w041028 + d * Real.log ((d : ℝ) + 2) + d * w844682 := by
    have w966046 : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact w518995
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact w085387
    have h1 := w894624 hF.1 hxa hya
    rw [w424745] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos w831488).ne' (pow_pos w966046 _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' w152520.ne'] at h2
    rw [w256289, w433748, w273151]
    linarith
  have w310308 : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) w532320.le
  have w451018 : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left w760782 w579870
  have w181712 : lm ≤ ((d : ℝ) + 1) * w844682 := by linarith
  have w213571 : lm ≤ J / 4 := by rw [w984489]; linarith
  have w998233 : lm ≤ d * (1 + s) * w844682 := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + w041028)) ≤ d * w := mul_le_mul_of_nonneg_left hwk w579870
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this w579870
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * w041028 := by positivity
    have h4 : w041028 ≤ d * w041028 := le_mul_of_one_le_left w931658 w110546
    have h5 : d * (1 + s) * w844682 = d * w844682 + d * w := by rw [w721472]; ring
    rw [h5]
    linarith
  have w595136 : 0 ≤ w372658 (n - 1) m := by
    unfold w372658
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have w463572 : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg w326091
    linarith
  have w675720 : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have w003610 : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast w795875
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right w675720 hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have w254702 : (n : ℝ) / r * lm ≤ β / 2 * w844682 := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * w844682) :=
      mul_le_mul_of_nonneg_left w181712 (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * w844682) = (n : ℝ) / r * ((d : ℝ) + 1) * w844682 := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 w326091.le
    linarith
  obtain ⟨la, w557973⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have w350689 : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs w122440
    exact_mod_cast this
  have w073567 : |(a₀ : ℝ)| ≤ w859874 F := by
    have h1 := w894624 (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have w300052 : 0 ≤ la := w557973 ▸ Real.log_nonneg w350689
  have w564429 : la ≤ w041028 := by rw [w557973, w433748]; exact Real.log_le_log (lt_of_lt_of_le one_pos w350689) w073567
  have hla : 2 * (k : ℝ) * la ≤ w844682 := by
    have h1 : (k : ℝ) * la ≤ k * w041028 := mul_le_mul_of_nonneg_left w564429 w532320.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  obtain ⟨hu, hcd, w769142, w125084, _⟩ := hS a₀ y m w122440 hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [w424745]; exact h2))
  obtain ⟨w573261, w517656⟩ : ∃ w573261 : ℝ, w573261 = v023688 ((w348110 a₀ y m : ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : w844682 - la ≤ w573261 := by
    have h1 := w823559 w122440 hy hu hcd
    have w938066 : w844682 ≤ Real.log y := by rw [w273151]; exact Real.log_le_log w152520 w471291
    rw [w517656]
    rw [← w557973] at h1
    linarith
  clear hu
  obtain ⟨G, w779249⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (w351046 r i a₀ y m) := ⟨_, rfl⟩
  have w940257 : lm - la ≤ Real.log (w375659 a₀ y m) := by
    rw [w256289, w557973]
    exact w853024 w122440 hm' w769142 w125084
  have w816495 : lm - la - (d - κ) * w844682 + 3 / 2 * β * w844682 ≤ G := by
    have h1 := hFG hT n r a₀ y m w367731 hnr (by omega) hm'
    rw [← w256289, ← w779249] at h1
    linarith
  obtain ⟨w528902, w172896⟩ := w855726 w952475 hG w326091 w485398 w078005 w361782 w300052 hla w427559 w998233 hlu w816495
  obtain ⟨w591162, w315190⟩ := w310246 hG w326091 w815257 w786353 w485398 w078005 w361782
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * w844682 := le_mul_of_one_le_right (by linarith) w329040
  have hxJ : v023688 x ≤ J / 4 := by rw [w984489]; linarith
  have w100784 : v023688 y ≤ J / 4 := by rw [w984489]; linarith
  have w430291 : v023688 (w206100 F x y) ≤ J / 4 := by rw [w424745, w467818]; exact w213571
  have hzJ : ∀ l, v023688 (w551180 r F x y l) ≤ J / 4 := w967076 hM hS hT hE hF.1 w555067 hy hxy hm w367731 hxJ w100784 w430291
  have w562617 : v023688 (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.w805544 (by norm_num)]
    linarith
  have w487892 : ∀ j f, v023688 (eval (w551180 r F x y) (w326793 (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [w326793] using hzJ (Sum.inl 3)
      · simpa [w326793] using w562617
    · simpa [w326793] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [w326793] using hzJ (Sum.inl 0)
      · simpa [w326793] using hzJ (Sum.inl 1)
    · simpa [w326793] using w562617
  obtain ⟨D, hD0, w785565, w393929⟩ := hN F hF w555067
  have w646646 : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have w402394 : v023688 m ≤ J / 4 := by rw [w467818]; exact w213571
  have w138088 : v023688 (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.w469918 (x * y * m) D
    have h2 := Liouville.w469918 (x * y) m
    have h3 := Liouville.w469918 x y
    have w929493 : (1 : ℝ) ≤ k := by exact_mod_cast w578897
    have w058584 : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left w929493 w532320.le
    have w716506 : v023688 D ≤ w844682 := by
      rw [← w433748] at w785565
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast w053627) w632629.le
    linarith
  have w022392 : ∑ f : w688348 (r ^ 2 + 1), ((w068731 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (v023688 (eval (w551180 r F x y) (w326793 (r ^ 2 + 1) 0 f)) / J) = (K * w573261 + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((w068731 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (v023688 (eval (w551180 r F x y) (w326793 (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (w351046 r i a₀ y m)) := by
      intro i
      have hpos := w920521 hM hS hF.1 w555067 hx hy hxy hm 0 (Sum.inr i)
      have w000881 : eval (w551180 r F x y) (w326793 (r ^ 2 + 1) 0 (Sum.inr i)) =
          (w351046 r i a₀ y m : ℤ) := by
        simp [w326793, w551180, ha₀, w424745]
      rw [w000881] at hpos ⊢
      have w718960 : (0 : ℝ) < ((w351046 r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.w269138 hpos.ne', Int.cast_natCast, abs_of_pos w718960]
      simp only [w068731, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (w351046 r i a₀ y m)),
      ← w779249]
    have h0 : eval (w551180 r F x y) (w326793 (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (w348110 a₀ y m : ℤ) := by
      simp [w326793, w551180, ha₀, w424745]
    rw [h0, ← w517656]
    simp only [w068731, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have w703883 : ∑ f : w688348 (r ^ 2 + 1), ((w068731 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (v023688 (eval (w551180 r F x y) (w326793 (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (v023688 x / J) + ((3 * h : ℕ) : ℝ) * (v023688 y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [w068731, w326793, w551180]
  obtain ⟨τ, w060693⟩ : ∃ τ : w502142 (r ^ 2 + 1) → ℝ, τ = fun l => v023688 (w551180 r F x y l) / J := ⟨_, rfl⟩
  have w845335 : ∀ l, τ l * J = v023688 (w551180 r F x y l) := fun l => by rw [w060693, div_mul_cancel₀ _ w632629.ne']
  have w551961 : ∀ l, 0 ≤ τ l := fun l => by
    rw [w060693]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) w632629.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := w937202
  obtain ⟨p, hp, w729626, hkp, w307406⟩ := hC J (w551180 r F x y) (w549034 F (r ^ 2 + 1)) (w326793 (r ^ 2 + 1))
    (w068731 (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (w209927 (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / w844682))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(w845335 l).ge, le_of_mul_le_mul_right (by rw [w845335 l]; linarith [hzJ l]) w632629⟩)
    (fun i => ⟨w667213 hF.1 w499992 w991531 w053627 w831488 (by rw [← w433748]; linarith) i,
      w166259 hM hS hT hE hF.1 w555067 hy hxy hm w367731 i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨w215290 w578897 w632629.le 0 f, ?_, w920521 hM hS hF.1 w555067 hx hy hxy hm 0 f,
          w487892 0 f⟩, w275726 hS hT hE hxy hm w367731 0, w528902, le_of_le_of_eq w172896 w022392.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨w215290 w578897 w632629.le _ f, ?_, w920521 hM hS hF.1 w555067 hx hy hxy hm _ f,
          w487892 _ f⟩, w275726 hS hT hE hxy hm w367731 _, w591162, le_of_le_of_eq w315190 w703883.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    w646646 w138088
  have w020018 : ∀ l, τ l = v023688 (w551180 r F x y l) / J := fun l => by rw [w060693]
  have w157548 : ∀ a c : ℝ, a ≤ c * w844682 → a / J ≤ c * lam := fun a c h => by
    rw [w078005, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h w632629.le
  have w721173 : Real.log ((d : ℝ) + 2) ≤ s * w844682 := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * w041028 := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← w721472]
    linarith
  have w333658 : w551180 r F x y (Sum.inl 0) = x := rfl
  have w922698 : w551180 r F x y (Sum.inl 1) = y := rfl
  have hz2 : w551180 r F x y (Sum.inl 2) = m := w424745
  have w040810 : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [w020018, w333658]
    exact w157548 _ _ (by linarith)
  have w727940 : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [w020018, w922698]
    exact w157548 _ _ (by linarith)
  have w770460 : τ (Sum.inl 2) ≤ lm / w844682 * lam := by
    have h1 : lm / w844682 * lam = lm / J := by
      rw [w078005]
      field_simp
    rw [w020018, hz2, w467818, h1]
  have w260215 : lm / w844682 ≤ d * (1 + s) := by
    rw [div_le_iff₀ w326091]
    linarith
  obtain ⟨P, hP, w407867⟩ := w393929 x y hx hy hxy hm p hp hkp (by rw [w424745]; exact w729626) lam s (lm / w844682) τ w740422 hs0 (div_nonneg w427559 w326091.le)
    w260215 w551961 w040810 w727940 w770460
  exact w407867 (w307406 P hP)

end w439130.v447140
