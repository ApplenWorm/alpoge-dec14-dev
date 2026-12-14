module
public import P.M94077
public import P.M70438

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580

open w883580.v088177 w980976 w797370
open scoped NNReal

section
variable {κ : ℕ} {ω : v052466} {g : w566519} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA w563421 : ℕ → ℕ}

theorem w417525 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (hE : w878463 g L m h ℓ wd iA w563421)
    (α a : Fin (2 ^ h)) (d : ℕ) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ g.w274817 L) :
    w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a d μ =
      (w347701 hT α a α.isLt).w114037 (iA α) d μ := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have w721472 := hT.w529570
  have hr := hT.w058798 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.w751549
  have hti := hT.tiles α α.isLt
  have hA : 0 < 2 ^ h := by positivity
  have w976298 := w993619 hm
  have hj : g.w274817 L = g.β * Real.exp (L * g.η) := rfl
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w462342 : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hkj := hR.w682410
  have w717901 : r α * wd / (2 * k) ≤ g.w274817 L / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have e1 : r α * wd ≤ 2 * wd := mul_le_mul_of_nonneg_right hr.2 w721472.le
    nlinarith
  by_cases hμβ : μ ≤ g.β
  · rw [w433605 hR hT hE α a d (Or.inl hμβ),
      w146186 _ (fun i _ => w764701 hμβ)]
  push Not at hμβ
  obtain ⟨i₀, hi₀, hmem⟩ := w935366 hμβ (by rw [← hj]; exact hμ)
  have w800715 : (w347701 hT α a α.isLt).w114037 L d μ =
      if d < (w347701 hT α a α.isLt).w721853 i₀ then 1 else 0 := w029780 _ hmem hi₀
  rw [w029780 _ hmem (lt_of_lt_of_le hi₀ hti.1)]
  unfold w085832
  rw [w800715, w859579]
  by_cases hμs : μ ≤ r α * wd / (2 * k)
  · have hW := w080567 (m := m) w721472 hr0 hk hμs d
    have hφ : w794037 g L m ℓ wd μ = 0 := hE.2.2.2.2 μ (hμs.trans w717901)
    rw [hW, hφ, zero_div, w278036, w278036, Real.toNNReal_zero, zero_add, ite_self, zero_add]
    split_ifs <;> simp
  push Not at hμs
  have hy : 1 / (2 * (k : ℝ)) ≤ μ / (r α * wd) := by
    rw [div_lt_iff₀ (by positivity)] at hμs
    rw [div_le_div_iff₀ (by positivity) (mul_pos hr0 w721472)]
    linarith
  have htop : w563421 α ≤ i₀ + L := by
    by_contra hc
    push Not at hc
    have h1 : (((i₀ + 1 + L : ℕ) : ℝ)) * g.η ≤ (w563421 α) * g.η :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show i₀ + 1 + L ≤ w563421 α by omega)) g.w890138.le
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (((i₀ + 1 + L : ℕ) : ℝ)) * g.η = ((i₀ : ℝ) + 1) * g.η + L * g.η by push_cast; ring,
      Real.exp_add] at h2
    have h3 := hT.top_eq α α.isLt
    have h4 := hmem.2
    have h5 := hR.w449399
    unfold w566519.w400052 at h5
    rw [div_lt_iff₀ (by positivity)] at hμs
    have w370043 : 0 < μ := by linarith
    have hA1 := mul_le_mul_of_nonneg_left h2 hβ.le
    have hA2 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (L * g.η)).le
    have w427030 := mul_le_mul_of_nonneg_left h5 w370043.le
    have w848249 := mul_lt_mul_of_pos_right hμs (by positivity : (0 : ℝ) < 4 * (m : ℝ) ^ 2)
    have hpos : 0 < r α * ((m : ℝ) ^ 2 * wd) := by positivity
    nlinarith
  rw [w247935 hT α.isLt hi₀ htop]
  by_cases hd : d < w112677 m (2 ^ h) k a
  · rw [if_pos hd]
    exact min_eq_left le_add_self
  · rw [if_neg hd, add_zero]
    have hn1 : 1 ≤ w112677 m (2 ^ h) k a := by unfold w112677 v538031; omega
    have w579870 : d ≠ 0 := by omega
    have hM : w425379 (w592532 m) (μ / (r α * wd)) d ≤ w070083 (w592532 m) (2 ^ h) a := by
      by_contra hc
      push Not at hc
      have h1 := w520018 (w240030 hm) (w075968 hm _ _)
        (div_pos hμ0 (mul_pos hr0 w721472)) hc
      have h2 : v538031 (w592532 m) (w070083 (w592532 m) (2 ^ h) a) (μ / (r α * wd)) ≤
          v538031 (w592532 m) (w070083 (w592532 m) (2 ^ h) a) (1 / (2 * (k : ℝ))) :=
        w852689 _ _ hy
      unfold w112677 at hd
      omega
    rw [if_neg w579870, add_zero,
      w255595 hA w976298 ((w071445 m k w721472 hr0 μ d).trans hM),
      Real.toNNReal_zero]
    exact min_eq_right zero_le

theorem w255297 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (hE : w878463 g L m h ℓ wd iA w563421)
    (α a : Fin (2 ^ h)) {μ : ℝ} (hμ : g.w274817 L < μ) :
    ((w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a 0 μ : ℝ) -
        ((w347701 hT α a α.isLt).w114037 (iA α) 0 μ : ℝ)) ^ 2 ≤
      (v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have w721472 := hT.w529570
  have hr := hT.w058798 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.w751549
  have hti := hT.tiles α α.isLt
  have hj : g.w274817 L = g.β * Real.exp (L * g.η) := rfl
  have w670198 : g.β < g.w274817 L := by
    have hL : (0 : ℝ) < L := by have := hT.w848826; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.w890138
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have w264596 : (w347701 hT α a α.isLt).w114037 L 0 μ = 0 :=
    w146186 _ (fun i hi => w400158 hi (by rw [← hj]; exact hμ))
  have hlo := w169070 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ)
  have w395743 := w169070 (2 ^ h) a (w698318 m k wd (r α) μ 0 / w039292 (w592532 m))
  have hs : (w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a 0 μ : ℝ) =
      min 1 (v117186 (2 ^ h) a (w698318 m k wd (r α) μ 0 / w039292 (w592532 m)) +
        v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ)) := by
    unfold w085832
    rw [w859579, if_pos rfl, w264596, add_zero, NNReal.coe_min, NNReal.coe_add, NNReal.coe_one,
      Real.coe_toNNReal _ hlo.1, Real.coe_toNNReal _ w395743.1]
  rw [hs]
  by_cases w069185 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := w935366 (w670198.trans hμ) w069185
    have w467514 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact w400158 hc (by rw [← hj]; exact hμ) hmem
    have htop := w109096 hR hT α.isLt w467514
    have w113898 : i₀ < w563421 α := lt_of_lt_of_le hi₀ hti.2.1
    have hpos : 0 < v538031 (w592532 m) (w070083 (w592532 m) (2 ^ h) ((a : ℕ) + 1))
        (g.β * Real.exp (i₀ * g.η) / (r α * wd)) := by
      unfold v538031
      omega
    rw [w029780 _ hmem hi₀, w317993 hT α.isLt w467514 w113898 htop, if_pos hpos,
      if_pos w069185, NNReal.coe_one]
    have e1 : v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ) ≤
        min 1 (v117186 (2 ^ h) a (w698318 m k wd (r α) μ 0 / w039292 (w592532 m)) +
          v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ)) :=
      le_min hlo.2 (by linarith [w395743.1])
    have e2 := min_le_left (1 : ℝ) (v117186 (2 ^ h) a (w698318 m k wd (r α) μ 0 / w039292 (w592532 m)) +
          v117186 (2 ^ h) (2 ^ h - 1 - α) (w794037 g L m ℓ wd μ))
    nlinarith
  · push Not at w069185
    rw [w146186 _ (fun i hi => w400158 hi w069185), if_neg (not_le.mpr w069185),
      w655687 hT α.isLt w069185 0, zero_div, w278036, zero_add, min_eq_right hlo.2]
    simp

theorem w621031 (hR : w264242 κ ω g L m h k Y ℓ S G wd)
    (hT : w760944 g L m (2 ^ h) k wd r iA w563421) (hE : w878463 g L m h ℓ wd iA w563421)
    (α a : Fin (2 ^ h)) {d : ℕ} (hd : 1 ≤ d) {μ : ℝ} (hμ : g.w274817 L < μ) :
    ((w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a d μ : ℝ) -
        ((w347701 hT α a α.isLt).w114037 (iA α) d μ : ℝ)) ^ 2 ≤
      (if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) *
          ((if d < w990651 (w592532 m) (w070083 (w592532 m) (2 ^ h) a) (μ / (r α * wd)) then 1 else 0) -
            (if d < w990651 (w592532 m) (w070083 (w592532 m) (2 ^ h) (a + 1)) (μ / (r α * wd))
              then 1 else 0)) +
        ∑ i ∈ Finset.Ico L (iA α), (g.w158275 i).indicator 1 μ *
          ((if d < w990651 (w592532 m) (w070083 (w592532 m) (2 ^ h) (a + 1))
              (g.β * Real.exp (i * g.η) / (r α * wd)) then 1 else 0) -
            (if d < w990651 (w592532 m) (w070083 (w592532 m) (2 ^ h) (a + 1))
              (g.β * Real.exp ((i + 1) * g.η) / (r α * wd)) then 1 else 0)) := by
  have hm := hT.m_ge
  have hk := hT.k_pos
  have w721472 := hT.w529570
  have hr := hT.w058798 α α.isLt
  have hr0 : 0 < r α := by linarith [hr.1]
  have hβ := g.w751549
  have hti := hT.tiles α α.isLt
  have hj : g.w274817 L = g.β * Real.exp (L * g.η) := rfl
  have w670198 : g.β < g.w274817 L := by
    have hL : (0 : ℝ) < L := by have := hT.w848826; exact_mod_cast (by omega : 0 < L)
    have hx : 0 < (L : ℝ) * g.η := mul_pos hL g.w890138
    have := Real.add_one_lt_exp hx.ne'
    rw [hj]
    nlinarith
  have hA : 0 < 2 ^ h := by positivity
  have w976298 := w993619 hm
  have hB := w240030 hm
  have w579870 : d ≠ 0 := by omega
  have hj0 : 0 < g.w274817 L := hβ.trans w670198
  have hμ0 : 0 < μ := hj0.trans hμ
  have hrw := mul_pos hr0 w721472
  have hy : 0 < μ / (r α * wd) := div_pos hμ0 hrw
  have w264596 : (w347701 hT α a α.isLt).w114037 L d μ = 0 :=
    w146186 _ (fun i hi => w400158 hi (by rw [← hj]; exact hμ))
  have hW := w436278 (m := m) (k := k) w721472 hr0 hr.2 hR.w682410 hμ.le d
  have w395743 := w169070 (2 ^ h) a (w425379 (w592532 m) (μ / (r α * wd)) d / w039292 (w592532 m))
  have hs : (w085832 m (2 ^ h) k wd (r α) (w794037 g L m ℓ wd) (w347701 hT α a α.isLt) α a d μ : ℝ) =
      v117186 (2 ^ h) a (w425379 (w592532 m) (μ / (r α * wd)) d / w039292 (w592532 m)) := by
    unfold w085832
    rw [w859579, if_neg w579870, w264596, add_zero, add_zero, hW,
      min_eq_right (Real.toNNReal_le_one.mpr w395743.2), Real.coe_toNNReal _ w395743.1]
  rw [hs]
  by_cases w069185 : μ ≤ g.β * Real.exp (iA α * g.η)
  · obtain ⟨i₀, hi₀, hmem⟩ := w935366 (w670198.trans hμ) w069185
    have w467514 : L ≤ i₀ := by
      by_contra hc
      push Not at hc
      exact w400158 hc (by rw [← hj]; exact hμ) hmem
    have htop := w109096 hR hT α.isLt w467514
    have w113898 : i₀ < w563421 α := lt_of_lt_of_le hi₀ hti.2.1
    rw [w029780 _ hmem hi₀, w317993 hT α.isLt w467514 w113898 htop, if_pos w069185, one_mul,
      Finset.sum_eq_single_of_mem i₀ (Finset.mem_Ico.mpr ⟨w467514, hi₀⟩)]
    swap
    · intro j _ hj'
      rw [Set.indicator_of_notMem (fun h' => hj' (w458670 h' hmem)), zero_mul]
    rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
    have hyi : 0 < g.β * Real.exp (i₀ * g.η) / (r α * wd) := by positivity
    have w043531 : 0 < g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd) := by positivity
    have hc0 := w075968 hm (2 ^ h) a
    have hc1 := w075968 hm (2 ^ h) ((a : ℕ) + 1)
    have hcc := w835844 hm (2 ^ h) a
    have w188036 := w605174 hB hc0 hy hd
    have w137746 := w605174 hB hc1 hy hd
    have w316332 := w605174 hB hc1 hyi hd
    have w279555 := w605174 hB hc1 w043531 hd
    have eL := w015294 (B := w592532 m) (c := w070083 (w592532 m) (2 ^ h) ((a : ℕ) + 1))
      (y := g.β * Real.exp (i₀ * g.η) / (r α * wd)) hd
    have w646646 : w425379 (w592532 m) (μ / (r α * wd)) d ≤
        w425379 (w592532 m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d :=
      w430046 _ d (div_le_div_of_nonneg_right hmem.1.le hrw.le)
    have hM1 : w425379 (w592532 m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d ≤
        w425379 (w592532 m) (μ / (r α * wd)) d :=
      w430046 _ d (div_le_div_of_nonneg_right hmem.2 hrw.le)
    by_cases hQ : w070083 (w592532 m) (2 ^ h) ((a : ℕ) + 1) < w425379 (w592532 m) (μ / (r α * wd)) d
    · have hP := lt_of_le_of_lt hcc hQ
      have w599816 := lt_of_lt_of_le hQ w646646
      rw [if_pos (eL.mpr (w316332.mpr w599816)), if_pos (w316332.mpr w599816), if_pos (w188036.mpr hP), if_pos (w137746.mpr hQ),
        w389723 hA w976298 hQ.le]
      split_ifs <;> norm_num
    · have w940706 : ¬ w070083 (w592532 m) (2 ^ h) ((a : ℕ) + 1) <
          w425379 (w592532 m) (g.β * Real.exp ((i₀ + 1) * g.η) / (r α * wd)) d := by
        intro h'
        exact hQ (lt_of_lt_of_le h' hM1)
      rw [if_neg (mt w137746.mp hQ), if_neg (mt w279555.mp w940706)]
      by_cases w599816 : w070083 (w592532 m) (2 ^ h) ((a : ℕ) + 1) <
          w425379 (w592532 m) (g.β * Real.exp (i₀ * g.η) / (r α * wd)) d
      · rw [if_pos (eL.mpr (w316332.mpr w599816)), if_pos (w316332.mpr w599816)]
        by_cases hP : w070083 (w592532 m) (2 ^ h) a < w425379 (w592532 m) (μ / (r α * wd)) d
        · rw [if_pos (w188036.mpr hP)]
          simp only [NNReal.coe_one]
          nlinarith [w395743.1, w395743.2]
        · rw [if_neg (mt w188036.mp hP), w255595 hA w976298 (not_lt.mp hP)]
          simp only [NNReal.coe_one]
          norm_num
      · rw [if_neg (fun h' => w599816 (w316332.mp (eL.mp h'))), if_neg (mt w316332.mp w599816)]
        by_cases hP : w070083 (w592532 m) (2 ^ h) a < w425379 (w592532 m) (μ / (r α * wd)) d
        · rw [if_pos (w188036.mpr hP)]
          simp only [NNReal.coe_zero]
          nlinarith [w395743.1, w395743.2]
        · rw [if_neg (mt w188036.mp hP), w255595 hA w976298 (not_lt.mp hP)]
          simp
  · push Not at w069185
    rw [w146186 _ (fun i hi => w400158 hi w069185), if_neg (not_le.mpr w069185),
      zero_mul, zero_add, Finset.sum_eq_zero]
    · rw [← hW, w655687 hT α.isLt w069185 d, zero_div, w278036]
      simp
    · intro i hi
      rw [Set.indicator_of_notMem (w400158 (Finset.mem_Ico.mp hi).2 w069185), zero_mul]

end

end w883580
