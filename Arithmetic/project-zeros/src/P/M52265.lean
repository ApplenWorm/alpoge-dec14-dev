module

public import P.M07917
public import P.M98851
public import P.M64875

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701
open scoped NNReal

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X]

def w026761 (Y : Finset (w560912 𝔏)) (P : Finset (w560912 𝔏 × w560912 𝔏)) (r : ℝ) : Prop :=
  (∀ y ∈ Y, w106374 y ∧ w225675 y ≤ r) ∧ ∀ p ∈ P, p.1 ∈ Y ∧ p.2 ∈ Y ∧ w636320 p.2

def w600472 (Y : Finset (w560912 𝔏)) (r' κ : ℝ) (w668408 : Set (w560912 𝔏)) : Prop :=
  ∀ z ∈ w668408, w106374 z ∧ w636320 z ∧ w225675 z ≤ r' ∧ ∀ y ∈ Y, |w530770 y z| ≤ κ

namespace w907395

structure v240138 (S : w907395 𝔏 X) (w668408 : Set (w560912 𝔏)) (Y : Finset (w560912 𝔏))
    (P : Finset (w560912 𝔏 × w560912 𝔏)) (e ε : ℝ) (Λ : X) : Prop where
  w152924 : ∀ μ ∈ S.w003193 w668408 Λ 2, ∀ y ∈ Y, S.w464261 Λ y μ ≤ e
  w369029 : ∀ μ ∈ S.w003193 w668408 Λ 2, ∀ p ∈ P, |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε

namespace Choice

open w920300.w196431.w907395.w940265

variable (S : w907395 𝔏 X)

variable {Y : Finset (w560912 𝔏)} {P : Finset (w560912 𝔏 × w560912 𝔏)} {w668408 : Set (w560912 𝔏)} {r r' κ : ℝ}

theorem w220998 (hA : w600472 Y r' κ w668408) {n : X} (hn : n ∈ S.w053045) {y : w560912 𝔏} (hy : y ∈ Y)
    (hyc : w106374 y) {z : w560912 𝔏} (hz : z ∈ w668408) : -κ ≤ S.w464261 n y (S.R n z) := by
  obtain ⟨w100591, -, -, w962052⟩ := hA z hz
  have h1 := S.w263376 n hn y z hyc w100591
  have h2 := (abs_le.mp (w962052 y hy)).1
  simp only [w464261]
  linarith

theorem w743409 (hL : w026761 Y P r) (hA : w600472 Y r' κ w668408) (hκ : 0 ≤ κ) {Λ : X}
    (hΛ : Λ ∈ S.w053045) {μ : X} (hμ : μ ∈ S.w003193 w668408 Λ 2) {y : w560912 𝔏} (hy : y ∈ Y) :
    -(2 * κ) ≤ S.w464261 Λ y μ := by
  have hyc := (hL.1 y hy).1
  rcases w931794 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · simp only [w464261, sub_self]
    linarith
  · linarith [w220998 S hA hΛ hy hyc hz]
  · obtain ⟨w100591, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.w053045 := S.w964012 Λ hΛ z w100591 a ha
    have h1 := w220998 S hA hΛ hy hyc hz
    have h2 := w220998 S hA hn1 hy hyc hw
    simp only [w464261] at h1 h2 ⊢
    linarith

theorem w404065 (hA : w600472 Y r' κ w668408) (hr' : 0 ≤ r') {Λ : X} (hΛ : Λ ∈ S.w053045)
    {μ : X} (hμ : μ ∈ S.w003193 w668408 Λ 2) : dist μ Λ ≤ 2 * r' := by
  rcases w931794 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · rw [dist_self]
    linarith
  · obtain ⟨w100591, -, hzr, -⟩ := hA z hz
    rw [S.w399060 Λ hΛ z w100591]
    linarith
  · obtain ⟨w100591, ⟨a, ha⟩, hzr, -⟩ := hA z hz
    obtain ⟨hwc, -, hwr, -⟩ := hA w hw
    have hn1 : S.R Λ z ∈ S.w053045 := S.w964012 Λ hΛ z w100591 a ha
    have h := dist_triangle (S.R (S.R Λ z) w) (S.R Λ z) Λ
    rw [S.w399060 _ hn1 w hwc, S.w399060 Λ hΛ z w100591] at h
    linarith

theorem w661387 (hL : w026761 Y P r) (hA : w600472 Y r' κ w668408) (hr : 0 ≤ r) (hr' : 0 ≤ r')
    {Λ : X} (hΛ : Λ ∈ S.w053045) {μ : X} (hμ : μ ∈ S.w003193 w668408 Λ 2) {p : w560912 𝔏 × w560912 𝔏} (hp : p ∈ P) :
    |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ r * (2 * r') := by
  have w223311 : ∀ z ∈ w668408, w106374 z ∧ w636320 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have hμB := S.w131108 w223311 hΛ 2 hμ
  obtain ⟨hy, hu, -⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  have hl := w106740 S (S.w107474 μ hμB _ huc) (S.w107474 Λ hΛ _ huc) hyc
  have hd := (S.w786820 μ hμB Λ hΛ _ huc).trans (w404065 S hA hr' hΛ hμ)
  exact hl.trans (mul_le_mul hyr hd dist_nonneg hr)

theorem w363571 (hL : w026761 Y P r) (hA : w600472 Y r' κ w668408) (hr' : 1 ≤ r') {n : X}
    (hn : n ∈ S.w053045) {p : w560912 𝔏 × w560912 𝔏} (hp : p ∈ P) {z : w560912 𝔏} (hz : z ∈ w668408) {e' : ℝ}
    (w681963 : S.w464261 n p.2 (S.R n z) ≤ e') (w614032 : e' + κ ≤ 1) :
    S.b p.1 (S.R n p.2) - (κ + r * (5 * √r' * (e' + κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R n z) p.2) := by
  obtain ⟨hy, hu, w108786⟩ := hL.2 p hp
  obtain ⟨hyc, hyr⟩ := hL.1 _ hy
  have huc := (hL.1 _ hu).1
  obtain ⟨w100591, hzb, hzr, w962052⟩ := hA z hz
  have hnz : S.R n z ∈ S.w053045 := by
    obtain ⟨a, ha⟩ := hzb
    exact S.w964012 n hn z w100591 a ha
  have w247376 : S.R n p.2 ∈ S.w053045 := by
    obtain ⟨a, ha⟩ := w108786
    exact S.w964012 n hn _ huc a ha
  have hd := S.w142540 hn huc w100591 w108786 hzb (w962052 _ hu) w681963 w614032 hzr hr'
  have hl := w106740 S (S.w107474 _ hnz _ huc) (S.w107474 _ w247376 _ w100591) hyc
  have w457901 := S.w263376 _ w247376 p.1 z hyc w100591
  have hip := (abs_le.mp (w962052 _ hy)).1
  have hr0 : 0 ≤ r := (dist_nonneg : (0 : ℝ) ≤ dist p.1 0).trans hyr
  have hm := mul_le_mul hyr hd dist_nonneg hr0
  have hl' := (abs_le.mp hl).1
  linarith

theorem w000269 (hL : w026761 Y P r) (hA : w600472 Y r' κ w668408) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) {e : ℝ} (he : 0 ≤ e) (w406805 : e + 2 * κ ≤ 1) {Λ : X} (hΛ : Λ ∈ S.w053045)
    (hS1 : ∀ μ ∈ S.w003193 w668408 Λ 2, ∀ y ∈ Y, S.w464261 Λ y μ ≤ e) {μ : X} (hμ : μ ∈ S.w003193 w668408 Λ 2)
    {p : w560912 𝔏 × w560912 𝔏} (hp : p ∈ P) :
    S.b p.1 (S.R Λ p.2) - 2 * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R μ p.2) := by
  have hu : p.2 ∈ Y := (hL.2 p hp).2.1
  have huc := (hL.1 _ hu).1
  have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hc0 : 0 ≤ κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hw0))
  have hmono : r * (5 * √r' * (e + κ) ^ (1 / 4 : ℝ)) ≤ r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hr
  have w313712 : ∀ z ∈ w668408, S.b p.1 (S.R Λ p.2) - (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) ≤
      S.b p.1 (S.R (S.R Λ z) p.2) := by
    intro z hz
    have hmem : S.R Λ z ∈ S.w003193 w668408 Λ 2 := Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)
    have h := w363571 S hL hA hr' hΛ hp hz (hS1 _ hmem _ hu) (by linarith)
    linarith
  rcases w931794 S hμ with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, w, hw, rfl⟩
  · linarith
  · linarith [w313712 z hz]
  · obtain ⟨w100591, ⟨a, ha⟩, -⟩ := hA z hz
    have hn1 : S.R Λ z ∈ S.w053045 := S.w964012 Λ hΛ z w100591 a ha
    have h1 := hS1 _ hμ _ hu
    have h2 := w220998 S hA hΛ hu huc hz
    have hg : S.w464261 (S.R Λ z) p.2 (S.R (S.R Λ z) w) ≤ e + κ := by
      simp only [w464261] at h1 h2 ⊢
      linarith
    have h3 := w363571 S hL hA hr' hn1 hp hw hg (by linarith)
    rw [show e + κ + κ = e + 2 * κ by ring] at h3
    linarith [w313712 z hz]

def w102475 (Y : Finset (w560912 𝔏)) (P : Finset (w560912 𝔏 × w560912 𝔏)) (a : ℝ) (n : X) : ℝ :=
  a * ∑ y ∈ Y, S.b y n + ∑ p ∈ P, S.b p.1 (S.R n p.2)

theorem w368057 (hL : w026761 Y P r) {N H a : ℝ} (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hH : 0 ≤ H) (ha : 0 ≤ a) (hr : 0 ≤ r) {n : X} (hn : n ∈ S.w053045) (hb : ∀ y ∈ Y, S.b y n ≤ H) :
    w102475 S Y P a n ≤ a * (N * H) + N * (H + r * r) := by
  have h1 : ∑ y ∈ Y, S.b y n ≤ N * H := by
    calc ∑ y ∈ Y, S.b y n ≤ ∑ _y ∈ Y, H := Finset.sum_le_sum hb
      _ = Y.card * H := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * H := mul_le_mul_of_nonneg_right hY hH
  have h2 : ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ N * (H + r * r) := by
    calc ∑ p ∈ P, S.b p.1 (S.R n p.2) ≤ ∑ _p ∈ P, (H + r * r) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hy, hu, -⟩ := hL.2 p hp
          obtain ⟨hyc, hyr⟩ := hL.1 _ hy
          obtain ⟨huc, w860678⟩ := hL.1 _ hu
          have hl := w106740 S (S.w107474 n hn _ huc) (S.w270493 hn) hyc
          rw [S.w399060 n hn _ huc] at hl
          have hm := mul_le_mul hyr w860678 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
          have w872332 := hb _ hy
          have hl' := (abs_le.mp hl).2
          linarith
      _ = P.card * (H + r * r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (H + r * r) := mul_le_mul_of_nonneg_right hP (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left h1 ha
  simp only [w102475]
  linarith

theorem w743987 (hL : w026761 Y P r) {N a : ℝ} (hP : (P.card : ℝ) ≤ N) (hr : 0 ≤ r) {o : X}
    (ho : o ∈ S.w053045) (w055743 : ∀ y ∈ Y, S.b y o = 0) : -(N * (r * r)) ≤ w102475 S Y P a o := by
  have h1 : ∑ y ∈ Y, S.b y o = 0 := Finset.sum_eq_zero w055743
  have h2 : ∑ _p ∈ P, (-(r * r)) ≤ ∑ p ∈ P, S.b p.1 (S.R o p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hy, hu, -⟩ := hL.2 p hp
    obtain ⟨hyc, hyr⟩ := hL.1 _ hy
    obtain ⟨huc, w860678⟩ := hL.1 _ hu
    have hl := w106740 S (S.w107474 o ho _ huc) (S.w270493 ho) hyc
    rw [S.w399060 o ho _ huc, w055743 _ hy] at hl
    have hm := mul_le_mul hyr w860678 (dist_nonneg : (0 : ℝ) ≤ dist p.2 0) hr
    have hl' := (abs_le.mp hl).1
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right hP (mul_self_nonneg r)
  simp only [w102475]
  rw [h1, mul_zero, zero_add]
  linarith

theorem w149074 (hL : w026761 Y P r) (hA : w600472 Y r' κ w668408) {N a e ε : ℝ}
    (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N) (hN : 1 ≤ N) (hr : 0 ≤ r) (hr' : 1 ≤ r')
    (hκ : 0 ≤ κ) (he : 0 ≤ e) (ha : 0 ≤ a) (w406805 : e + 2 * κ ≤ 1)
    (h1 : 2 * N * r * r' + ε / 2 + 2 * κ * N * a ≤ a * e)
    (h2 : 2 * N * (κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ))) + 2 * κ * N * a ≤ ε / 2)
    {Λ : X} (hΛ : Λ ∈ S.w053045) (hns : ¬ S.v240138 w668408 Y P e ε Λ) :
    ∃ μ ∈ S.w003193 w668408 Λ 2, w102475 S Y P a Λ + ε / 2 ≤ w102475 S Y P a μ := by
  have hdiff : ∀ μ, w102475 S Y P a μ - w102475 S Y P a Λ =
      a * ∑ y ∈ Y, S.w464261 Λ y μ + ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) := by
    intro μ
    simp only [w102475, w464261, Finset.sum_sub_distrib]
    ring
  have w215666 := mul_le_mul_of_nonneg_right hY (by linarith : (0 : ℝ) ≤ 2 * κ)
  have w790720 : 0 ≤ 2 * κ * N * a := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha
  by_cases hS1 : ∀ μ ∈ S.w003193 w668408 Λ 2, ∀ y ∈ Y, S.w464261 Λ y μ ≤ e
  · have hS2 : ¬ ∀ μ ∈ S.w003193 w668408 Λ 2, ∀ p ∈ P,
        |S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)| ≤ ε := fun h => hns ⟨hS1, h⟩
    push_neg at hS2
    obtain ⟨μ, hμ, p0, hp0, hlt⟩ := hS2
    have w800715 := fun p (hp : p ∈ P) => w000269 S hL hA hr hr' hκ he w406805 hΛ hS1 hμ hp
    set c := κ + r * (5 * √r' * (e + 2 * κ) ^ (1 / 4 : ℝ)) with hc
    have hc0 : 0 ≤ c := by
      have hw0 : 0 ≤ (e + 2 * κ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
      exact add_nonneg hκ (mul_nonneg hr (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) hw0))
    have w133564 : 2 * c ≤ 2 * N * c := by nlinarith
    have w619423 : ε < S.b p0.1 (S.R μ p0.2) - S.b p0.1 (S.R Λ p0.2) := by
      rcases lt_abs.mp hlt with h | h
      · exact h
      · have := w800715 p0 hp0
        linarith
    have hs := Finset.single_le_sum
      (f := fun p => S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2) + 2 * c)
      (fun p hp => by have := w800715 p hp; linarith) hp0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hPc := mul_le_mul_of_nonneg_right hP (by linarith : (0 : ℝ) ≤ 2 * c)
    have w101366 : ∑ _y ∈ Y, (-(2 * κ)) ≤ ∑ y ∈ Y, S.w464261 Λ y μ :=
      Finset.sum_le_sum fun y hy => w743409 S hL hA hκ hΛ hμ hy
    rw [Finset.sum_const, nsmul_eq_mul] at w101366
    have w535100 := mul_le_mul_of_nonneg_left w101366 ha
    have w704178 := mul_le_mul_of_nonneg_left w215666 ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith
  · push_neg at hS1
    obtain ⟨μ, hμ, w253539, hy0, hlt⟩ := hS1
    have hs := Finset.single_le_sum (f := fun y => S.w464261 Λ y μ + 2 * κ)
      (fun y hy => by have := w743409 S hL hA hκ hΛ hμ hy; linarith) hy0
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
    have hsP : ∑ _p ∈ P, (-(r * (2 * r'))) ≤
        ∑ p ∈ P, (S.b p.1 (S.R μ p.2) - S.b p.1 (S.R Λ p.2)) :=
      Finset.sum_le_sum fun p hp => by
        have := (abs_le.mp (w661387 S hL hA hr (by linarith) hΛ hμ hp)).1
        linarith
    rw [Finset.sum_const, nsmul_eq_mul] at hsP
    have w895930 := mul_le_mul_of_nonneg_right hP (mul_nonneg hr (by linarith) : (0 : ℝ) ≤ r * (2 * r'))
    have hgs : e - 2 * κ * N ≤ ∑ y ∈ Y, S.w464261 Λ y μ := by linarith
    have w535100 := mul_le_mul_of_nonneg_left hgs ha
    refine ⟨μ, hμ, ?_⟩
    have := hdiff μ
    linarith

end Choice

theorem w499228 (S : w907395 𝔏 X) (o : X) (Y : Finset (w560912 𝔏)) (P : Finset (w560912 𝔏 × w560912 𝔏))
    (w668408 : Set (w560912 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ)
    (ho : o ∈ S.w053045) (hL : w026761 Y P r) (hY : (Y.card : ℝ) ≤ N) (hP : (P.card : ℝ) ≤ N)
    (hA : w600472 Y r' κ w668408) (hH : ∀ n ∈ S.w003193 w668408 o (2 * K), ∀ y ∈ Y, S.b y n ≤ H)
    (w055743 : ∀ y ∈ Y, S.b y o = 0) (hN : 1 ≤ N) (hr : 1 ≤ r) (hr' : 1 ≤ r') (w152520 : 0 ≤ H)
    (hε : 0 < ε) (w316566 : ε ≤ 1) (he : 0 < e) (w741042 : e ≤ (ε / (40 * N * r * r')) ^ 4) (hκ : 0 ≤ κ)
    (hK1 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1)
    (hK2 : (152 : ℝ) * (N * (H + 1) * r * r' / e) ^ (152 : ℝ) ≤ K) :
    ∃ Λ ∈ S.w003193 w668408 o (2 * K), S.v240138 w668408 Y P e ε Λ := by
  obtain ⟨w406805, h1, h2, w619423⟩ := w297768.w259820 hN hr hr' w152520 hε w316566 he w741042 hκ hK1 hK2
  have w223311 : ∀ z ∈ w668408, w106374 z ∧ w636320 z := fun z hz => ⟨(hA z hz).1, (hA z hz).2.1⟩
  have ha0 : 0 ≤ 8 * N * r * r' / e :=
    div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) he.le
  have hr0 : 0 ≤ r := by linarith
  have w920414 : ∀ k ≤ K, (∃ Λ ∈ S.w003193 w668408 o (2 * K), S.v240138 w668408 Y P e ε Λ) ∨
      ∃ Λ ∈ S.w003193 w668408 o (2 * k), Choice.w102475 S Y P (8 * N * r * r' / e) o + k * (ε / 2) ≤
        Choice.w102475 S Y P (8 * N * r * r' / e) Λ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact Or.inr ⟨o, Set.mem_singleton o, by simp⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with h | ⟨Λ, hΛ, hΨ⟩
      · exact Or.inl h
      · by_cases hst : S.v240138 w668408 Y P e ε Λ
        · exact Or.inl ⟨Λ, w940265.w872953 S w668408 o (by omega) hΛ, hst⟩
        · obtain ⟨μ, hμ, w346402⟩ := Choice.w149074 S hL hA hY hP hN hr0 hr' hκ he.le
            ha0 w406805 h1 h2 (S.w131108 w223311 ho _ hΛ) hst
          refine Or.inr ⟨μ, ?_, ?_⟩
          · have h := w940265.w504915 S w668408 hΛ 2 hμ
            rwa [show 2 * k + 2 = 2 * (k + 1) by ring] at h
          · push_cast
            linarith
  rcases w920414 K le_rfl with h | ⟨Λ, hΛ, hΨ⟩
  · exact h
  · exfalso
    have w974735 := Choice.w368057 S hL hY hP w152520 ha0 hr0 (S.w131108 w223311 ho _ hΛ) (hH Λ hΛ)
    have w800715 := Choice.w743987 S hL (a := 8 * N * r * r' / e) hP hr0 ho w055743
    linarith

theorem w986700 : ∃ C : ℝ, 0 < C ∧
    ∀ (S : w907395 𝔏 X) (o : X) (Y : Finset (w560912 𝔏)) (P : Finset (w560912 𝔏 × w560912 𝔏))
      (w668408 : Set (w560912 𝔏)) (N r r' H ε e κ : ℝ) (K : ℕ),
      o ∈ S.w053045 →
      w026761 Y P r → (Y.card : ℝ) ≤ N → (P.card : ℝ) ≤ N → w600472 Y r' κ w668408 →
      (∀ n ∈ S.w003193 w668408 o (2 * K), ∀ y ∈ Y, S.b y n ≤ H) →
      (∀ y ∈ Y, S.b y o = 0) →
      1 ≤ N → 1 ≤ r → 1 ≤ r' → 0 ≤ H → 0 < ε → ε ≤ 1 → 0 < e →
      e ≤ (ε / (40 * N * r * r')) ^ 4 → 0 ≤ κ →
      C * (N * (H + 1) * r * r' / e) ^ C * ((K + 1) * κ ^ (1 / 4 : ℝ)) ≤ 1 →
      C * (N * (H + 1) * r * r' / e) ^ C ≤ K →
      ∃ Λ ∈ S.w003193 w668408 o (2 * K), S.v240138 w668408 Y P e ε Λ :=
  ⟨152, by norm_num, fun S o Y P w668408 N r r' H ε e κ K ho hL hY hP hA hH w055743 hN hr hr' w152520 hε w316566 he
    w741042 hκ hK1 hK2 => w499228 S o Y P w668408 N r r' H ε e κ K ho hL hY hP hA hH w055743 hN hr hr' w152520
    hε w316566 he w741042 hκ hK1 hK2⟩


end w907395

end w920300.w196431

