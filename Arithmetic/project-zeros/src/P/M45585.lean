module

public import P.M52265

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701
open scoped NNReal

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X]

namespace w907395

variable (S : w907395 𝔏 X) {w668408 : Set (w560912 𝔏)} {Y : Finset (w560912 𝔏)} {P : Finset (w560912 𝔏 × w560912 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem w174561 {y z : w560912 𝔏} (hy : w106374 y) (hz : w106374 z) : w106374 (y ⊞₂ z) := by
  unfold w106374 at *
  rw [w560912.w115079, hy, hz, add_zero]

theorem w820700 : w106374 (0 : w560912 𝔏) := by
  unfold w106374
  have h : (0 : w560912 𝔏) = (0 : ℝ≥0) • (0 : w560912 𝔏) := (w903466.v720974 _).symm
  rw [h, w560912.w064075, NNReal.coe_zero, zero_mul]

theorem w311542 (y : w560912 𝔏) : dist 0 y = w225675 y := by
  have h := w903466.w809199 (0 : w560912 𝔏) y
  rwa [w903466.w305512] at h

theorem w289568 (y z : w560912 𝔏) : w225675 (y ⊞₂ z) ≤ w225675 y + w225675 z := by
  calc w225675 (y ⊞₂ z) = dist 0 (y ⊞₂ z) := (w311542 _).symm
    _ ≤ dist 0 y + dist y (y ⊞₂ z) := dist_triangle _ _ _
    _ = w225675 y + w225675 z := by rw [w311542, w903466.w809199]

theorem w106740 {m m' : X} (hm : m ∈ S.Z) (hm' : m' ∈ S.Z) {y : w560912 𝔏} (hy : w106374 y) :
    |S.b y m - S.b y m'| ≤ w225675 y * dist m m' := by
  have h := S.w200129 m hm m' hm' y 0 hy w820700
  rwa [S.w384365 m hm, S.w384365 m' hm', sub_zero, sub_zero, dist_comm,
    w311542] at h

theorem w465179 {z : w560912 𝔏} (hz : z ∈ w668408) : S.R Λ z ∈ S.w003193 w668408 Λ 2 :=
  Or.inl (Or.inr ⟨Λ, Set.mem_singleton Λ, z, hz, rfl⟩)

theorem w567741 {w z : w560912 𝔏} (hw : w ∈ w668408) (hz : z ∈ w668408) :
    S.R (S.R Λ w) z ∈ S.w003193 w668408 Λ 2 :=
  Or.inr ⟨S.R Λ w, Or.inr ⟨Λ, Set.mem_singleton Λ, w, hw, rfl⟩, z, hz, rfl⟩

theorem v240138.w304287 (hΛ : Λ ∈ S.w053045) (hst : S.v240138 w668408 Y P e ε Λ) (hL : w026761 Y P r)
    (w057948 : w600472 Y r' κ w668408) {A : ℝ≥0} {y u w : w560912 𝔏} (hp : (y, A • u) ∈ P)
    (w088162 : A • w ∈ w668408) :
    dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
  have w138039 : A • u ∈ Y := (hL.2 _ hp).2.1
  have w672495 : w106374 (A • u) := (hL.1 _ w138039).1
  obtain ⟨w486133, w054739, -, hip⟩ := w057948 _ w088162
  have h1 : S.w464261 Λ (A • u) (S.R Λ (A • w)) ≤ e := hst.w152924 _ (S.w465179 w088162) _ w138039
  have h2 := hip _ w138039
  have h3 := neg_abs_le (w530770 (A • u) (A • w))
  have hd : S.w316019 Λ (A • u) (A • w) ≤ e + κ := by
    unfold w316019
    linarith
  have h4 := S.w896518 hΛ w672495 w486133 w054739
  rw [w903466.w658576]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))

theorem v240138.v479243 (hΛ : Λ ∈ S.w053045) (hst : S.v240138 w668408 Y P e ε Λ) (hL : w026761 Y P r)
    (w057948 : w600472 Y r' κ w668408) {y z : w560912 𝔏} (hy : y ∈ Y) (hz : w106374 z) (hzb : w636320 z)
    {t : ℝ≥0} (ht : 0 < t) (w285409 : t • z ∈ w668408) {m : X} (hm : m ∈ S.Z) :
    S.w464261 Λ y m + S.w464261 Λ z m - dist Λ m ^ 2 / (2 * t) - (e + κ) ≤ S.w464261 Λ (y ⊞₂ z) m := by
  have hyc : w106374 y := (hL.1 y hy).1
  obtain ⟨-, -, -, hip⟩ := w057948 _ w285409
  have h := S.w068551 hΛ hyc hz hzb hm ht
  have hg : S.w464261 Λ y (S.R Λ (t • z)) ≤ e := hst.w152924 _ (S.w465179 w285409) y hy
  have hi := neg_abs_le (w530770 y (t • z))
  have w264240 := hip y hy
  have w799057 : S.w316019 Λ y (t • z) ≤ e + κ := by
    unfold w316019
    linarith
  linarith

theorem v240138.w341588 (hΛ : Λ ∈ S.w053045) (hst : S.v240138 w668408 Y P e ε Λ) (hL : w026761 Y P r)
    (w057948 : w600472 Y r' κ w668408) {A : ℝ≥0} {y u w : w560912 𝔏} (hp : (y, A • u) ∈ P) (hu : w106374 u)
    (hw : w106374 w) (w088162 : A • w ∈ w668408) (hκ : 0 ≤ κ) :
    |S.w464261 Λ y (S.R Λ (A • (u ⊞₂ w))) - S.w464261 Λ y (S.R Λ (A • u))| ≤
      r * √(2 * (e + κ)) + ε := by
  have w315501 : y ∈ Y := (hL.2 _ hp).1
  have w138039 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨hyc, hyr⟩ := hL.1 _ w315501
  have w672495 : w106374 (A • u) := (hL.1 _ w138039).1
  obtain ⟨w486133, ⟨a, ha⟩, -, -⟩ := w057948 _ w088162
  have hμ : S.R Λ (A • w) ∈ S.w053045 := S.w964012 Λ hΛ _ w486133 a ha
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.w107474 Λ hΛ _ (w721383 (w174561 hu hw) A)
  have w069185 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.w107474 _ hμ _ w672495
  have hd := hst.w304287 S hΛ hL w057948 hp w088162
  have hlip := S.w106740 hn w069185 hyc
  have hr : 0 ≤ r := (w903466.w603083 _).trans hyr
  have hm : w225675 y * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      r * √(2 * (e + κ)) := mul_le_mul hyr hd dist_nonneg hr
  have hS2 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.w369029 _ (S.w465179 w088162) _ hp
  have h1 := abs_le.mp hlip
  have h2 := abs_le.mp hS2
  unfold w464261
  rw [abs_le]
  constructor <;> linarith

theorem v240138.v121055 (hΛ : Λ ∈ S.w053045) (hst : S.v240138 w668408 Y P e ε Λ) (hL : w026761 Y P r)
    (w057948 : w600472 Y r' κ w668408) {A : ℝ≥0} {ρ : ℝ} {y u z w : w560912 𝔏} (hp : (y, A • u) ∈ P)
    (hu : w106374 u) (hz : w106374 z) (hzb : w636320 z) (hzρ : w225675 z ≤ ρ) (hw : w106374 w)
    (w409265 : w225675 w ≤ ρ) (w088162 : A • w ∈ w668408) {t : ℝ≥0} (ht : 0 < t) (w285409 : t • z ∈ w668408)
    (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    S.w464261 Λ (y ⊞₂ z) (S.R Λ (A • (u ⊞₂ w))) ≤
      S.w464261 Λ y (S.R Λ (A • u)) + S.w464261 Λ z (S.R Λ (A • (u ⊞₂ w))) +
        ((A * ρ + r) ^ 2 / (2 * t) + 4 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ +
          (r + 2 * ρ) * √(2 * (e + κ))) := by
  have w315501 : y ∈ Y := (hL.2 _ hp).1
  have w138039 : A • u ∈ Y := (hL.2 _ hp).2.1
  obtain ⟨a', ha'⟩ : w636320 (A • u) := (hL.2 _ hp).2.2
  obtain ⟨hyc, hyr⟩ := hL.1 _ w315501
  obtain ⟨w672495, w483525⟩ := hL.1 _ w138039
  obtain ⟨w486133, ⟨a, ha⟩, -, w070316⟩ := w057948 _ w088162
  obtain ⟨w103124, ⟨c, hc⟩, w759566, w662370⟩ := w057948 _ w285409
  have hμ : S.R Λ (A • w) ∈ S.w053045 := S.w964012 Λ hΛ _ w486133 a ha
  have w827815 : S.R (S.R Λ (A • w)) (A • u) ∈ S.w053045 := S.w964012 _ hμ _ w672495 a' ha'
  have hμ₂ : S.R (S.R Λ (A • w)) (t • z) ∈ S.w053045 := S.w964012 _ hμ _ w103124 c hc
  have w866065 : Λ ∈ S.Z := S.w270493 hΛ
  have w010825 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.w270493 w827815
  have hn : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := S.w107474 Λ hΛ _ (w721383 (w174561 hu hw) A)
  have hq₁ : S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u) ∈ S.Z := S.w107474 _ hμ₂ _ w672495
  have hq₂ : S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z) ∈ S.Z := S.w107474 _ w827815 _ w103124
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hst.w369029 _ (S.w465179 w088162) _ hp)
  have hr : 0 ≤ r := (w903466.w603083 _).trans hyr
  have hr' : 0 ≤ r' := (w903466.w603083 _).trans w759566
  have hρ : 0 ≤ ρ := (w903466.w603083 _).trans hzρ
  have h1 := S.w068551 w827815 hyc hz hzb w866065 ht
  have h2 : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ≤ A * ρ + r := by
    calc dist (S.R (S.R Λ (A • w)) (A • u)) Λ
        ≤ dist (S.R (S.R Λ (A • w)) (A • u)) (S.R Λ (A • w)) + dist (S.R Λ (A • w)) Λ :=
          dist_triangle _ _ _
      _ = w225675 (A • u) + A * w225675 w := by
          rw [S.w399060 _ hμ _ w672495, S.w399060 Λ hΛ _ w486133, w903466.w889675 A w]
      _ ≤ r + A * ρ := add_le_add w483525 (mul_le_mul_of_nonneg_left w409265 A.2)
      _ = A * ρ + r := add_comm _ _
  have h2' : dist (S.R (S.R Λ (A • w)) (A • u)) Λ ^ 2 / (2 * t) ≤ (A * ρ + r) ^ 2 / (2 * t) := by
    gcongr
  have w304165 : S.w464261 (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e + κ := by
    have g1 : S.w464261 Λ (A • u) (S.R (S.R Λ (A • w)) (t • z)) ≤ e :=
      hst.w152924 _ (S.w567741 w088162 w285409) _ w138039
    have g2 := S.w263376 Λ hΛ (A • u) (A • w) w672495 w486133
    have w731638 := w070316 _ w138039
    have w969539 := neg_abs_le (w530770 (A • u) (A • w))
    unfold w464261 at g1 ⊢
    linarith
  have w221939 := S.w142540 hμ w672495 w103124 ⟨a', ha'⟩ ⟨c, hc⟩ (κ := κ) (e := e + κ)
    (ρ := r' + 1) (w662370 _ w138039) w304165 (by linarith) (by linarith) (by linarith)
  rw [show e + κ + κ = e + 2 * κ by ring] at w221939
  have w799057 : S.w316019 (S.R (S.R Λ (A • w)) (A • u)) y (t • z) ≤
      2 * ε + 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) + κ := by
    have l1 := abs_le.mp (S.w106740 hq₂ hq₁ hyc)
    have w079641 : w225675 y * dist (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
        (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) ≤
        5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by
      rw [dist_comm]
      calc w225675 y * dist (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u))
            (S.R (S.R (S.R Λ (A • w)) (A • u)) (t • z))
          ≤ r * (5 * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ)) := mul_le_mul hyr w221939 dist_nonneg hr
        _ = 5 * r * √(r' + 1) * (e + 2 * κ) ^ (1 / 4 : ℝ) := by ring
    have w166225 : |S.b y (S.R (S.R (S.R Λ (A • w)) (t • z)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.w369029 _ (S.w567741 w088162 w285409) _ hp
    have w285968 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
      hst.w369029 _ (S.w465179 w088162) _ hp
    have w924829 := neg_abs_le (w530770 y (t • z))
    have w568345 := w662370 _ w315501
    have w156463 := abs_le.mp w166225
    have w610893 := abs_le.mp w285968
    unfold w316019 w464261
    linarith
  have hd := hst.w304287 S hΛ hL w057948 hp w088162
  have m1 := abs_le.mp (S.w106740 hn w010825 (w174561 hyc hz))
  have w066881 := abs_le.mp (S.w106740 hn w010825 hz)
  have w894543 : w225675 (y ⊞₂ z) * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      (r + ρ) * √(2 * (e + κ)) :=
    mul_le_mul ((w289568 y z).trans (add_le_add hyr hzρ)) hd dist_nonneg (by linarith)
  have w258653 : w225675 z * dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤
      ρ * √(2 * (e + κ)) := mul_le_mul hzρ hd dist_nonneg hρ
  have w743280 : (r + ρ) * √(2 * (e + κ)) + ρ * √(2 * (e + κ)) = (r + 2 * ρ) * √(2 * (e + κ)) := by
    ring
  have w285968 : |S.b y (S.R (S.R Λ (A • w)) (A • u)) - S.b y (S.R Λ (A • u))| ≤ ε :=
    hst.w369029 _ (S.w465179 w088162) _ hp
  have w610893 := abs_le.mp w285968
  unfold w464261 at h1 ⊢
  linarith

end w907395

end w920300.w196431
