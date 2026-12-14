module

public import P.M45585

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w903466 w357961.w080701
open scoped NNReal

variable {𝔏 : Type*} [w694147 𝔏] {X : Type*} [MetricSpace X]

namespace w907395

variable (S : w907395 𝔏 X) {w668408 : Set (w560912 𝔏)} {Y : Finset (w560912 𝔏)} {P : Finset (w560912 𝔏 × w560912 𝔏)}
  {e ε κ r r' : ℝ} {Λ : X}

theorem v240138.drop (hΛ : Λ ∈ S.w053045) (hst : S.v240138 w668408 Y P e ε Λ) (hL : w026761 Y P r)
    (w057948 : w600472 Y r' κ w668408) {A : ℝ≥0} {u z w : w560912 𝔏} (w020695 : A • u ∈ Y) (hu : w106374 u)
    (hz : z ∈ w668408) (hw : w106374 w) (w088162 : A • w ∈ w668408) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.w464261 Λ z (S.R Λ (A • (u ⊞₂ w))) - S.w464261 Λ z (S.R Λ (A • w))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) := by
  have hcb : ∀ p q : w560912 𝔏, w106374 p → w106374 q → w106374 (p ⊞₂ q) := by
    intro p q hp hq
    have h1 := w903466.w828581 (w560912.const (1 : ℝ) : w560912 𝔏) p q
    have h2 := w903466.w828581 (w560912.const (-1 : ℝ) : w560912 𝔏) p q
    simp only [w560912.w120078] at h1 h2
    unfold w106374 at hp hq ⊢
    exact le_antisymm (by linarith) (by linarith)
  obtain ⟨w776505, -⟩ := hL
  obtain ⟨w672495, -⟩ := w776505 _ w020695
  obtain ⟨w100591, -, hzr, w153730⟩ := w057948 z hz
  obtain ⟨w486133, w054739, -, w092995⟩ := w057948 _ w088162
  have hr' : 0 ≤ r' := (w903466.w603083 z).trans hzr
  have hn1 : S.R Λ (A • w) ∈ S.w003193 w668408 Λ 1 := Or.inr ⟨Λ, Set.mem_singleton _, A • w, w088162, rfl⟩
  have hn2 : S.R Λ (A • w) ∈ S.w003193 w668408 Λ 2 := Or.inl hn1
  have w273241 : S.R (S.R Λ (A • w)) z ∈ S.w003193 w668408 Λ 2 :=
    Or.inr ⟨S.R Λ (A • w), hn1, z, hz, rfl⟩
  obtain ⟨a, ha⟩ := w054739
  have hnB : S.R Λ (A • w) ∈ S.w053045 := S.w964012 Λ hΛ _ w486133 a ha
  have w598599 := (abs_le.mp (w092995 _ w020695)).1
  have w471447 : |w530770 (A • u) z| ≤ κ := w153730 _ w020695
  have hg1 : S.w464261 (S.R Λ (A • w)) (A • u) (S.R (S.R Λ (A • w)) z) ≤ e + κ := by
    have h1 := hst.w152924 _ w273241 _ w020695
    have h2 := S.w263376 Λ hΛ (A • u) (A • w) w672495 w486133
    unfold w464261 at h1 ⊢
    linarith
  have hswap := S.w076100 hnB w672495 w100591 w471447 hg1 (by linarith)
    (by linarith : w225675 z ≤ r' + 1) (by linarith : (1 : ℝ) ≤ r' + 1)
  have w789554 : e + κ + κ = e + 2 * κ := by ring
  rw [w789554] at hswap
  have w800715 := S.w263376 _ hnB z (A • u) w100591 w672495
  have w872969 : -κ ≤ w530770 z (A • u) := by
    rw [w903466.w044525]
    exact (abs_le.mp w471447).1
  have w046396 : A • (u ⊞₂ w) = A • u ⊞₂ A • w := w903466.w658576 A u w
  have w799057 : S.w316019 Λ (A • u) (A • w) ≤ e + κ := by
    have h1 := hst.w152924 _ hn2 _ w020695
    unfold w316019
    linarith
  have w469865 := S.w896518 hΛ w672495 w486133 ⟨a, ha⟩
  rw [← w046396] at w469865
  have hd : dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ≤ √(2 * (e + κ)) := by
    calc _ = √(dist (S.R Λ (A • (u ⊞₂ w))) (S.R (S.R Λ (A • w)) (A • u)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ √(2 * (e + κ)) := Real.sqrt_le_sqrt (by linarith)
  have hm1 : S.R Λ (A • (u ⊞₂ w)) ∈ S.Z := by
    apply S.w107474 Λ hΛ
    rw [w046396]
    exact hcb _ _ w672495 w486133
  have w304552 : S.R (S.R Λ (A • w)) (A • u) ∈ S.Z := S.w107474 _ hnB _ w672495
  have hlip := S.w200129 _ hm1 _ w304552 z 0 w100591 w560912.w745794
  rw [S.w384365 _ hm1, S.w384365 _ w304552, sub_zero, sub_zero] at hlip
  have w667311 : |S.b z (S.R Λ (A • (u ⊞₂ w))) - S.b z (S.R (S.R Λ (A • w)) (A • u))| ≤
      r' * √(2 * (e + κ)) :=
    hlip.trans (mul_le_mul hzr hd dist_nonneg hr')
  have hpos : 0 ≤ 2 * (r' + 1) * √(e + 2 * κ) :=
    mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.sqrt_nonneg _)
  have hsq : 0 ≤ r' * √(2 * (e + κ)) := mul_nonneg hr' (Real.sqrt_nonneg _)
  unfold w464261 at hswap ⊢
  rw [abs_le] at w667311 ⊢
  constructor <;> linarith [w667311.1, w667311.2]

end w907395

end w920300.w196431
