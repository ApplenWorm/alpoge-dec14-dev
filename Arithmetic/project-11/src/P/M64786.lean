import P.M14673
import P.M98738
import P.M00188
import P.M78089
import P.M69642

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w982958

open w357961 w357961.w075803 w903466

section w769903

variable {A : v746865} {d : v622112 A} {n : ℕ} {S : w361980 d n} {σ : Type} [Fintype σ] [DecidableEq
    σ]

private theorem w730081 {P : Nat.Primes} (hP : P ∈ S.w473136)
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hU : w369767 fun ω α => E α ω) {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} (hd : dist (A.w420401 P y) (S.w515110 P E a) ≤ e) : |y.v463997| ≤ e := by
  have h := w560912.w869930 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.w420401 P y)
    (S.w515110 P E a)
  rw [v746865.w194888, (S.w026591 P hP).mean E a hU, sub_zero] at h
  exact h.trans hd

private theorem w604825 {Z : σ → w226370} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' p m m' m'' : ℝ} (h : w660772 S Z a y e p m)
    (h' : w660772 S Z b y' e' p m') (hy : S.w623600 y) (hy' : S.w623600 y')
    (hF : w505523 S Z p m'') (hlt : m + m' + m'' + S.w068945 < S.w473136.card) :
    ∃ P ∈ S.w473136, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun ω α => E α ω) ∧
      dist (A.w420401 P y) (S.w515110 P E a) ≤ e ∧ dist (A.w420401 P y') (S.w515110 P E b) ≤ e' ∧
      dist y y' ≤ dist (A.w420401 P y) (A.w420401 P y') + S.w675907 ∧
      w530770 (A.w420401 P y) (A.w420401 P y') ≤ w530770 y y' + S.w675907 ^ 2 / 2 := by
  have hM := w159718 S _ _ _ _ (w159718 S _ _ _ _ (w159718 S _ _ _ _ h h') hF)
    (w635890 S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := w612237 S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩

end w769903

def w916049 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    w660772 S Z a y e p m → w660772 S Z b y' e' p m' → S.w623600 y → S.w623600 y' →
    w660772 S Z (a + b) (y ⊞₂ y') (e + e' + S.w675907) p (m + m' + S.w068945)

theorem w817825 : w916049 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := w375096 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  change dist (A.w420401 P (y ⊞₂ y')) (S.w515110 P E (a + b)) ≤ _
  rw [(S.w026591 P hP).add E a b hE.1]
  exact hT P hP w982678 E hE

def w206932 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    w660772 S Z a y e p m → w660772 S Z b y' e' p m' → S.w623600 y → S.w623600 y' →
        w505523 S Z p m'' →
    m + m' + m'' + S.w068945 < S.w473136.card →
    |dist y y' - w530450 S a b| ≤ e + e' + S.w675907 ∧
      |w530770 y y' - w028521 S (fun x => (a x : ℝ)) fun x =>
               (b x : ℝ)| ≤ e * w530450 S b 0 + e' * w225675 y + S.w675907 ^ 2 / 2

theorem w241838 : w206932 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := w604825 h h' hy hy' hF hlt
  obtain ⟨hdist, -, w156420⟩ := w509105 S P E a b hP hU
  have hnb := (w509105 S P E b a hP hU).2.1
  have hlip : dist (A.w420401 P y) (A.w420401 P y') ≤ dist y y' := by
    simpa using (v746865.w586893 P).dist_le_mul y y'
  have w808304 := v746865.w191662 P y y'
  constructor
  · have q := dist_dist_dist_le (A.w420401 P y) (A.w420401 P y') (S.w515110 P E a) (S.w515110 P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (w366186 (A.w420401 P y) (A.w420401 P y') (S.w515110 P E b))
    have i₂ := abs_le.1 (w366186 (S.w515110 P E b) (A.w420401 P y) (S.w515110 P E a))
    rw [w044525 (S.w515110 P E b), w044525 (S.w515110 P E b), hnb] at i₂
    rw [v746865.w466093] at i₁
    have m₁ : w225675 y * dist (A.w420401 P y') (S.w515110 P E b) ≤ e' * w225675 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (w603083 _)
    have m₂ : w530450 S b 0 * dist (A.w420401 P y) (S.w515110 P E a) ≤ e * w530450 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← w156420, abs_le]
    generalize S.w675907 ^ 2 / 2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]

def w681433 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    w660772 S Z a y e p m → w505523 S Z p m'' → m + m'' < S.w473136.card →
    |w225675 y - w530450 S a 0| ≤ e ∧ |w225675 y.w219048 - w530450 S a 0| ≤ e ∧ |y.v463997| ≤ e

theorem w849009 : w681433 := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := w612237 S _ _ (w159718 S _ _ _ _ h hF) hlt
  have hd : dist (A.w420401 P y) (S.w515110 P E a) ≤ e := hT E hE
  have hn := (w509105 S P E a a hP hE.1).2.1
  have hm : (S.w515110 P E a).v463997 = 0 := (S.w026591 P hP).mean E a hE.1
  have hyc : A.w420401 P y.w219048 = (A.w420401 P y).w219048 := by
    rw [show y.w219048 = y.v933416 (-y.v463997) from rfl, v746865.w997375, ← v746865.w194888 P y]
    rfl
  have w745958 : (S.w515110 P E a).w219048 = S.w515110 P E a := by
    rw [show (S.w515110 P E a).w219048 = (S.w515110 P E a).v933416 (-(S.w515110 P E a).v463997) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, w730081 hP hE.1 hd⟩
  · rw [← v746865.w466093 P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← v746865.w466093 P y.w219048, hyc, ← hn, ← w745958]
    exact (abs_dist_sub_le _ _ 0).trans
      ((w560912.w473092 (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)

def w935447 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    w660772 S Z a y e p m → w660772 S Z b y' e' p m' → S.w623600 y → S.w623600 y' →
        w505523 S Z p m'' →
    m + m' + m'' + S.w068945 < S.w473136.card →
    |w530770 y.w219048 y'.w219048 - w028521 S (fun x => (a x : ℝ)) fun x =>
             (b x : ℝ)| ≤ e * w530450 S b 0 + e' * w225675 y + S.w675907 ^ 2 / 2 + e * e'

theorem w459875 : w935447 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (w241838 S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := w604825 h h' hy hy' hF hlt
  have w895458 := w730081 hP hU d₁
  have w728137 := abs_le.1 <| (abs_mul y.v463997 y'.v463997).trans_le <|
    mul_le_mul w895458 (w730081 hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans w895458)
  rw [w560912.w401340 (show w357961.v296260 (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.w675907 ^ 2 / 2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, w728137.1, w728137.2]

end w403962.w982958
