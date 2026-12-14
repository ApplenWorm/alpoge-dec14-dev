import P.M44110
import P.M10674
import P.M88122
import P.M00188
import P.M78089

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w274531
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

section w953472
variable {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n)

theorem w727060 {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.w953472 m q) (h' : S.w953472 m' q') :
    S.w953472 (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
    exact_mod_cast Finset.card_union_le B B'
  linarith

theorem w398600 {m : ℝ} {q : Nat.Primes → Prop} (h : S.w953472 m q) (hlt : m < S.W.card) :
    ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra w713276
  push_neg at w713276
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact w713276 P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith

end w953472

theorem w993166 : w977691 := by
  intro _ _ w703352 A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := w703352 S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : w369767 (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.w420401 P (y ⊞₂ y')) (S.ζ P E (a + b)) ≤ _
  rw [(S.w870895 P hP).add E a b hU]
  exact t

theorem w111424 : w892778 := by
  intro _ _ w733793 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := w398600 S (w727060 S h hF) hlt
  have hd : dist (A.w420401 P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : w369767 (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := w733793 S P E a a hP hU
  have hm : (S.ζ P E a).v463997 = 0 := (S.w870895 P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |w225675 x - w225675 z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← v746865.w466093 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.w420401 P y.w219048 = (A.w420401 P y).w219048 := by
      rw [show y.w219048 = y.v933416 (-y.v463997) from rfl, v746865.w997375, ← v746865.w194888 P y]
      rfl
    have hz : (S.ζ P E a).w219048 = S.ζ P E a := by
      rw [show (S.ζ P E a).w219048 = (S.ζ P E a).v933416 (-(S.ζ P E a).v463997) from rfl, hm, neg_zero]
      simp
    rw [← v746865.w466093 P y.w219048, hc, ← hn, ← hz]
    exact (key _ _).trans ((w560912.w473092 (L := (A.res P).M.Sub Unit)
        (A.res P).mass _ _).trans hd)
  · have t := w560912.w869930 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.w420401 P y)
        (S.ζ P E a)
    rw [v746865.w194888, hm, sub_zero] at t
    exact t.trans hd

theorem w813843 : w428075 := by
  intro _ _ w351038 w733793 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    w398600 S (w727060 S (w727060 S (w727060 S h h') hF) (w351038 S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.w420401 P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.w420401 P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : w369767 (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, w152636⟩ := w733793 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := w733793 S P E b a hP hU
  have w994276 : dist (A.w420401 P y) (A.w420401 P y') ≤ dist y y' := by
    simpa using (v746865.w586893 (A := A) P).dist_le_mul y y'
  have w641870 := v746865.w191662 (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.w420401 P y) (A.w420401 P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← w152636]
    have w674330 := w366186 (A.w420401 P y) (A.w420401 P y') (S.ζ P E b)
    have w399631 := w366186 (S.ζ P E b) (A.w420401 P y) (S.ζ P E a)
    rw [w044525 (S.ζ P E b) (A.w420401 P y), w044525 (S.ζ P E b) (S.ζ P E a), hnb] at w399631
    rw [v746865.w466093] at w674330
    have hg : 0 ≤ w113447 S b 0 := Real.sqrt_nonneg _
    have m1 : w225675 y * dist (A.w420401 P y') (S.ζ P E b) ≤ e' * w225675 y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (w603083 _)
    have w066881 : w113447 S b 0 * dist (A.w420401 P y) (S.ζ P E a) ≤ e * w113447 S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have w630743 := abs_le.1 w674330
    have w367541 := abs_le.1 w399631
    rw [abs_le]
    constructor <;> linarith [w630743.1, w630743.2, w367541.1, w367541.2]

end w439130.E.v208099.w727035.w274531
