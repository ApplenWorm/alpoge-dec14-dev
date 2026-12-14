import P.M14276
import P.M78089
import P.M19127
import P.M69696
import P.M82282
import P.M09622
import P.M78848
import P.M07387
import P.M65838
import P.M99878
import P.M59505
import P.M10674
import P.M44023

open scoped NNReal
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466

private theorem w235173 {L : Type*} [w694147 L] (u v : w560912 L) : u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523,
    w903466.w661912, w560912.w028171, w560912.w115079, neg_add_rev]

private theorem w443053 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (e0 : 0 ≤ e)
    (e1 : e ≤ 1) (w450000 : 0 ≤ k) (δ0 : 0 ≤ δ) (w291978 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s))
    (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have w573381 : v ≤ a + k * e := by nlinarith [mul_nonneg w450000 e0, mul_le_mul_of_nonneg_left hcs w450000]
  have w759457 : k * e ≤ k := mul_le_of_le_one_right w450000 e1
  have w441559 : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have w527969 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem w081626 {A : v746865} (d : v622112 A) {C J δ X Y : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {x : A.M.F} {T : A.M.Sub Unit} {R k : ℕ} (hC : d.w292158 C) (hR : 1 ≤ R)
    (hk : k ≤ R) (hx : A.w152852 x) (hxR : w904492.w327685 x R) (hT : A.v968609 T)
    (hΛ : (A.pl q).w907786 Λ = 0) (hp : (A.pl q).w907786 p = 0) (w513829 : 0 ≤ J) (hδ : 0 ≤ δ)
    (hdist : Real.log (q : ℕ) * dist p Λ ≤ J * (w225675 x.w219048 + δ))
    (w815496 : Real.log (q : ℕ) * (A.pl q).b x Λ + J * w530770 x.w219048 x.w219048 - δ * J * w225675 x.w219048 ≤
      Real.log (q : ℕ) * (A.pl q).b x p)
    (hX : -w620020.w680012 d q Λ (x ⊞₂ (k : ℝ≥0) • w560912.v777704 T) ≤ X) (hY :
        w620020.w680012 d q Λ x ≤ Y) :
    k * w620020.w653858 d q p T ≤ X + Y + C * R * Real.log (2 * R) +
      J * (k * w530770 (w560912.v777704 T).w219048 x.w219048 + (k : ℝ) ^ 2 / 2 + δ * (2 * w225675 x.w219048 + k)) := by
  rw [w206583] at w815496
  set V := x ⊞₂ (k : ℝ≥0) • w560912.v777704 T
  have hIR : w904492.w327685 ((k : ℝ≥0) • w560912.v777704 T) R :=
    ((w075803.w885143.w211319 T).smul k).mono (by simpa using hk)
  have w046396 := (w620020.w805959.w502595 A d q p hp).2 C x _ R hC hR hx ((v746865.w152852.v777704
      hT).smul _) hxR hIR
  rw [(w620020.w805959.w502595 A d q p hp).1 T (k : ℝ≥0), NNReal.coe_natCast] at w046396
  have hlip := (abs_le.1 ((w620020.w805959.lipschitz A d q p Λ hp hΛ).2.1 V)).1
  have hxp : w620020.w680012 d q p x = w620020.w680012 d q Λ x + Real.log q * ((A.pl
      q).b x Λ - (A.pl q).b x p) := by
    unfold w620020.w680012; ring
  have e1 : w225675 (w560912.v777704 T).w219048 ≤ 1 := by
    simpa using w339620.w257955 (w075803.w885143.w211319 (M := A.M) T)
  have w291978 : w225675 V.w219048 ^ 2 = w225675 x.w219048 ^ 2 + (k : ℝ) ^ 2 * w225675 (w560912.v777704 T).w219048 ^ 2 +
      2 * ((k : ℝ) * w530770 (w560912.v777704 T).w219048 x.w219048) := by
    rw [← w235173, w560912.w500733, w909958, w889675, w659468, w044525 x.w219048,
      NNReal.coe_natCast, mul_pow]
  have hcs : w530770 (w560912.v777704 T).w219048 x.w219048 ≤ w225675 (w560912.v777704 T).w219048 * w225675 x.w219048 :=
    (le_abs_self _).trans (w248048 _ _)
  have key := mul_le_mul_of_nonneg_left (w443053 (w603083 _)
    (w603083 _) e1 (Nat.cast_nonneg k) hδ w291978 hcs) w513829
  have w672845 := mul_le_mul_of_nonneg_left hdist (w603083 V.w219048)
  linarith

private theorem w050252 {A : v746865} (g : w354531) (T : A.M.Sub Unit) :
    A.tow058570.v481252 g (w560912.v777704 T) = w560912.v777704 (w620020.w861925 A g T) := by
  refine w560912.ext (funext fun a => ?_)
  rw [A.tow058570.w372066]
  simp only [w560912.w340612]
  split_ifs <;> simp [w620020.w861925]

private theorem w221995 {A : v746865} (g : w354531) (y : A.M.F) :
    A.tow058570.v481252 g y.w219048 = (A.tow058570.v481252 g y).w219048 := by
  change A.tow058570.v481252 g (y.v933416 (-y.v463997)) =
    (A.tow058570.v481252 g y).v933416 (-(A.tow058570.v481252 g y).v463997)
  rw [A.tow058570.w136304, A.tow058570.w882102]

private theorem w955783 {A : v746865} (g : w354531) (S : A.M.Sub Unit) :
    w620020.w861925 A g (w620020.w861925 A g⁻¹ S) = S := by
  simp only [w620020.w861925]
  rw [← A.act.mul g g⁻¹ Unit S, mul_inv_cancel, A.act.one]

theorem w443944 {A : v746865} (d : v622112 A) {J c w094317 eL eg : ℝ} {q : Nat.Primes}
    {Λ p : A.X q} {g : w354531} {x x' : A.M.F} {S K : A.M.Sub Unit} (hS : A.v968609 S) (hK : A.v968609 K)
    (hp : (A.pl q).w907786 p = 0) (w513829 : 0 ≤ J) (hSK : (S ⊔ K) ⊓ x.step c ≤ K) (w268958 : S ≤ x'.step 0)
    (hU : ∀ T, T = S ⊔ K ∨ T = S ⊓ K → w620020.w653858 d q p T ≤ J * w530770 (w560912.v777704 T).w219048 x.w219048
        + w094317)
    (hL : ∀ T, w620020.w653858 d q Λ T + J * w530770 (w560912.v777704 T).w219048 x.w219048 - eL ≤
        w620020.w653858 d q p T)
    (hg : Real.log (q : ℕ) * dist (g • p) p ≤ eg) :
    w620020.w695190 A q S K ≤ J * c * w919496.rel S K - w620020.w653858 d q (g • Λ) S -
        w620020.w653858 d q Λ K + 4 + 2 * w094317 +
      2 * eL + eg + J * (dist (g • x) x + 2 * dist x x') := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have w962639 := w955783 g S
  have hS' : A.v968609 (w620020.w861925 A g⁻¹ S) := hS.v089970 g⁻¹
  have hsup := (w620020.w805959.w855317 A d q p S K hS hK).2
  have w417123 := (w620020.w805959.w096544 A d q g p).2.1 _ hS'
  have w117635 := (w620020.w805959.w096544 A d q g Λ).2.1 _ hS'
  rw [w962639] at w417123 w117635
  have hgp : (A.pl q).w907786 (g • p) = 0 := by rw [(A.w713460 q g p).1]; exact hp
  have t2 := (abs_le.1 ((w620020.w805959.lipschitz A d q (g • p) p hgp hp).1 S)).2
  have e1 (T : A.M.Sub Unit) : w530770 (w560912.v777704 T).w219048 x.w219048 = w530770 (w560912.v777704 T) x - val T * x.v463997 := by
    rw [w560912.w401340 hm, w560912.w489059]
  have w459056 : w530770 (w560912.v777704 (w620020.w861925 A g⁻¹ S)).w219048 x.w219048 = w530770 (w560912.v777704 S) (g • x) - val S
      * x.v463997 := by
    rw [← A.tow058570.w808764 g, w221995, w221995, w050252, w962639, w560912.w401340 hm, w560912.w489059,
      A.tow058570.w882102]
    rfl
  have w557086 := w560912.w493756 (le_sup_right : K ≤ S ⊔ K) hSK
  have w576080 := w560912.w780691 (inf_le_left : S ⊓ K ≤ S) w268958
  have n1 := w000746 (w560912.v777704 S) x' x
  have w570428 := w000746 (w560912.v777704 (S ⊓ K)) x x'
  have w074350 := w000746 (w560912.v777704 S) x (g • x)
  have w747348 := w357961.w080701.w936444.w345654 hm S
  have w583709 := w357961.w080701.w936444.w345654 hm (S ⊓ K)
  have d1 : w225675 (w560912.v777704 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg w747348
  have d2 : w225675 (w560912.v777704 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg w583709
  have d3 : w225675 (w560912.v777704 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg w747348
  have w245098 : val (S ⊔ K) * x.v463997 + val (S ⊓ K) * x.v463997 = val S * x.v463997 + val K * x.v463997 := by
    rw [← add_mul, ← add_mul, w919496.w391512]
  have hB : w530770 (w560912.v777704 (S ⊔ K)).w219048 x.w219048 + w530770 (w560912.v777704 (S ⊓ K)).w219048 x.w219048 -
      w530770 (w560912.v777704 K).w219048 x.w219048 - w530770 (w560912.v777704 (w620020.w861925 A g⁻¹ S)).w219048 x.w219048 ≤
      c * w919496.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, w459056, w919496.w759258 S K]
    linarith
  linarith [mul_le_mul_of_nonneg_left hB w513829, hU (S ⊔ K) (Or.inl rfl), hU (S ⊓ K) (Or.inr rfl),
    hL K, hL (w620020.w861925 A g⁻¹ S)]

end w403962.w816080
