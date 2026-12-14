module
public import P.M40518
import P.M86432
import P.M87874

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961
namespace w982506
open w903466 v746865 w904492 v747052.Sub
variable {A : v746865} {k : ℕ} (E : w494126 A k) {P : Nat.Primes} {E' E'' : v999155 (A.res P).M k}

theorem w184832 (h : E.w540751 P E') (h' : E.w540751 P E'') : E' = E'' := by
  obtain ⟨hg, hz, hR⟩ := h
  obtain ⟨hg', hz', hR'⟩ := h'
  cases E'
  cases E''
  congr
  exacts [funext fun v => (hg v).trans (hg' v).symm, funext fun v => (hz v).trans (hz' v).symm,
    hR.trans hR'.symm]

private theorem w375577 {K : Type} [Field K] {M : w322504.{0} K} {z : M.F} {r : ℕ} (h : w327685 z r) :
    z.v804745 r := by
  obtain ⟨hc, hlo, hhi⟩ := h
  refine ⟨fun a ha => eq_top_iff.2 (hlo.ge.trans (z.anti ha)), fun a ha => eq_bot_iff.2 ?_⟩
  have hr : (r : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [hc a, ← hhi]
  exact z.anti (by exact_mod_cast hr)

theorem w359437 (h : E.w540751 P E') : E'.w492462 = E.w492462 := by simp only [w904492.v999155.w492462, h.2.2]

theorem w773459 (h : E.w540751 P E') {p : ℤ × ℤ} (hp : E'.w932892 (p.1, p.2)) : E.w932892 (v385319 p) := by
  obtain ⟨hp0, w618899⟩ := hp
  refine ⟨fun h0 => hp0 ?_, fun v w573381 => w618899 v ?_⟩
  · simp only [v385319, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, Int.cast_eq_zero] at h0
    simp [h0.1, h0.2]
  · simp only [w904492.v999155.v957874, v385319, E.cast v, w837720, Matrix.map_apply] at w573381
    have hu : E.w858857 v 0 0 * p.1 + E.w858857 v 0 1 * p.2 = 0 := by exact_mod_cast w573381
    simp only [w904492.v999155.v957874, h.1 v, w837720, Matrix.map_apply]
    exact_mod_cast congrArg (Int.cast : ℤ → w637941 P) hu

def w316019 (E' : v999155 (A.res P).M k) (e : ℕ) : ℝ := w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)

theorem w992500 (h : E.w540751 P E') (e : ℕ) : 0 ≤ w316019 E E' e :=
  sub_nonneg.2 (by simpa [A.w884336] using w322504.w168669 (w864523 E h e))

open Classical in
def w336717 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.w540751 P E' then ∑ j ∈ Finset.range (2 * E.w492462), w316019 E h.choose (j + 1) else 0

theorem w986369 (h : E.w540751 P E') : w336717 E P = ∑ j ∈ Finset.range (2 * E.w492462), w316019 E E' (j + 1) := by
  have hex : ∃ E'', E.w540751 P E'' := ⟨E', h⟩
  rw [w336717, dite_eq_left hex, w184832 E hex.choose_spec h]

theorem w810437 (P : Nat.Primes) : 0 ≤ w336717 E P := by
  unfold w336717
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => w992500 E h.choose_spec (j + 1), le_rfl]

theorem w099896 (d : v622112 A) (P : Nat.Primes) :
    w336717 E P ≤ ∑ j ∈ Finset.range (2 * E.w492462), A.w884184 P (v924429 E (j + 1)) (v073241 E (j + 1)) := by
  unfold w336717
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => w813951 E d h.choose_spec (j + 1),
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem w877675 (h : E.w540751 P E') {p : ℚ × ℚ} {p' : w637941 P × w637941 P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    w225675 (E'.v565840.v892529 p') ^ 2 = w225675 (E.v565840.v892529 p) ^ 2 + 2 * w336717 E P := by
  have hE := E.w584842 hp
  have w745764 := E'.w584842 hp'
  simp only [w359437 E h, h.2.1, v746865.w194888, (A.res P).mass] at w745764
  rw [A.mass] at hE
  simp only [w986369 E h, w316019, Finset.sum_sub_distrib]
  linarith

theorem w236813 (h : E.w540751 P E') (p : ℤ × ℤ) (e : ℕ) :
    w919496.rel ((E'.w915440 e).map (w781849 ((p.1 : w637941 P), (p.2 : w637941 P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.w915440 e).map (w781849 (v385319 p) e))) ≤ w316019 E E' e := by
  have hq : w837720 ℚ (w781849 p e) = w781849 (v385319 p) e := w805920 (Int.castRingHom ℚ) p e
  have hK : w837720 (w637941 P) (w781849 p e) = w781849 ((p.1 : w637941 P), (p.2 : w637941 P)) e :=
    w805920 (Int.castRingHom (w637941 P)) p e
  rw [← hq, ← hK]
  refine (w919496.w895721 _ (A.w738573 P _ _).1).trans ?_
  rw [← w322504.w377411]
  refine (ENNReal.toReal_mono (w322504.w306537 _ _) (w924590.w112482 _ _ _ _)).trans_eq ?_
  rw [w322504.w462199 (w864523 E h e), A.w884336]
  rfl

theorem w423134 {K : Type} [Field K] {M : w322504.{0} K} (D : v999155 M k) {p : K × K} (hp : D.w932892 p) (j : ℕ) :
    (D.v892529 p).step (D.w492462 - j) = (D.w915440 (j + 1)).map (w781849 p (j + 1)) := by
  have hc : ⌈((D.w492462 : ℝ) - j)⌉ = (D.w492462 : ℤ) - j := by
    exact_mod_cast Int.ceil_intCast ((D.w492462 : ℤ) - j)
  rw [w904492.v999155.w542641 D hp, show D.v498322 (D.w492462 - j) = j + 1 by simp only [w904492.v999155.v498322, hc]; omega]

theorem w284318 (h : E.w540751 P E') {p : ℤ × ℤ} (hp' : E'.w932892 (p.1, p.2)) :
    dist (A.w420401 P (E.v892529 (v385319 p))) (E'.v892529 (p.1, p.2)) ^ 2 ≤ 4 * E.w492462 * w336717 E P := by
  have hoff := w773459 E h hp'
  have w181890 := w359437 E h
  have hxl : w327685 (E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P))) E.w492462 :=
    w181890 ▸ E'.w775319 hp' ▸ E'.w093978 hp'.1
  have w352298 : w327685 (A.w420401 P (E.v892529 (v385319 p))) E.w492462 :=
    E.w775319 hoff ▸ v746865.w267651 P (E.w093978 hoff.1)
  have w850081 : w560912.v463997 (E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P))) =
      w560912.v463997 (A.w420401 P (E.v892529 (v385319 p))) := by
    rw [v746865.w194888, ← E.w775319 hoff, E.w818702 hoff.1, ← E'.w775319 hp',
      E'.w818702 hp'.1]
    simp only [h.2.1, v746865.w194888]
  have hxw := w375577 hxl
  have hyw := w375577 w352298
  set x := E'.v892529 ((p.1 : w637941 P), (p.2 : w637941 P))
  set y := A.w420401 P (E.v892529 (v385319 p)) with hy
  have hsum : ∫ a, w919496.rel (x.step a) (y.step a) ≤ w336717 E P := by
    have w113729 := w095602 (f := fun a => w919496.rel (x.step a) (y.step a)) one_pos
      (r := E.w492462) (fun a => by simp only [div_one, one_mul]; rw [hxl.1 a, w352298.1 a])
      (fun a ha => w919496.w644840 ((hyw.low a (by simpa using ha)).symm ▸ le_top))
      (fun a ha => w919496.w644840 ((hxw.high a (by simpa using ha)).symm ▸ bot_le))
    simp only [one_mul, mul_one] at w113729
    rw [w113729.trans (w988747 E.w492462 fun a => w919496.rel (x.step a) (y.step a)), w986369 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← w181890, w423134 E' hp' j, hy, v746865.w345391, w181890, w423134 E.tov999155 hoff j]
    exact w236813 E h p (j + 1)
  have hd := (w560912.w542077 hxw hyw).1
  rw [w560912.w349975 w850081] at hd
  rw [dist_comm]
  nlinarith [(Nat.cast_nonneg E.w492462 : (0 : ℝ) ≤ E.w492462)]

end w982506
end w357961
