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
  obtain ⟨g, _, _, z, R, _⟩ := E'
  obtain ⟨g', _, _, z', R', _⟩ := E''
  obtain rfl : g = g' := funext fun v => (h.1 v).trans (h'.1 v).symm
  obtain rfl : z = z' := funext fun v => (h.2.1 v).trans (h'.2.1 v).symm
  obtain rfl : R = R' := h.2.2.trans h'.2.2.symm
  rfl

theorem w359437 (h : E.w540751 P E') : E'.w492462 = E.w492462 := by rw [v999155.w492462, h.2.2, v999155.w492462]

theorem w773459 (h : E.w540751 P E') {p : ℤ × ℤ} (hp : E'.w932892 (p.1, p.2)) : E.w932892 (v385319 p) := by
  refine ⟨fun h₀ => hp.1 ?_, fun v h₀ => hp.2 v ?_⟩
  · obtain ⟨h₁, h₂⟩ : p.1 = 0 ∧ p.2 = 0 := by simpa [v385319, Prod.ext_iff] using h₀
    simp [h₁, h₂]
  · have int : E.w858857 v 0 0 * p.1 + E.w858857 v 0 1 * p.2 = 0 := by
      simp only [v999155.v957874, E.cast, v385319, Matrix.map_apply] at h₀
      exact_mod_cast h₀
    simpa [v999155.v957874, h.1] using congrArg (Int.cast : ℤ → w637941 P) int

def w316019 (E' : v999155 (A.res P).M k) (e : ℕ) : ℝ := w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e)

theorem w992500 (h : E.w540751 P E') (e : ℕ) : 0 ≤ w316019 E E' e :=
  sub_nonneg.2 (A.w884336 P (E.w915440 e) ▸ w322504.w168669 (w864523 E h e))

open Classical in
def w336717 (P : Nat.Primes) : ℝ :=
  if h : ∃ E', E.w540751 P E' then ∑ j ∈ Finset.range (2 * E.w492462), w316019 E h.choose (j + 1) else 0

theorem w986369 (h : E.w540751 P E') : w336717 E P = ∑ j ∈ Finset.range (2 * E.w492462), w316019 E E' (j + 1) := by
  have ex : ∃ E', E.w540751 P E' := ⟨E', h⟩
  rw [w336717, dite_eq_left ex, w184832 E ex.choose_spec h]

theorem w810437 (P : Nat.Primes) : 0 ≤ w336717 E P := by
  rw [w336717]
  split_ifs with h
  exacts [Finset.sum_nonneg fun j _ => w992500 E h.choose_spec _, le_rfl]

theorem w099896 (d : v622112 A) (P : Nat.Primes) :
    w336717 E P ≤ ∑ j ∈ Finset.range (2 * E.w492462), A.w884184 P (v924429 E (j + 1)) (v073241 E (j + 1)) := by
  rw [w336717]
  split_ifs with h
  exacts [Finset.sum_le_sum fun j _ => w813951 E d h.choose_spec _,
    Finset.sum_nonneg fun j _ => ENNReal.toReal_nonneg]

theorem w877675 (h : E.w540751 P E') {p : ℚ × ℚ} {p' : w637941 P × w637941 P} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    w225675 (E'.v565840.v892529 p') ^ 2 = w225675 (E.v565840.v892529 p) ^ 2 + 2 * w336717 E P := by
  have below := E.w584842 hp
  have above := E'.w584842 hp'
  simp only [w359437 E h, h.2.1, w194888, (A.res P).mass] at above
  rw [A.mass] at below
  simp only [w986369 E h, w316019, Finset.sum_sub_distrib]
  linarith

theorem w236813 (h : E.w540751 P E') (p : ℤ × ℤ) (e : ℕ) :
    w919496.rel ((E'.w915440 e).map (w781849 ((p.1 : w637941 P), (p.2 : w637941 P)) e) : (A.res P).M.Sub Unit)
      (A.red P ((E.w915440 e).map (w781849 (v385319 p) e))) ≤ w316019 E E' e := by
  have low := (A.w738573 P (w781849 p e) (E.w915440 e)).1
  rw [show w837720 ℚ (w781849 p e) = w781849 (v385319 p) e from w805920 (Int.castRingHom ℚ) p e,
    show w837720 (w637941 P) (w781849 p e) = w781849 ((p.1 : w637941 P), (p.2 : w637941 P)) e from
      w805920 (Int.castRingHom (w637941 P)) p e] at low
  refine (w919496.w895721 _ low).trans ?_
  rw [← w322504.w377411, w316019, ← A.w884336 P (E.w915440 e), ← w322504.w462199 (w864523 E h e)]
  exact ENNReal.toReal_mono (w322504.w306537 _ _) (w924590.w112482 _ _ _ _)

theorem w423134 {K : Type} [Field K] {M : w322504.{0} K} (D : v999155 M k) {p : K × K} (hp : D.w932892 p) (j : ℕ) :
    (D.v892529 p).step (D.w492462 - j) = (D.w915440 (j + 1)).map (w781849 p (j + 1)) := by
  have idx : D.v498322 (D.w492462 - j) = j + 1 := by
    rw [v999155.v498322, show (D.w492462 - j : ℝ) = ((D.w492462 - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.w542641 hp]
  exact congrArg (fun e => (D.w915440 e).map (w781849 p e)) idx

theorem w284318 (h : E.w540751 P E') {p : ℤ × ℤ} (hp' : E'.w932892 (p.1, p.2)) :
    dist (A.w420401 P (E.v892529 (v385319 p))) (E'.v892529 (p.1, p.2)) ^ 2 ≤ 4 * E.w492462 * w336717 E P := by
  have hp := w773459 E h hp'
  have hx : w510657 (E'.v892529 (p.1, p.2)) 1 E.w492462 :=
    w438137.2 (w359437 E h ▸ E'.w775319 hp' ▸ E'.w093978 hp'.1)
  have hy : w510657 (A.w420401 P (E.v892529 (v385319 p))) 1 E.w492462 :=
    w103714 P (w438137.2 (E.w775319 hp ▸ E.w093978 hp.1))
  have mean : (E'.v892529 (p.1, p.2)).v463997 = (A.w420401 P (E.v892529 (v385319 p))).v463997 := by
    rw [w194888, ← E.w775319 hp, ← E'.w775319 hp', E.w818702 hp.1, E'.w818702 hp'.1]
    simp only [h.2.1, w194888]
  have l1 : ∫ a, w919496.rel ((E'.v892529 (p.1, p.2)).step a) ((A.w420401 P (E.v892529 (v385319 p))).step a) ≤ w336717 E P := by
    rw [w095602 one_pos (r := E.w492462) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => w919496.w644840 (by rw [hy.w694196.low a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact le_top))
      (fun a ha => w919496.w644840 (by rw [hx.2.2 a (mul_one (E.w492462 : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [w988747 _ fun a => w919496.rel ((E'.v892529 (p.1, p.2)).step a) ((A.w420401 P (E.v892529 (v385319 p))).step a), w986369 E h]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [w345391, w423134 E.tov999155 hp, ← w359437 E h, w423134 E' hp']
    exact w236813 E h p _
  have law := (w560912.w542077 hx.w694196 hy.w694196).1
  rw [w560912.w349975 mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.w492462.cast_nonneg (α := ℝ))]

end w982506
end w357961
