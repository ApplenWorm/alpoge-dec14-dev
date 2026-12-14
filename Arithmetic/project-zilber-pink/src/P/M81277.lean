module
public import P.M23717
public import P.M33960
public import P.M47848
import P.M04117
import P.M75316
import P.M64297

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D)
  {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} (ok : v364617 p γ lam)
namespace w911996
include ok

theorem w720872 (g : w234091 p m) : w062227 {y | Cone (S.w966821 γ lam ι '' {N | v265048 g N}) y} where
  zero := .zero
  smul c _ h := .smul c h
  box _ h _ h' := .box h h'
  add x hx y hy z hz := by
    obtain ⟨d, w104601, hx, hy, hz⟩ := ((w557979 g).and ((S.w695477 ok hx).and
      ((S.w695477 ok hy).and (S.w695477 ok hz)))).exists
    exact (S.w211138 ok w104601).add x hx y hy z hz

theorem w599761 (g : w234091 p m) (y : W.M.F) (h : Cone (S.w966821 γ lam ι '' {N | v265048 g N}) y) :
    v645707 y := by
  obtain ⟨d, w104601, hy⟩ := ((w557979 g).and (S.w695477 ok h)).exists
  exact S.w341791 ok w104601 hy

theorem w535709 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) :
    ∃ o, w560912.w880964 (S.w966821 γ lam ι (v642264 (w080701.v099498 (1 : w234091 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = v642264 (w080701.v099498 (1 : w234091 p m) l) j') ∨ w858603 1 l N →
      w560912.w746031 (S.w966821 γ lam ι (v642264 (w080701.v099498 (1 : w234091 p m) l) j)) o (S.w966821 γ lam ι N) := by
  have line : ∀ {i}, i ≤ m + 1 → S.w966821 γ lam ι (v642264 (w080701.v099498 (1 : w234091 p m) l) i) =
      S.G γ (m + 1) i (w357546 ι (v663444 l : w617383 p m)) := fun hi =>
      (S.w530185 (w616680 _ _)).trans (S.w930692 ok.pf w884232 hi)
  obtain ⟨o, w224517, w252960, on, w990904⟩ := S.w291541 ok (ι := ι) l hj
  refine ⟨o, line hj ▸ w224517, fun N hN => line hj ▸ ?_⟩
  rcases hN with ⟨j', hj', rfl⟩ | off
  · exact line (hj'.trans hj) ▸ w990904 j' hj'
  obtain ⟨d, w381627⟩ := S.w536340 (ι := ι) ok off
  have z := (S.w563457 (ι := ι) ok (off.imp (·.1) (·.1))).1
  have w345646 := ((S.w907751 ok.pf hj).eqv.v062926 w575947).w658189 
    (w108994 (Finset.mem_singleton_self (w573943 p m ι l)))
  rw [w224517.w584887, w450247 w606729.symm z w381627 w345646,
    w450247 w606729.symm z w381627 on, add_zero]

open Classical in
private theorem w691502 {N : w943200 p m} (h : w480725 N) : ∀ᶠ d in atTop, S.w966821 γ lam ι N =
    if N.FG then S.w975828 γ ι (N ⊓ low p m d) else S.w975828 γ ι (N ⊓ low p m d) ⊞₂ S.w379132 γ lam ι m d := by
  by_cases fg : N.FG
  · obtain ⟨d, hd⟩ := w049001.1 fg
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_left fg, S.w530185 fg,
      inf_eq_left (b := low p m e).2 (hd.trans (Finsupp.supported_mono (Set.Iio_subset_Iio he)))]
  · obtain ⟨d, hd⟩ := eventually_atTop.1 (h.resolve_left fg)
    filter_upwards [eventually_ge_atTop d] with e he
    rw [ite_eq_right fg, S.w710041 ok fun l hl => hd l (he.trans hl)]

open Classical in
theorem w172235 : w855494.w736978 (fun N : {N : w943200 p m // w480725 N} => S.w966821 γ lam ι N.1)
    fun (g : w234091 p m) N => ⟨v481252 g N.1, N.2.v481252 g⟩ := by
  intro g _ _ _ _ t a α
  obtain ⟨d, ⟨keep, -⟩, hz⟩ := ((w952789 g).and (eventually_all.2 fun i =>
    (S.w691502 (ι := ι) ok (a i).2).and (S.w691502 (ι := ι) ok ((a i).2.v481252 g)))).exists
  simp only [fun i => (hz i).1, fun i => (hz i).2, w491067]
  have move : ∀ N : w943200 p m, w322504.w842033 (W.act.hom (w687699 _ ι g)) (W.w610832 _ Unit)
      (S.w975828 γ ι (N ⊓ low p m d)) = S.w975828 γ ι (v481252 g N ⊓ low p m d) := fun N => by
    rw [← w058570.v481252, ← W.v050755, S.w952420 ok.pf (w938530 (w458535 d) inf_le_right), w333718,
      keep]
  exact w855494.w969651 _ (W.w610832 _) (S.w358224 ok m d).1
    (by simpa [keep] using move (low p m d)) (fun _ => move _) (fun _ => move _)
    (fun _ => ⟨S.w573650 ok inf_le_right, S.w573650 ok inf_le_right⟩)
    (fun _ => ⟨S.w573650 ok inf_le_right, S.w573650 ok inf_le_right⟩) _ t α

end w911996
end w357961.w560388
