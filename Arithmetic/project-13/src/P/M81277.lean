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
variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} (ok : v364617 p γ lam)
namespace w911996
include ok

theorem w720872 (g : w234091 p m) : w062227 {y | Cone (S.w966821 γ lam ι '' {N | v265048 g N}) y} := by
  refine ⟨.zero, fun c _ hx => .smul c hx, fun _ hx _ hy => .box hx hy, fun x hx y hy z hz => ?_⟩
  obtain ⟨d, w104601, hx, hy, hz⟩ := ((w557979 g).and ((S.w695477 ok hx).and
    ((S.w695477 ok hy).and (S.w695477 ok hz)))).exists
  exact (S.w211138 ok w104601).add x hx y hy z hz

theorem w599761 (g : w234091 p m) (y : W.M.F) (h : Cone (S.w966821 γ lam ι '' {N | v265048 g N}) y) : v645707 y :=
  let ⟨_, w104601, hy⟩ := ((w557979 g).and (S.w695477 ok h)).exists
  S.w341791 ok w104601 hy

theorem w535709 (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o, w560912.w880964 (S.w966821 γ lam ι (v642264 (w080701.v099498 (1 : w234091 p m) l) j)) o ∧
    ∀ N, (∃ j' ≤ j, N = v642264 (w080701.v099498 (1 : w234091 p m) l) j') ∨ w858603 1 l N →
      w560912.w746031 (S.w966821 γ lam ι (v642264 (w080701.v099498 (1 : w234091 p m) l) j)) o (S.w966821 γ lam ι N) := by
  have line : ∀ j' ≤ j, S.w966821 γ lam ι (v642264 (w080701.v099498 (1 : w234091 p m) l) j') = S.G γ (m + 1) j' (w357546 ι (v663444 l : w617383 p m)) :=
    fun j' h => (S.w530185 (w616680 _ _)).trans (S.w930692 ok.pf w884232 (h.trans hj))
  obtain ⟨o, w224517, hN, on, w990904⟩ := S.w291541 (ι := ι) ok l hj
  rw [line j le_rfl]
  refine ⟨o, w224517, ?_⟩
  rintro N (⟨j', h, rfl⟩ | off)
  · exact line j' h ▸ w990904 j' h
  · obtain ⟨d, hd⟩ := S.w536340 (ι := ι) ok off
    have w228972 := S.w907751 ok.pf hj
    have w345646 := (w228972.eqv.v062926 (w575947 (ι := ι) (l := l))).w658189 (w108994 (Finset.mem_singleton_self _))
    rw [w224517.w584887, w044525, w450247 w606729 (w228972.w252960 _ w575947) w345646 hd, w044525,
      w450247 w606729 hN on hd, add_zero]

open Classical in
private theorem w691502 {N : w943200 p m} (h : w480725 N) : ∀ᶠ d in atTop, S.w966821 γ lam ι N =
    if N.FG then S.w975828 γ ι (N ⊓ low p m d) else S.w975828 γ ι (N ⊓ low p m d) ⊞₂ S.w379132 γ lam ι m d := by
  rcases h with fg | cof
  · obtain ⟨d₀, le⟩ := w049001.1 fg
    filter_upwards [eventually_ge_atTop d₀] with d hd
    have mono : low p m d₀ ≤ low p m d := Finsupp.supported_mono (Set.Iio_subset_Iio hd)
    rw [ite_eq_left fg, S.w530185 fg, inf_eq_left.2 (le.trans mono)]
  · filter_upwards [eventually_forall_ge_atTop.2 cof] with d w278090
    rw [ite_eq_right cof.w333862, S.w710041 ok w278090]

theorem w172235 : w855494.w736978 (fun N : {N : w943200 p m // w480725 N} => S.w966821 γ lam ι N.1)
    fun (g : w234091 p m) N => ⟨v481252 g N.1, N.2.v481252 g⟩ := by
  classical
  intro g σ κ _ _ t a α
  obtain ⟨d, ⟨fix, -⟩, w767405⟩ := ((w952789 g).and (eventually_all.2 fun i =>
    (S.w691502 (ι := ι) ok (a i).2).and (S.w691502 (ι := ι) ok ((a i).2.v481252 g)))).exists
  have move : ∀ N : w943200 p m, w687699 _ ι g • S.w975828 γ ι (N ⊓ low p m d) = S.w975828 γ ι (v481252 g N ⊓ low p m d) := fun N => by
    rw [S.w952420 ok.pf (w938530 (w458535 d) inf_le_right), w333718, fix]
  have top : w687699 _ ι g • S.w975828 γ ι (low p m d) = S.w975828 γ ι (low p m d) := by rw [S.w952420 ok.pf (w458535 d), fix]
  have w990904 := fun N : w943200 p m => S.w573650 (ι := ι) (N := N ⊓ low p m d) ok inf_le_right
  simp only [fun i => (w767405 i).1, fun i => (w767405 i).2, w491067]
  exact w855494.w969651 (W.act.hom (w687699 _ ι g)) (W.w610832 _) (S.w358224 ok m d).1 top
    (fun i => move _) (fun i => move _)
    (fun i => ⟨w990904 _, w990904 _⟩) (fun i => ⟨w990904 _, w990904 _⟩) _ t α

end w911996
end w357961.w560388
