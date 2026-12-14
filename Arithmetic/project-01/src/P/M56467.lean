import P.M97865
import P.M98300

open scoped NNReal
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w205921
open w080701

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {U : Set ℝ}
  {lam : ℝ≥0}

omit [NeZero p] in
theorem w222712 (ok : v364617 p (w868153 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) :
    w521195 (S.w966821 (w868153 U) lam ι (v657442 (v663444 l : w617383 p m))) ∧
      w964890 {w573943 p m ι l} (S.w966821 (w868153 U) lam ι (v657442 (v663444 l : w617383 p m))) := by
  have e : v657442 (v663444 l : w617383 p m) = w560388.v642264 (v663444 l) (m + 1) := by simp [v657442, w560388.v642264]
  have w228972 := S.w907751 ok.pf (le_refl (m + 1))
  rw [e, S.w530185 (w616680 _ _), S.w930692 ok.pf w884232 le_rfl]
  exact ⟨w228972.w252960 _ w575947,
    (w228972.eqv.v062926 (w575947 (ι := ι) (l := l))).w658189 (w108994 (Finset.mem_singleton_self _))⟩

theorem w005251 (hU : IsOpen U) (hI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (m : ℕ) (ι : ℕ ↪ ℕ)
    (l : ℕ) : w521195 (S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l)) ∧
      w964890 {w573943 p m ι l} (S.w966821 (w868153 U) lam ι (hyp (1 : w234091 p m) l)) :=
  ⟨(S.w563457 ok (.inr (w995239 1 l))).1, (w051482 p W D S U lam m ι l hU hI ok).2⟩

omit [NeZero p] in
theorem w881318 {I I' : Finset v642603} (hd : Disjoint I I') (N : w816164 W.M) (hu : w964890 I N.up)
    (hd' : w964890 I N.w807418) {z : W.M.F} (hz : w521195 z) (on : w964890 I' z) : w560912.w746031 N.up N.w807418 z := by
  rw [N.w224517.w584887, w450247 hd.symm hz on hu, w450247 hd.symm hz on hd', add_zero]

end w205921

open w080701 w205921 in
theorem w821321 : w205921 := by
  intro p _ _ W _ D S U lam m hU hI ok o _ ι N N' hu hd hu' hd'
  have ne : Disjoint ({w573943 p m ι 1} : Finset v642603) {w573943 p o ι 0} := by
    refine Finset.disjoint_singleton.2 fun e => ?_
    have := ι.injective (congrArg Prod.snd e)
    exact one_ne_zero this
  have bu := w222712 S ok m ι 1
  have w236842 := w005251 S hU hI ok m ι 1
  have w241320 := w222712 S ok o ι 0
  have w612395 := w005251 S hU hI ok o ι 0
  rw [← hu, ← hd] at *
  rw [← hu', ← hd'] at *
  refine ⟨fun b => ?_, fun i j => ?_⟩
  · cases b
    exacts [N'.w224517, N.w224517]
  · cases i <;> cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact ⟨N'.w224517.w472739, N'.w224517.w190929⟩
    · exact ⟨w881318 ne.symm N' w241320.2 w612395.2 bu.1 bu.2, w881318 ne.symm N' w241320.2 w612395.2 w236842.1 w236842.2⟩
    · exact ⟨w881318 ne N bu.2 w236842.2 w241320.1 w241320.2, w881318 ne N bu.2 w236842.2 w612395.1 w612395.2⟩
    · exact ⟨N.w224517.w472739, N.w224517.w190929⟩

end w439130.w906888.w565755
