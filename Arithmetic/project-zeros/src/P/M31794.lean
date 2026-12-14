module
public import P.M31020
public import P.M57454
public import P.M33499
public import P.M05742
public import P.M82829

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem w136915 (γ : ℝ → ℝ≥0) : v993865 r 1 γ + v993865 r 1 γ ∘ Fin.rev = w978905 r 1 γ := by
  funext i j μ
  have hi := i.isLt
  simp only [v993865, w978905, Pi.add_apply, Function.comp_apply, Pi.smul_apply, Fin.val_rev]
  rw [← add_nsmul]
  congr 1
  omega

theorem w852526 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) {u v : v617641} (huv : v617641.v500975 p u ≠ v617641.v500975 p v) :
    w560912.w880964 (v749107 S U lam ι r u) (v749107 S U lam ι r v) := by
  have w825371 : w560912.w880964 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (S.w379132 (w868153 U) lam ι 0 (r + 1)) :=
    (S.w358224 w112801 0 (r + 1)).1
  have w500368 := w415094 S (r := r) (ι := ι) hW hUo hUI w112801 u
  have w044747 := w415094 S (r := r) (ι := ι) hW hUo hUI w112801 v
  have hsum : w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v ⊞₂ w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) u =
      (r : ℝ≥0) • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
    obtain ⟨C, hC, e⟩ := w920300.w047857.w696372 S (w100935 hW hUo hUI) (w100935 hW hUo hUI)
      w773092.1 w773092.1 w885789 huv
    rw [e, w136915]
    exact w244590.w506253 S hW hUo hUI w112801 hC
  unfold w560912.w880964 v749107
  set N := S.w379132 (w868153 U) lam ι 0 (r + 1) with hN
  set Z := S.w975828 (w868153 U) ι (low p 0 (r + 1)) with w512847
  set A := w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) u with hA
  set B := w497057 S 1 (v993865 r 1 (w868153 U)) (v558972 ι r) v with hB
  set t : ℝ≥0 := (r : ℝ≥0) / 2 with ht
  have h' : w560912.w880964 (t • N) (t • Z) := w825371.symm.smul t
  have w244917 : w560912.w746031 (t • N) (t • Z) A := w560912.w880964.w305559 w825371.symm w500368 t
  have w456599 : w560912.w746031 (t • N) (t • Z) B := w560912.w880964.w305559 w825371.symm w044747 t
  have w749756 : w560912.w746031 (t • N) (t • Z) (t • N) := w560912.w880964.w472739 h'
  calc A ⊞₂ t • N ⊞₂ (B ⊞₂ t • N) = A ⊞₂ t • N ⊞₂ B ⊞₂ t • N :=
        (w560912.w880964.w184614 h' (w560912.w880964.w867545 h' w244917 w749756) w456599).symm
    _ = B ⊞₂ A ⊞₂ t • N ⊞₂ t • N := by
        rw [w903466.w661912 (A ⊞₂ t • N) B, ← w560912.w880964.w184614 h' w456599 w244917]
    _ = B ⊞₂ A ⊞₂ (t • N ⊞₂ t • N) := w560912.w880964.w184614 h' (w560912.w880964.w867545 h' w456599 w244917) w749756
    _ = (r : ℝ≥0) • Z ⊞₂ (r : ℝ≥0) • N := by
        rw [hsum, w903466.w224828, ht, add_halves]
    _ = 0 := by
        rw [← w903466.w658576, show Z ⊞₂ N = 0 from w825371, w903466.v171606]

end w920300.w047857.w204877
