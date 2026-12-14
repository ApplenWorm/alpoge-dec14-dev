module
public import P.M82133
import P.M49516
import P.M43905
import P.M13429

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace w911996

private theorem w016775 (hγ : w727035 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : w695525.w681938 ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact w043008.w011622 (S.w907751 hγ hj) (S.w907751 hγ mid) (S.w907751 hγ hj').eqv (ih mid (by omega)) step

theorem w826114 (hγ : w727035 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') := (S.w016775 hγ hj hj' h).mul χ

theorem w370903 (hγ : w727035 p γ) (hj : j + 1 ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w831599 (v040221 p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have w095346 : j ≤ n := j.le_succ.trans hj
  have hL : w369767 (v040221 p (j + 1) ∘ E) := hE.comp (w884073 hj)
  have low : v040221 p j ∘ v040221 p (j + 1) ∘ E = v040221 p j ∘ E := funext fun ω => w619936 j.le_succ hj _
  have upper := w043008.w550225 (D := D) (fun _ => hγ.1) hL ((S.w228972 γ (j + 1) hγ).eqv.v062926 hL) (S.w305471 γ _ _ hγ hL)
  rw [low, ← (S.w305471 γ j _ hγ (hE.comp (w884073 w095346))).v008408.2.1] at upper
  have lower := (w304560 (w140289 _).1 (w140289 _).2 (S.G γ n (j + 1) E)).2.2.1 _ (S.w301108 hγ w095346 hE)
  have sq := S.gram γ γ n _ _ E hγ hγ w095346 w095346 hE
  rw [min_self, w206583] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj w095346 hE, min_eq_right j.le_succ, ← sq] at lower
  exact w115140.w620398 upper lower

end w911996
end w357961.w560388
