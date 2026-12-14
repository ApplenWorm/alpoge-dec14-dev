module
public import P.M57676
import P.M51863
import P.M80480
import P.M60858

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace w911996

private theorem w016775 (hγ : w727035 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => simpa using S.sh γ n j j' 0 hγ hj hj' (by simpa using h)
  | succ i ih =>
    have hk : min (j' + 1) n ≤ n := min_le_right _ _
    have low := ih hk (by omega)
    rw [pow_succ]
    exact w043008.w011622 (S.w907751 hγ hj) (S.w907751 hγ hk) (S.w907751 hγ hj').eqv low
      (by simpa using S.sh γ n _ j' 1 hγ hk hj' (by simp))

theorem w826114 (hγ : w727035 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    w695525.w681938 ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
  (S.w016775 hγ hj hj' h).mul χ

theorem w370903 (hγ : w727035 p γ) (hj : j + 1 ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w831599 (v040221 p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hL : w369767 (v040221 p (j + 1) ∘ E) := hE.comp (w884073 hj)
  have w800715 : v040221 p j ∘ (v040221 p (j + 1) ∘ E) = v040221 p j ∘ E :=
    funext fun ω => w619936 j.le_succ hj (E ω)
  have le := w043008.w550225 (D := D) (γ := fun _ => γ) (fun _ => hγ.1) hL
    ((S.w228972 γ (j + 1) hγ).eqv.v062926 hL) (S.w305471 γ (j + 1) _ hγ hL)
  rw [w800715, ← (S.w305471 γ j _ hγ (hE.comp (w884073 (by omega)))).v008408.2.1] at le
  have ge := (w304560 (w140289 (X := W.M.F) (v040221 p j ∘ E)).1 (w140289 _).2
    (S.G γ n (j + 1) E)).2.2.1 _ (S.w301108 hγ (by omega) hE)
  have gram := S.gram γ γ n (j + 1) j E hγ hγ hj (by omega) hE
  have sq := S.gram γ γ n j j E hγ hγ (by omega) (by omega) hE
  rw [min_eq_right j.le_succ] at gram
  exact w115140.w620398 le (by rw [← w206583, sq, min_self, ← gram]; exact ge)

end w911996
end w357961.w534253.w357961.w560388
