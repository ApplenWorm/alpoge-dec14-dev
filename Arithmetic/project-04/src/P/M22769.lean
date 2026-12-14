module
public import P.M26719
import all P.M26719
import P.M80197
import P.M49388

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w502244
open w903466 v767560 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p}

open w551233 in
theorem w180387 [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w080701.w478944 p η l) (T : w057328 D η l) (n : ℕ) :
    ∃ T' : v501792 D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq w305471 using T.step
  have hG := T.good
  have hf := fun j => (O j).v752160 h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (w419586 (T.G j)).up n
    q j := (T.q j).up n
    w006941 E := by rw [T.zero]
    w907751 j hj := w990687 hj (hG j).w228972
    w145197 j hj E E' := w879770 hj _
    w200134 j hj β E := w258177 hj (hG j).unit β
    w515524 j j' := T.w968797 h
    w862361 j hj := w009439 hj (hG j).w228972.eqv ((hG j).w963061 h)
    w308441 j hj E hE := ⟨((hG j).w649889 h hj).2.2.2.2.1 E hE, (hG j).w803044 h (w185481 hj hE)⟩
    w723925 j hj := ((hG j).w649889 h hj).2.2.2.2.2
    w284158 j hj L L' hL := by simpa only [one_smul] using w227277 h (hG j) hj (hG' j) hL
    w628497 j hj := w990687 hj (hf j).w228972
    w310133 j hj := w009439 hj (hf j).w228972.eqv ((hG j).w310133 h)
    w647571 j hj E hE := ((hG j).w990956 h (w185481 hj hE)).2
    w088314 j hj E E' := w879770 hj _
    w792557 j hj := w551233.w968797 hj ((hG j).w792557 h)
    w167717 j hj L L' hL := by simpa only [one_smul] using w227277 h (hG j) hj (hf j) hL
    w799704 j hj := w551233.w968797 hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    w146884 j hj := w990687 hj (hq j).w228972
    w958858 j hj E E' := w879770 hj _
    w936885 j hj β E := w258177 hj (fun β _ => (hq j).v791575 h (hG j) β) β
    w450654 j hj := w551233.w968797 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    w213170 j hj := w113541 hj (hq j).w228972.eqv (hq j).le
    w215372 j hj E hE := w473015 h (hG j) (hq j) hj.le (w185481 hj hE)
    w865438 j hj L L' := w227277 h (hG j) hj (hq j)
    w214300 j hj α := w214300 h (hG j) hj (hG' j)
    w798648 j hj α hα α' hα' E := w798648 h (hG j) hj (hG' j) hα hα'
    w776977 j hj α hα L L' := w776977 h (hG j) hj (hG' j) hα
    w997410 j hj α hα E E' := w997410 h (hG j) hj (hG' j) (hq j) hα
    w816474 j hj x hx E₁ E₂ := w816474 h (hG j) hj (hG' j) (hq j) hx
    w838158 j hj ρ hρ := w838158 h (hG j) hj (hq j) hρ (w305471 j ρ hρ)
    w250142 j hj c ϱ w041845 E E' := w601359 h (hG j) hj w041845
    w387517 j hj α hα C E₁ E₂ s := w387517 h (hG j) hj (hG' j) hα C s
    w184381 j hj C E₁ E₂ s := w184381 h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end w357961.w560388.w502244
