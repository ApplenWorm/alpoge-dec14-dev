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
theorem w180387 [W.IsDense] {D : v873289 W} {η l : ℝ} (h : w080701.w478944 p η l)
    (T : w057328 D η l) (n : ℕ) :
    ∃ T' : v501792 D n η l, ∀ j, T'.G j = (T.G j).up n := by
  have hG := T.good
  choose O hG' hq w962180 using fun j => id (T.step j)
  have w484899 := fun {j} (hj : j ≤ n) => (hG j).w649889 h hj
  refine ⟨⟨fun j => (T.G j).up n, fun j => (w419586 (T.G j)).up n, fun j => (T.q j).up n,
    fun _ => congrFun T.zero _, fun _ hj => (w484899 hj).1, fun _ hj _ _ => w879770 hj _,
    fun _ hj => (w484899 hj).2.2.2.1, fun _ _ => T.w968797 h, fun _ hj => (w484899 hj).2.2.1,
    fun j hj _ hE => ⟨(w484899 hj).2.2.2.2.1 _ hE, (hG j).w803044 h (w185481 hj hE)⟩,
    fun _ hj => (w484899 hj).2.2.2.2.2, fun j hj _ _ hL => by
      simpa only [one_smul] using w227277 h (hG j) hj (hG' j) hL,
    fun j hj => w990687 hj ((hG j).w628497 h),
    fun j hj => w009439 hj ((hG j).w628497 h).eqv ((hG j).w310133 h),
    fun j hj _ hE => ((hG j).w990956 h (w185481 hj hE)).2, fun _ hj _ _ => w879770 hj _,
    fun j hj => w968797 hj ((hG j).w792557 h), fun j hj _ _ hL => by
      rw [← w204390 j.le_succ hj (T.G j)]; exact w365471 hj (fun _ _ => (hG j).w167717 h) hL,
    fun j hj => w968797 hj ((hG' j).mono h (hG j) ((O j).v752160 h (hG j)) le_rfl fun μ _ => by
      by_cases hμ : μ ∈ w247121 η l <;> simp [w609296, hμ]),
    fun j hj => w990687 hj (hq j).w228972, fun _ hj _ _ => w879770 hj _,
    fun j hj β _ => w258177 hj (fun β _ => (hq j).v791575 h (hG j) β) β,
    fun j hj => w968797 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl),
    fun j hj => w113541 hj (hq j).w228972.eqv (hq j).le,
    fun j hj _ hE => w473015 h (hG j) (hq j) hj.le (w185481 hj hE),
    fun j hj _ _ => w227277 h (hG j) hj (hq j),
    fun j hj _ => w214300 h (hG j) hj (hG' j),
    fun j hj _ hα _ hα' _ => w798648 h (hG j) hj (hG' j) hα hα',
    fun j hj _ hα _ _ => w776977 h (hG j) hj (hG' j) hα,
    fun j hj _ hα _ _ => w997410 h (hG j) hj (hG' j) (hq j) hα,
    fun j hj _ hx _ _ => w816474 h (hG j) hj (hG' j) (hq j) hx,
    fun j hj ρ hρ => w838158 h (hG j) hj (hq j) hρ (w962180 j ρ hρ),
    fun j hj _ _ w041845 _ _ => w601359 h (hG j) hj w041845,
    fun j hj _ hα C _ _ s => w387517 h (hG j) hj (hG' j) hα C s,
    fun j hj C _ _ s => w184381 h (hG j) hj (hq j) C s⟩, fun _ => rfl⟩

end w357961.w560388.w502244
