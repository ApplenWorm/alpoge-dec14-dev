module

public import P.M56830
public import P.M38983
public import P.M91281
import P.M11041
import P.M58294

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w024046
open w903466
variable {R : w913560} {S : v232698 R} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w433596 {w₁ w₂ v₁ v₂ : S.v286093} (h : S.w623087 w₁ w₂) (h' : S.w623087 v₁ v₂) :
    S.w623087 (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  IsBigO.trans_isLittleO (.of_bound' (.of_forall fun _ =>
    (Real.norm_of_nonneg dist_nonneg).trans_le ((w903466.w933315 _ _ _ _).trans (le_abs_self _)))) (h.add h')

theorem w223233 {Z : Unit → w453644} {E E'} (h : R.w648824 Z E) (h' : R.w648824 Z E') (a) :
    S.w623087 (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have root : (fun p => √(w080701.H fun ω => E p () ω - E' p () ω)) =o[R.w113581] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 (by simpa using (w679823 h h').sqrt)
  have bound := ((isBigO_refl (fun p : ℕ × Nat.Primes => (S.lam p.1 : ℝ)) R.w113581).const_mul_left
    (4 * ∑ j, a ((), j) : ℝ≥0)).mul_isLittleO root
  refine IsBigO.trans_isLittleO (.of_bound' ?_) (by simpa only [mul_one] using bound)
  filter_upwards [S.w870895, h.1, h'.1] with p hζ hE w745764
  refine (Real.norm_of_nonneg dist_nonneg).trans_le (le_trans ?_ (le_abs_self _))
  refine (hζ.mod _ _ a (w866054 hE) (w866054 w745764)).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)}

theorem w738875 (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => w903466.w530770 (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.w113581
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n S.κ x y * b y)) := by
  have factor : ∀ κ : ℝ, ∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n 1 x y * b y) * κ := fun κ => by
    simp only [Finset.sum_mul, w156719 σ R.n κ]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [factor]
  refine ((S.w590038.comp R.w150986).const_mul _).congr' ?_
  filter_upwards [S.w870895, hE] with p hζ hp
  rw [hζ.gram _ a b hp, factor (S.w374330 p.1), mul_div_assoc, Function.comp_apply]

theorem w885716 : ∀ᶠ p in R.w113581, (0 : ℝ) < S.lam p.1 :=
  (R.w150986.eventually (w352097.w582702 S)).mono fun _ h => one_pos.trans_le h

theorem w161186 (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.w113581, w903466.w225675 (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  refine ⟨√(∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n S.κ x y * a y + 1), ?_⟩
  filter_upwards [(w738875 hE a a).eventually_le_const (lt_add_one _), w885716 (S := S)] with p hp pos
  rw [w903466.w206583, ← div_pow] at hp
  exact (div_le_iff₀ pos).1 (Real.le_sqrt_of_sq_le hp)

theorem w841282 {y : ℕ → S.A.M.F} (adm : S.w668408 y) (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) {a}
    (w305471 : S.w623087 (fun p => S.A.w420401 p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X, S.v208099 y x.1 := by
  obtain ⟨c, hc⟩ := w161186 (S := S) hE a
  obtain ⟨x, rep⟩ := adm.v153612 ⟨1 + c, by
    filter_upwards [v766686 (hc.and (w305471.def one_pos))] with i ⟨P, h₁, h₂⟩
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
    rw [← v746865.w466093 P, add_mul]
    exact (dist_triangle _ _ _).trans (add_le_add h₂ h₁)⟩
  refine ⟨⟨x, rep.w050328 fun ε hε => ?_⟩, rep⟩
  obtain ⟨A, hA⟩ := exists_nat_gt (2 * c ^ 2 / (ε / 3))
  have pos : (0 : ℝ) < A := lt_of_le_of_lt (by positivity) hA
  have small : 2 * c ^ 2 / A ≤ ε / 3 := by
    rw [div_lt_iff₀ (by positivity)] at hA
    rw [div_le_iff₀ pos]
    linarith
  refine ⟨A, ?_⟩
  filter_upwards [v766686 ((S.w870895.and hE).and
    ((hc.and (w305471.def (show 0 < ε / 3 by positivity))).and (w885716 (S := S))))] with i ⟨P, ⟨hζ, hu⟩, ⟨h₁, h₂⟩, h₃⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast] at h₂
  have tail := w953871 hζ hu a (A := A) (t := S.lam i) (by exact_mod_cast pos) (by exact_mod_cast h₃) h₁
  have move := w118855 (S.A.w420401 P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)
  rw [w560912.w469328 (v746865.w913803 P (y i))] at move
  have := mul_le_mul_of_nonneg_right small h₃.le
  push_cast at tail
  linarith

end w357961.w075803.w024046
