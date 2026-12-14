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

private theorem w892854 {w w' : S.v286093} {e : ℕ × Nat.Primes →
    ℝ} (he : e =o[R.w113581] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.w113581, dist (w p) (w' p) ≤ e p) : S.w623087 w w' := by
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [h, isLittleO_iff.1 he hc] with p hp hp'
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans ((Real.le_norm_self _).trans hp')

theorem w433596 {w₁ w₂ v₁ v₂ : S.v286093} (h : S.w623087 w₁ w₂) (h' : S.w623087 v₁ v₂) :
    S.w623087 (fun p => w₁ p ⊞₂ v₁ p) fun p => w₂ p ⊞₂ v₂ p :=
  w892854 (IsLittleO.add h h') (.of_forall fun _ => w933315 _ _ _ _)

theorem w223233 {Z : Unit → w453644} {E E'} (h : R.w648824 Z E) (h' : R.w648824 Z E') (a) :
    S.w623087 (fun p => S.ζ p (E p) a) fun p => S.ζ p (E' p) a := by
  have lim := ((w679823 h h').sqrt.const_mul (4 * ∑ j, (a ((), j) : ℝ)))
  rw [Real.sqrt_zero, mul_zero] at lim
  refine w892854 (((isLittleO_one_iff ℝ).2 lim).mul_isBigO (isBigO_refl (fun p => (S.lam p.1 :
      ℝ)) _)
    |>.congr_right fun _ => one_mul _) ?_
  filter_upwards [S.w870895, h.1, h'.1] with p hz u u'
  refine (hz.mod (E p ()) (E' p ()) a (w866054 u) (w866054 u')).trans_eq ?_
  push_cast
  ring

variable {E : ∀ p : ℕ × Nat.Primes, σ → w131897 → ZMod ((p.2 : ℕ) ^ R.n)}

theorem w738875 (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) (a b) :
    Tendsto (fun p => w903466.w530770 (S.ζ p (E p) a) (S.ζ p (E p) b) / (S.lam p.1 : ℝ) ^ 2) R.w113581
      (𝓝 (∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n S.κ x y * b y)) := by
  have sum (κ : ℝ) : ∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n κ x y * b y =
      (∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n 1 x y * b y) * κ := by
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [w156719 σ R.n κ x y]
    ring
  rw [sum S.κ]
  refine ((S.w590038.comp R.w150986).const_mul _).congr' ?_
  filter_upwards [S.w870895, hE] with p hz u
  rw [Function.comp_apply, hz.gram _ a b u, sum (S.w374330 p.1), mul_div_assoc]

theorem w885716 : ∀ᶠ p in R.w113581, (0 : ℝ) < S.lam p.1 :=
  ((w352097.w838450 S).comp R.w150986).eventually_gt_atTop 0

theorem w161186 (hE : ∀ᶠ p in R.w113581, w369767 fun ω α => E p α ω) (a) :
    ∃ c : ℝ, ∀ᶠ p in R.w113581, w903466.w225675 (S.ζ p (E p) a) ≤ c * S.lam p.1 := by
  set L := ∑ x, ∑ y, (a x : ℝ) * v376252 σ R.n S.κ x y * a y
  refine ⟨√(L + 1), ?_⟩
  filter_upwards [(w738875 hE a a).eventually (gt_mem_nhds (lt_add_one L)), w885716 (S :=
      S)]
    with p hp pos
  rw [div_lt_iff₀ (pow_pos pos 2), w903466.w530770, dist_self] at hp
  have one : 0 ≤ L + 1 := by nlinarith [sq_nonneg (w903466.w225675 (S.ζ p (E p) a)), pow_pos pos 2]
  refine (pow_le_pow_iff_left₀ (w903466.w603083 _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt one]
  linarith

theorem w841282 {y : ℕ → S.A.M.F} (adm : S.w668408 y) (hE : ∀ᶠ p in R.w113581,
    w369767 fun ω α => E p α ω) {a}
    (w305471 : S.w623087 (fun p => S.A.w420401 p.2 (y p.1)) fun p => S.ζ p (E p) a) : ∃ x : S.X,
        S.v208099 y x.1 := by
  obtain ⟨c, hc⟩ := w161186 (S := S) hE a
  have close (ε : ℝ) (hε : 0 < ε) := v766686 (hc.and ((isLittleO_iff.1 w305471 hε).and
    ((w885716 (S := S)).and (S.w870895.and hE))))
  obtain ⟨x, rep⟩ := adm.v153612 ⟨c + 1, (close 1 one_pos).mono fun i ⟨P, hn, hd, _⟩ => by
    rw [← v746865.w466093 P, add_mul, one_mul]
    rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul] at hd
    exact (dist_triangle _ (S.ζ (i, P) (E (i, P)) a) 0).trans (by unfold w903466.w225675 at hn; linarith)⟩
  refine ⟨⟨x, rep.w050328 fun ε hε => ?_⟩, rep⟩
  set A : ℝ≥0 := (4 * c ^ 2 / ε).toNNReal + 1
  have hA : (0 : ℝ) < A := by positivity
  have w641148 : 2 * c ^ 2 / A ≤ ε / 2 := by
    have : 4 * c ^ 2 / ε ≤ A := by
      simp only [A, NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal']
      linarith [le_max_left (4 * c ^ 2 / ε) 0]
    rw [div_le_iff₀ hε] at this
    rw [div_le_iff₀ hA]
    linarith
  refine ⟨A, (close (ε / 4) (by positivity)).mono fun i ⟨P, hn, hd, pos, hz, u⟩ => ?_⟩
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg pos.le] at hd
  rw [w560912.w469328 (v746865.w913803 P (y i)).symm]
  have tail := w953871 hz u a (A := A) (t :=
      S.lam i) (by exact_mod_cast hA) (by exact_mod_cast pos)
    (by rw [NNReal.coe_natCast]; exact hn)
  rw [NNReal.coe_natCast] at tail
  have := mul_le_mul_of_nonneg_right w641148 pos.le
  linarith [w118855 (S.A.w420401 P (y i)) (S.ζ (i, P) (E (i, P)) a) (A * S.lam i)]

end w357961.w075803.w024046
