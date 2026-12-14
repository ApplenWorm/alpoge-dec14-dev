module
public import P.M51399
public import P.M71531
public import P.M34458
public import P.M80470
public import P.M56492
public import P.M93060
public import P.M47964
public import P.M50574

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584.w224961

open w357961 w357961.w080701 w903466 w904492 w883580.Field w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : v921748 L} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C p)

theorem w714834 {Or : ℝ}
    (hOr : ∀ q, 2 * w346046 sc g ≤ q → (w.res p).v166931 D.cur.D.v565840 OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.w340011 - D.o - Or / (D.cur.k * D.w696289.w056814) ≤ w628217.v748064 OnePoint.infty (t • D.w664428 D.Y) D.v932159 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w195375 : 1 ≤ g.β := (one_le_pow₀ w857782).trans D.w654594.1.2.2.2.1
  have w106705 : g.β ≤ D.w696289.w056814 := D.w696289.w163821
  have w847779 : 0 < D.w696289.w056814 := by linarith
  have w206306 : 1 ≤ D.lo := w195375.trans D.w406919
  have w971163 : 0 < D.lo := by linarith
  have w384177 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.w518708
  have w772904 : 0 ≤ Or :=
    ((w.res p).w914768 D.cur.D.v565840 OnePoint.infty (2 * w346046 sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (w778835 w.D (w340002 (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < w340002 (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.w696289.w725041 (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : v780494 (fun o => (fun x => w136914 (w.v072991 1) x) (D.Y o) ≠ D.w696289.V (some (.inr D.w696289.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [w063112.w030168 (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, w169087⟩ := D.cur.w899619 D.lo w206306 w384177 (w778835 w.D (w340002 (.inr ()))) hcard D.Y
    (D.w696289.w154405 _) (fun x => w136914 (w.v072991 1) x) hpr ∅ (by simp) (by simp)
  rw [w177750.w711525 D D.lo w971163.le le_rfl] at w169087
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = w004295 (OnePoint.infty : OnePoint (w637941 p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, w004295]
  have w295084 : toF (𝔽 := L) g₀ = w004295 (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, w004295]
  have hw : dist (D.lo.toNNReal • D.w664428 D.Y) ((w.res p).w420401 y) ≤ 3 := by
    have hF : D.w664428 D.Y = (w.res p).w420401 (w851296 w.W D.Y) :=
      (w405871 w.tov166225 p (D.w696289.w154405 (.inr ())).1).symm
    rw [hF, ← w507421.w817772]
    exact ((w.res p).w429674 _ _).trans (by rw [dist_comm]; exact hdy)
  have w925635 := w507421.w909781 (Z := w.res p) D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal hg₀ hgx hy hw
    (le_refl (2 * w346046 sc g)) (hOr _ le_rfl)
  rw [w295084] at w925635
  have w240097 : 6 * w225675 ((w.res p).w637387 D.cur.D.v565840) ≤ 2 * D.cur.err := by
    rw [(w.res p).w596685 D.cur.D.v565840 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.w658930]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.w696289.w056814 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) w847779
  have w032394 : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.w696289.w056814) := by
    have w560937 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have w814361 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.w696289.w056814) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← w560937]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.w696289.w056814) := by
            have w404670 : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk w106705 w814361 (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) w814361) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.w696289.w056814) := by
            rw [w196957.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ w857782 (by norm_num)
    have h3 := D.cur.w595755
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have w911673 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have w888618 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ w971163.le
  have w568160 : ((D.w696289.w056814.toNNReal : ℝ≥0) : ℝ) = D.w696289.w056814 := Real.coe_toNNReal _ w847779.le
  have w137697 : D.lo * D.w340011 - D.o - Or / (D.cur.k * D.w696289.w056814) ≤
      w628217.v748064 OnePoint.infty (D.lo.toNNReal • D.w664428 D.Y) D.v932159 := by
    refine le_trans ?_ w925635
    rw [w568160, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.w340011 * ((D.cur.k : ℝ) * D.w696289.w056814) = D.cur.k * (D.lo * D.w696289.w056814 * D.w340011) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with w087666
  have w885365 : 0 < lo' := by rw [← NNReal.coe_pos, w888618]; exact w971163
  set s : ℝ≥0 := t / lo' with w039754
  have hs1 : s ≤ 1 := by
    rw [w039754, div_le_one w885365, ← NNReal.coe_le_coe, w888618]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ w885365.ne'
  have hcc := w904492.w628217.w508263 D.v932159 OnePoint.infty 0 (lo' • D.w664428 D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [w903466.w539883.w976422 _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [w904492.w628217.w831344] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← w888618, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have w497691 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.w696289.w056814) := by
    have : 0 ≤ D.o := by
      simp only [w196957.o]; have := g.w751549; positivity
    have : 0 ≤ Or / (D.cur.k * D.w696289.w056814) := div_nonneg w772904 hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left w137697 hs0
  have e2 : (s : ℝ) * (D.lo * D.w340011 - D.o - Or / (D.cur.k * D.w696289.w056814)) =
      t * D.w340011 - s * (D.o + Or / (D.cur.k * D.w696289.w056814)) := by rw [← hsr]; ring
  rw [e2] at hm
  have w694113 : s * (D.o + Or / (D.cur.k * D.w696289.w056814)) ≤ D.o + Or / (D.cur.k * D.w696289.w056814) :=
    mul_le_of_le_one_left hE w497691
  have w033666 : (1 - (s : ℝ)) * 0 + s * w628217.v748064 OnePoint.infty (lo' • D.w664428 D.Y) D.v932159 =
      s * w628217.v748064 OnePoint.infty (lo' • D.w664428 D.Y) D.v932159 := by ring
  rw [w033666] at hcc
  linarith

end w883580.Field.v690086.w993584.w224961
