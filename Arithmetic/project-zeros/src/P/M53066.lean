module
public import P.M97185
public import P.M80470
public import P.M56492
public import P.M93060
public import P.M47964
public import P.M50574

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300.v705012.w060854

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S)

theorem w430518 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w404670 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ w857782
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos w404670
  push_cast at h3
  nlinarith

theorem w003774 (x : OnePoint (w637941 p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = w004295 x) {Γ : Type} (Z : w131897 → Γ) (w512847 : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : w327685 y (w346046 sc g)) (hdy : dist y (D.lo.toNNReal • w851296 w.W Z) ≤ 3)
    (w169087 : D.cur.k * (D.lo * D.w696289.w056814 * m) - 2 * D.cur.err ≤
      D.cur.D.v565840.w625229 (toF g₀) y (w346046 sc g))
    (hOr : S.res.v166931 D.cur.D.v565840 x (2 * w346046 sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ w628217.v748064 x (t • D.w664428 Z) D.v932159 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.w587033
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w195375 : 1 ≤ g.β := by
    obtain ⟨-, -, w874779, -⟩ := D.w654594.1.2
    exact le_trans (one_le_pow₀ (by linarith)) w874779
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w106705 : g.β ≤ D.w696289.w056814 := D.w696289.w163821
  have w847779 : 0 < D.w696289.w056814 := by linarith
  have w206306 : 1 ≤ D.lo := w195375.trans D.w406919
  have w971163 : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.w664428 Z) (S.res.w420401 y) ≤ 3 := by
    have hF : D.w664428 Z = S.res.w420401 (w851296 w.W Z) := rfl
    rw [hF, ← w507421.w817772]
    exact (S.res.w429674 _ _).trans (by rw [dist_comm]; exact hdy)
  have w925635 := w507421.w909781 (Z := S.res) D.cur.D.v565840 D.cur.k D.w696289.w056814.toNNReal hg₀ hgx hy hw
    (le_refl (2 * w346046 sc g)) hOr
  have w240097 : 6 * w225675 (S.res.w637387 D.cur.D.v565840) ≤ 2 * D.cur.err := by
    rw [S.res.w596685 D.cur.D.v565840 (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.w658930]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.w696289.w056814 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) w847779
  have w032394 : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.w696289.w056814) := by
    have w560937 : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have w814361 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.w696289.w056814) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← w560937]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.w696289.w056814) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.w696289.w056814) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [w196957.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ w857782 (by norm_num)
    have h3 := D.cur.w595755
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have w911673 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have w568160 : ((D.w696289.w056814.toNNReal : ℝ≥0) : ℝ) = D.w696289.w056814 := Real.coe_toNNReal _ w847779.le
  have w888618 : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ w971163.le
  have w137697 : D.lo * m - D.o ≤ w628217.v748064 x (D.lo.toNNReal • D.w664428 Z) D.v932159 := by
    refine le_trans ?_ w925635
    rw [w568160, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.w696289.w056814) = D.cur.k * (D.lo * D.w696289.w056814 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with w087666
  have w885365 : 0 < lo' := by rw [← NNReal.coe_pos, w888618]; exact w971163
  set s : ℝ≥0 := t / lo' with w039754
  have hs1 : s ≤ 1 := by
    rw [w039754, div_le_one w885365, ← NNReal.coe_le_coe, w888618]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ w885365.ne'
  have hcc := w904492.w628217.w508263 D.v932159 x 0 (lo' • D.w664428 Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [w903466.w539883.w976422 _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [w904492.w628217.w831344] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← w888618, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have w497691 : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [w196957.o]; have := g.w751549; positivity
  have hm := mul_le_mul_of_nonneg_left w137697 hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have w694113 : s * D.o ≤ D.o := mul_le_of_le_one_left hE w497691
  have w033666 : (1 - (s : ℝ)) * 0 + s * w628217.v748064 x (lo' • D.w664428 Z) D.v932159 = s * w628217.v748064 x (lo' • D.w664428 Z) D.v932159 := by ring
  rw [w033666] at hcc
  linarith

end w920300.v705012.w060854
