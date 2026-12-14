module
public import P.M97185
public import P.M40657
public import P.M25146
public import P.M34832
public import P.M53066
public import P.M64342
public import P.M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w920300.v705012
open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w196957

variable {w : w178017 L} {sc : w816080} {g : w566519} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {w743383 w700772 : Type} [Fintype w743383] [DecidableEq w743383] [Fintype w700772] [DecidableEq w700772] {N : ℕ} [NeZero N]
  {w340002 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (w340002 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : v916385 w.toExt} {p : v921748 L}
  {S : w379801 w.tov166225 cp p} (D : w196957 w sc g c σ₀ w743383 w700772 N w340002 C S)

variable {D}

theorem w255323 (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.w125775 - D.o ≤ w628217.v748064 (D.v749107 v) (t • D.w664428 fun o => (D.w248530 v o, D.w696289.T₀ o)) D.v932159 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.w587033
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w195375 : 1 ≤ g.β := by
    obtain ⟨-, -, w874779, -⟩ := D.w654594.1.2
    exact le_trans (one_le_pow₀ (by linarith)) w874779
  have w206306 : 1 ≤ D.lo := w195375.trans D.w406919
  have w384177 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.w518708
  have w141772 : w704569 (w.w623945 1 (D.w696289.U (.inr D.w696289.j))) D.w696289.T₁ := fun o o' h => by
    simp only [w178017.w623945]; rw [D.w696289.w380393 D.w696289.j o o' h]
  obtain ⟨w763150, _, _, w842139⟩ := w044571.w077510 w p D.w696289.X D.w696289.T₀ D.w696289.T₁ D.w696289.w405995 D.w696289.w868008.2
    D.w696289.w630560 D.w696289.w590745 (w.w623945 1 (D.w696289.U (.inr D.w696289.j))) w141772
  have w336062 : w369767 (fun o => (D.w248530 v o, D.w696289.T₀ o)) := (w842139 (D.ul v)).1
  have hcard : (Fintype.card (w778835 w.D N × w743383) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have w070265 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos w595136 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.w696289.w868008.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul w070265 D.w696289.w630560 (by positivity) (Real.exp_pos _).le
  have w463900 := w060854.w430518 hT (NumberField.house_nonneg _) (D.w671160 v)
  have hκ : v780494 (fun o => (fun z : w778835 w.D N × w743383 => w136914 (w.v072991 1) z.1) (D.w248530 v o, D.w696289.T₀ o) ≠
      D.w696289.V none o + D.ul v * D.w696289.V (some (.inr D.w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ := w723874.v068534 D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      w704569 (D.w696289.U γ) fun o => (D.w248530 v o, D.w696289.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.w696289.w459856 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, w590547, hyc⟩ := D.cur.w685399 (D.ul v) (D.off v) w463900 D.lo w206306 w384177 (w778835 w.D N × w743383) hcard
    _ w336062 (fun z => w136914 (w.v072991 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [w087899.w955515 D] at hyc
  have hg₀ : (w025540 (D.w696289.τ • D.ul v)).det = 1 := by simp [w025540, Matrix.det_fin_two_of]
  have hgx : (w025540 (D.w696289.τ • D.ul v)).map p.1.ι = w004295 (D.v749107 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w025540, w004295, w196957.v749107]
  exact w060854.w003774 D (D.v749107 v) _ hg₀ hgx _ w336062.1 D.w125775 y hyI w590547 hyc (D.ord v _) t ht

theorem w179061 (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.w340011 - D.o ≤ w628217.v748064 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) (t • D.w664428 D.w696289.X) D.v932159 := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.w587033
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w195375 : 1 ≤ g.β := by
    obtain ⟨-, -, w874779, -⟩ := D.w654594.1.2
    exact le_trans (one_le_pow₀ (by linarith)) w874779
  have w206306 : 1 ≤ D.lo := w195375.trans D.w406919
  have w384177 : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.w518708
  obtain ⟨hX, -, -⟩ := w250976.1 D.w696289.w405995
  have hcard : (Fintype.card (w778835 w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have w595136 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have w070265 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos w595136 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.w696289.w868008.2
    exact w070265.trans (Real.exp_le_exp.2 (by linarith))
  have w463900 := w060854.w430518 hT (NumberField.house_nonneg _) (D.w671160 D.c₀)
  have hκ : v780494 (fun o => (fun z : w778835 w.D N => w136914 (w.v072991 1) z) (D.w696289.X o) ≠
      D.w696289.V none o + D.ul D.c₀ * D.w696289.V (some (.inr D.w696289.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [v724198.w206529 (fun o h => h (by simp [D.w486850, w646399.V, w178017.w623945]))]
    positivity
  obtain ⟨y, hyI, w590547, hyc⟩ := D.cur.w685399 (D.ul D.c₀) (D.off D.c₀) w463900 D.lo w206306 w384177 (w778835 w.D N) hcard
    D.w696289.X hX (fun z => w136914 (w.v072991 1) z) hκ ∅ (by simp) (by simp)
  rw [w087899.w711525 D] at hyc
  have w167635 : D.v749107 D.c₀ = ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) := by simp [w196957.v749107, D.w486850]
  have hg₀ : (w025540 (D.w696289.τ • D.ul D.c₀)).det = 1 := by simp [w025540, Matrix.det_fin_two_of]
  have hgx : (w025540 (D.w696289.τ • D.ul D.c₀)).map p.1.ι = w004295 ((0 : w637941 p.1.P) : OnePoint (w637941 p.1.P)) := by
    rw [← w167635]; ext i j; fin_cases i <;> fin_cases j <;> simp [w025540, w004295, w196957.v749107]
  have hOr : S.res.v166931 D.cur.D.v565840 (D.v749107 D.c₀) (2 * w346046 sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [w167635] at hOr
  exact w060854.w003774 D _ _ hg₀ hgx D.w696289.X hX.1 D.w340011 y hyI w590547 hyc hOr t ht

end w196957

end w920300.v705012
