module
public import P.M30832
public import P.M21443
public import P.M95214
import P.M31879
import P.M80197
import P.M26091

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

def w433116 (D : v873289 W) (n : ℕ) : w583508 W n := w901719 D n fun _ => 1 - w157580 p

open w357961.w080701.w368836 in
private theorem w373365 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) {x : W.M.F}
    (hx : v050344 (v040221 p j ∘ E) x) : w530770 (w851296 W E) x = w530770 (w851296 W (v040221 p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.w763413
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := w097402 hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := w250976.1 (w261625 hE (Finset.range_subset_range.2 hj))
  have fix : v050344 (w697364 p (Finset.range j) E) x :=
    hx.mono (w800284 fun _ _ e => (w925359 hj).2 (by simpa using e))
  rw [← hB.top, split.w076362.1, h₁.top, h₂.top, w661912,
    w627729 ind.symm (w386961 u'.1) (w866599 u'.1) (w866599 u.1) fix, ← w788366 hj]

namespace w911996
variable (S : w911996 D)

def w083519 (n : ℕ) (E : w131897 → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, w727035 p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = w433116 D n E ∨ x = w851296 W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : w583508 W n := fun E =>
  S.Z (lam • w157580 p - γ) n E ⊞₂ lam • w433116 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : w131897 → ZMod (p ^ n)} {lam : ℝ≥0}

theorem w951578 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => w517652 _)
theorem w122130 (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := w551233.w204390 h h' _
theorem w006941 (hγ : w727035 p γ) (hE : w369767 E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (w551233.w185481 n.zero_le hE)
theorem w907751 (hγ : w727035 p γ) (hj : j ≤ n) : w762319 (S.G γ n j) := w551233.w990687 hj (S.w228972 γ j hγ)
theorem w301108 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) : v050344 (v040221 p j ∘ E) (S.G γ n j E) :=
  (S.w228972 γ j hγ).eqv.v062926 (w551233.w185481 hj hE)
theorem w200134 (hγ : w727035 p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := w551233.w258177 hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem w723925 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) :
    w623087 (w532075 W n E) (S.G γ n j E) (w901719 D n (fun i => if i < j then γ else 0) E) := by
  have low := w551233.w185481 hj hE
  rw [← w540388 hj (fun _ => hγ.1) hE]
  exact w611913 hj hE (S.w301108 hγ hj hE) ((w309439 fun _ => hγ.1).eqv.v062926 low) (S.w305471 γ j _ hγ low)
theorem w308441 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) : w530770 (w851296 W E) (S.G γ n j E) = j * w254600 p γ :=
  (w373365 hj hE (S.w301108 hγ hj hE)).trans (S.mass γ j _ hγ (w551233.w185481 hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem w902644 (hγ : w727035 p γ) (j i : ℕ) : w485894 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, w695525.w766684]
omit [W.IsDense] in
private theorem w284327 : w485894 p (1 - w157580 p) := w695525.w735187.v121055 (w925589 (p := p)).1.1
omit [W.IsDense] in
private theorem w500852 (hγ : w727035 p γ) (μ : ℝ) : (γ μ * (1 - w157580 p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ v383305 p
  · simp [w157580, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem w244948 : w157580 p + (1 - w157580 p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ v383305 p <;> simp [w157580, hμ]
omit [W.IsDense] in
private theorem v581318 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • w157580 p := fun μ => by
  by_cases hμ : μ ∈ v383305 p
  · simpa [w157580, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem w002013 (hγ : w727035 p γ) (lam : ℝ≥0) : w727035 p (lam • w157580 p - γ) := (w925589.smul lam).v121055 hγ.1.1

theorem w810188 (n : ℕ) : w762319 (w433116 D n) := w309439 fun _ => w284327

include S in
private theorem w335412 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, w485894 p (δ i)) :
    w530770 (w901719 D n (low γ j) E) (w901719 D n δ E) = ∑ i ∈ Finset.range j, w025060 p γ (δ i) := by
  rw [(w625531 (w902644 hγ j) hδ 1 hE).2.2, D.w288990 (by have := S.w868376; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), w025060]
include S in
private theorem w049391 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hj : j ≤ n) (hE : w369767 E) :
    w530770 (w901719 D n (low γ j) E) (w901719 D n (low γ' j') E) = (min j j' : ℕ) * w025060 p γ γ' := by
  rw [S.w335412 hγ hj hE (w902644 hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, w025060],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem w328966 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) :
    w530770 (w901719 D n (low γ j) E) (w433116 D n E) = 0 := by
  rw [w433116, S.w335412 hγ hj hE fun _ => w284327]
  simp only [w025060, w500852 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem w642391 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) :
    w530770 (w901719 D n (low γ j) E) (w851296 W E) = j * w254600 p γ := by
  rw [← w918709 (D := D) hE, S.w335412 hγ hj hE fun _ => w695525.w735187]
  simp [w025060, w254600]

private inductive v893965 (S : w911996 D) (n : ℕ) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | w324956 {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : w727035 p γ) (hj : j ≤ n) : v893965 S n E (S.G γ n j E) (w901719 D n (low γ j) E)
  | w433116 : v893965 S n E (w433116 D n E) (w433116 D n E)
  | top : v893965 S n E (w851296 W E) (w851296 W E)

omit [W.IsDense] in
private theorem w670066 {x : W.M.F} : Cone (S.w083519 n E) x ↔ ∃ y, Span (v893965 S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.w324956 hγ hj)⟩, ⟨_, .gen .w433116⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | w324956 hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | w433116 => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem w635785 (hγ : w727035 p γ) (hj : j ≤ j') (hj' : j' ≤ n) : Le (S.G γ n j) (S.G γ n j') :=
  w695525.w860638.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem v893965.v062926 {S : w911996 D} (hE : w369767 E) {x y : W.M.F} (h : v893965 S n E x y) : v050344 E x := by
  cases h with
  | w324956 hγ hj => exact (S.w907751 hγ hj).eqv.v062926 hE
  | w433116 => exact (w810188 n).eqv.v062926 hE
  | top => exact w866599 hE.1

private theorem w494348 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) {x y : W.M.F} (hx : v893965 S n E x y) :
    w530770 (w901719 D n (low γ j) E) y ≤ w530770 (S.G γ n j E) x := by
  have fix := hx.v062926 hE
  cases hx with
  | w324956 hγ' hj' => exact ((S.w049391 hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | w433116 =>
    exact (S.w328966 hγ hj hE).trans_le (w398690 (S.w907751 hγ hj) (S.w635785 hγ le_rfl hj) hE (fix.w982659 hE.1))
  | top => rw [S.w642391 hγ hj hE, w044525, S.w308441 hγ hj hE]

private theorem w730880 (hE : w369767 E) {x y x' y' : W.M.F} (hx : v893965 S n E x y) (hx' : v893965 S n E x' y') :
    w530770 y y' ≤ w530770 x x' := by
  cases hx with
  | w324956 hγ hj => exact S.w494348 hγ hj hE hx'
  | w433116 =>
    cases hx' with
    | w324956 hγ hj => rw [w044525, w044525 (w433116 D n E)]; exact S.w494348 hγ hj hE .w433116
    | w433116 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | w324956 hγ hj => rw [w044525, w044525 (w851296 W E)]; exact S.w494348 hγ hj hE .top
    | w433116 => exact le_rfl
    | top => exact le_rfl

private theorem w164239 (hE : w369767 E) : ∃ w264715, w941028 (w532075 W n E) w264715 (w695525.w604208 D E) (v893965 S n E) := by
  obtain ⟨B, hB⟩ := hE.w763413
  obtain ⟨w224517, -, -, w990904, -⟩ := w802348 (D := D) hE hB
  refine ⟨w735784 W n B E, w224517, w695525.w770315 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.w730880 hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact w990904 γ hγ
  · cases hx with
    | w324956 hγ hj => exact ⟨_, w902644 hγ _, rfl⟩
    | w433116 => exact ⟨_, fun _ => w284327, rfl⟩
    | top => exact ⟨_, fun _ => w695525.w735187, (w918709 hE).symm⟩
  · cases hx with
    | w324956 hγ hj => exact S.w723925 hγ hj hE
    | w433116 => exact w623087.v419109 _ _
    | top => exact w623087.v419109 _ _

theorem w152097 (hE : w369767 E) : w062227 {x | Cone (S.w083519 n E) x} ∧
    ∀ x, Cone (S.w083519 n E) x → w521195 x ∧ v050344 E x := by
  obtain ⟨_, G⟩ := S.w164239 hE
  simp only [S.w670066]
  refine ⟨G.w214263, fun x ⟨y, hx⟩ => ⟨?_, hx.w933115 (w140289 E).1 fun _ _ h => h.v062926 hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.w119062 hx
  simpa using ((G.w882150 hx).w117678 hE (by have := S.w868376; omega) hγ).1 0

theorem w726535 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hj : j ≤ n) (hE : w369767 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.w164239 hE
  refine G.w039021 (.gen (.w324956 (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (w625531 (w902644 hγ j) (w902644 hγ' j) 1 hE).1]
  exact .box (.gen (.w324956 hγ hj)) (.gen (.w324956 hγ' hj))
theorem w501587 (hγ : w727035 p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : w369767 E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.w164239 hE
  refine G.w039021 (.gen (.w324956 (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    w695525.w158565 hE (w902644 hγ j)]
  exact .smul c (.gen (.w324956 hγ hj))
omit [W.IsDense] in
private theorem w182975 (hγ : w727035 p γ) (hj : j ≤ n) : Cone (S.w083519 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem w196861 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, w727035 p (f i)) (hj : j ≤ n) (hE : w369767 E) :
    S.G (∑ i ∈ s, f i) n j E = w381257 s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.w501587 w727035.v665726 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, w727035 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [w665105 (S.w152097 hE).1 ha fun i hi => S.w182975 (hf i hi) hj, Finset.sum_insert ha,
      S.w726535 (hf a (Finset.mem_insert_self a s)) (w727035.v078602 hs) hj hE, ih hs]
theorem w214842 (hE : w369767 E) : S.G (w157580 p) n n E ⊞₂ w433116 D n E = w851296 W E := by
  obtain ⟨_, G⟩ := S.w164239 hE
  refine G.w039021 ?_ (.gen .top)
  have w433768 : w901719 D n (low (w157580 p) n) E ⊞₂ w433116 D n E = w851296 W E := by
    rw [w433116, ← (w625531 (w902644 w925589 n) (fun _ => w284327) 1 hE).1, ← w918709 (D := D) hE]
    exact w695525.w057658 (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, w244948]) E
  rw [← w433768]
  exact .box (.gen (.w324956 w925589 le_rfl)) (.gen .w433116)

private theorem w503721 {x y y' z : w583508 W n} (hx : w762319 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y)
    (hz : ∀ E, w369767 E → y E ⊞₂ y' E = z E) : Le x z :=
  v171196.2 (w405072.2 fun E hE => hz E hE ▸ w074979.box hx (hy.v062926 hE) (hy'.v062926 hE) (w405072.1 (v171196.1 h) E hE))

theorem w515524 (hγ : w727035 p γ) (hγ' : w727035 p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.v121055 hγ.1.1
  refine w503721 (S.w907751 hγ (hj.trans hj')) (S.w907751 hγ hj').eqv (S.w907751 diff hj').eqv (S.w635785 hγ hj hj')
    fun E hE => ?_
  rw [← S.w726535 hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem w934758 (lam : ℝ≥0) (hE : w369767 E) :
    S.G (lam • w157580 p) n n E ⊞₂ lam • w433116 D n E = lam • w851296 W E := by
  rw [S.w501587 w925589 lam le_rfl hE, ← w658576, S.w214842 hE]

theorem w862361 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : Le (S.G γ n j) fun E => lam • w851296 W E :=
  w503721 (S.w907751 hγ hj) (S.w907751 (w925589.smul lam) le_rfl).eqv ((w810188 n).eqv.smul lam)
    (S.w515524 hγ (w925589.smul lam) (v581318 hγ le) hj le_rfl) fun _ => S.w934758 lam

private theorem w169297 (hγ : w727035 p γ) (lam : ℝ≥0) : Cone (S.w083519 n E) (S.co γ lam n E) := by
  rw [co, ← S.w951578]
  exact (S.w182975 (w002013 hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem w994413 (hγ : w727035 p γ) (lam : ℝ≥0) (n : ℕ) : w762319 (S.co γ lam n) :=
  ⟨(S.w228972 _ n (w002013 hγ lam)).eqv.box ((w810188 n).eqv.smul lam),
    fun _ hE => ((S.w152097 hE).2 _ (S.w169297 hγ lam)).1⟩
theorem w117004 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) (hE : w369767 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • w851296 W E := by
  rw [co, ← S.w951578, ← (S.w152097 hE).1.v084743 (S.w182975 hγ le_rfl) (S.w182975 (w002013 hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.w726535 hγ (w002013 hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (v581318 hγ le), S.w934758 lam hE]
theorem w724711 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : w369767 E) :
    w530770 (S.G γ n j E) (S.co γ lam n E) = j * (lam * w254600 p γ - w025060 p γ γ) := by
  have add := (S.w152097 hE).1.add _ (S.w182975 hγ le_rfl) _ (S.w169297 hγ lam) _ (S.w182975 hγ hj)
  rw [S.w117004 hγ le hE, w659468, w044525, S.w308441 hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem w500293 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) : ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ α x, Cone (S.w083519 n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, w521195 x ∧ v050344 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.w083519 n (E α)) x → Cone (S.w083519 n (E α')) x' → w530770 x x' = 0 := by
  obtain ⟨w405995, ind⟩ := w834876.1 hE
  have one := fun α => S.w152097 (w405995 α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := w895519 ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    w145035 (w250976.1 (w695525.w644385 hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end w911996
end w357961.w560388
