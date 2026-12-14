module
public import P.M47776
public import P.M08891
public import P.M47222
import P.M31879
import P.M08120
import P.M25480

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W}

def w433116 (D : v873289 W) (n : ℕ) : w583508 W n := w901719 D n fun _ => 1 - w157580 p

open _root_.w357961.w080701.w368836 in
open w357961.w080701.w368836 in
private theorem w373365 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E)
    {x : W.M.F} (hx : v050344 (v040221 p j ∘ E) x) : w530770 (w851296 W E) x = w530770 (w851296 W (v040221 p j ∘ E)) x := by
  have hs : Finset.range j ⊆ Finset.range n := Finset.range_mono hj
  have hu := w261625 hE hs
  have hi : Indep (w697364 p (Finset.range n \ Finset.range j) E) (w697364 p (Finset.range j) E) :=
    w099685 hE Finset.sdiff_subset hs Finset.sdiff_disjoint
  have e : w851296 W E =
      w851296 W (w697364 p (Finset.range n \ Finset.range j) E) ⊞₂ w851296 W (w697364 p (Finset.range j) E) := by
    rw [w661912, ← (w878789 hi.symm).1, w982088 (j := n)]
    refine w715882 ((w143986).2 fun ω ω' e i hi' => ?_) (w800284 fun ω ω' e =>
      Prod.ext (funext fun i => e i (hs i.2)) (funext fun i => e i (Finset.sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, Finset.mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, Finset.mem_sdiff.2 ⟨hi', by simpa using h⟩⟩
  have hx' : v050344 (w697364 p (Finset.range j) E) x :=
    hx.mono (w800284 fun ω ω' e => (w925359 hj).2 fun l hl => e l (Finset.mem_range.2 hl))
  rw [e, w788366 hj]
  exact w627729 hi (w386961 hu.snd.1) (w866599 hu.snd.1) (w866599 hu.v206528.1) hx'

namespace w911996
variable (S : w911996 D)

def w083519 (n : ℕ) (E : w131897 → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, w727035 p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = w433116 D n E ∨ x = w851296 W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : w583508 W n := fun E =>
  S.Z (lam • w157580 p - γ) n E ⊞₂ lam • w433116 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : w131897 → ZMod (p ^ n)} {lam : ℝ≥0}

theorem w951578 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => w517652 _)

theorem w122130 (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  w551233.w204390 h h' _

theorem w006941 (hγ : w727035 p γ) (hE : w369767 E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (w551233.w185481 (Nat.zero_le n) hE)

theorem w907751 (hγ : w727035 p γ) (hj : j ≤ n) : w762319 (S.G γ n j) :=
  w551233.w990687 hj (S.w228972 γ j hγ)

theorem w301108 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) : v050344 (v040221 p j ∘ E) (S.G γ n j E) :=
  (S.w228972 γ j hγ).eqv.v062926 (w551233.w185481 hj hE)

theorem w200134 (hγ : w727035 p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : w369767 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E :=
  w551233.w258177 hj (fun β E hE => S.unit γ j β E hγ hE) β hE

theorem w723925 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) :
    w623087 (w532075 W n E) (S.G γ n j E) (w901719 D n (fun i => if i < j then γ else 0) E) := by
  have hr := w551233.w185481 hj hE
  have h := w611913 hj hE (S.w301108 hγ hj hE) ((w309439 (D := D) fun _ => hγ.1).eqv.v062926 hr)
    (S.w305471 γ j _ hγ hr)
  convert h using 1
  exact (w540388 hj (fun _ => hγ.1) hE).symm

theorem w308441 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) :
    w530770 (w851296 W E) (S.G γ n j E) = j * w254600 p γ := by
  rw [w373365 hj hE (S.w301108 hγ hj hE)]
  exact S.mass γ j _ hγ (w551233.w185481 hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem w902644 (hγ : w727035 p γ) (j i : ℕ) : w485894 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, w695525.w766684]

omit [W.IsDense] in
private theorem w284327 : w485894 p (1 - w157580 p) := w695525.w735187.v121055 w925589.1.1

omit [W.IsDense] in
private theorem w500852 (hγ : w727035 p γ) (μ : ℝ) : (γ μ * (1 - w157580 p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ v383305 p
  · simp [w157580, h]
  · simp [hγ.2 μ h]

omit [W.IsDense] [Fact p.Prime] in
private theorem w244948 : w157580 p + (1 - w157580 p) = 1 := by
  ext μ
  by_cases h : μ ∈ v383305 p <;> simp [w157580, h]

omit [W.IsDense] in
private theorem v581318 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • w157580 p := fun μ => by
  by_cases h : μ ∈ v383305 p
  · simpa [w157580, h] using le μ
  · simp [hγ.2 μ h]

omit [W.IsDense] in
private theorem w002013 (hγ : w727035 p γ) (lam : ℝ≥0) : w727035 p (lam • w157580 p - γ) :=
  (w925589.smul lam).v121055 hγ.1.1

theorem w810188 (n : ℕ) : w762319 (w433116 D n) := w309439 fun _ => w284327

include S in
private theorem w335412 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, w485894 p (δ i)) :
    w530770 (w901719 D n (low γ j) E) (w901719 D n δ E) = ∑ i ∈ Finset.range j, w025060 p γ (δ i) := by
  rw [(w625531 (w902644 hγ j) hδ 1 hE).2.2, D.w288990 (by have := S.w868376; omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂w099946 p = if i < j then w025060 p γ (δ i) else 0 :=
    fun i => by by_cases h : i < j <;> simp [low, h, w025060]
  simp only [e]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

include S in
private theorem w049391 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hj : j ≤ n) (hE : w369767 E) :
    w530770 (w901719 D n (low γ j) E) (w901719 D n (low γ' j') E) = (min j j' : ℕ) * w025060 p γ γ' := by
  rw [S.w335412 hγ hj hE (w902644 hγ' j')]
  have e : ∀ i, w025060 p γ (low γ' j' i) = if i < j' then w025060 p γ γ' else 0 := fun i => by
    by_cases h : i < j' <;> simp [low, h, w025060]
  have r : (Finset.range j).filter (· < j') = Finset.range (min j j') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [e, ← Finset.sum_filter, r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include S in
private theorem w328966 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) :
    w530770 (w901719 D n (low γ j) E) (w433116 D n E) = 0 := by
  rw [w433116, S.w335412 hγ hj hE fun _ => w284327]
  simp only [w025060, w500852 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem w642391 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) :
    w530770 (w901719 D n (low γ j) E) (w851296 W E) = j * w254600 p γ := by
  rw [← w918709 hE, S.w335412 hγ hj hE fun _ => w695525.w735187]
  simp [w025060, w254600]

private inductive v893965 (S : w911996 D) (n : ℕ) (E : w131897 → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | w324956 {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : w727035 p γ) (hj : j ≤ n) :
      v893965 S n E (S.G γ n j E) (w901719 D n (low γ j) E)
  | w433116 : v893965 S n E (w433116 D n E) (w433116 D n E)
  | top : v893965 S n E (w851296 W E) (w851296 W E)

omit [W.IsDense] in
private theorem w670066 {x : W.M.F} : Cone (S.w083519 n E) x ↔ ∃ y, Span (v893965 S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.w324956 hγ hj)⟩, ⟨_, .gen .w433116⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy => ih'.elim fun _ hy' => ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy => ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | w324956 hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | w433116 => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem w635785 (hγ : w727035 p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  w695525.w860638.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simpa using hj))

private theorem v893965.v062926 {S : w911996 D} (hE : w369767 E) {x y : W.M.F} (h : v893965 S n E x y) : v050344 E x := by
  cases h with
  | w324956 hγ hj => exact (S.w301108 hγ hj hE).mono (w368836.w733382 _ _)
  | w433116 => exact (w810188 n).eqv.v062926 hE
  | top => exact w866599 hE.1

private theorem w494348 (hγ : w727035 p γ) (hj : j ≤ n) (hE : w369767 E) {x y : W.M.F}
    (hx : v893965 S n E x y) : w530770 (w901719 D n (low γ j) E) y ≤ w530770 (S.G γ n j E) x := by
  cases hx with
  | w324956 hγ' hj' =>
    rw [S.w049391 hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | w433116 =>
    rw [S.w328966 hγ hj hE]
    exact w398690 (S.w907751 hγ hj) (S.w635785 hγ le_rfl hj) hE
      (((w810188 n).eqv.v062926 hE).w982659 hE.1)
  | top => rw [S.w642391 hγ hj hE, w044525, S.w308441 hγ hj hE]

private theorem w730880 (hE : w369767 E) {x y x' y' : W.M.F} (hx : v893965 S n E x y)
    (hx' : v893965 S n E x' y') : w530770 y y' ≤ w530770 x x' := by
  cases hx with
  | w324956 hγ hj => exact S.w494348 hγ hj hE hx'
  | _ =>
    cases hx' with
    | w324956 hγ hj =>
      rw [w044525, w044525 _ (S.G _ _ _ _)]
      exact S.w494348 hγ hj hE (by constructor)
    | _ => exact le_rfl

private theorem w164239 (hE : w369767 E) :
    ∃ w264715, w941028 (w532075 W n E) w264715 (w695525.w604208 D E) (v893965 S n E) := by
  obtain ⟨B, hB⟩ := hE.w763413
  obtain ⟨w224517, -, -, w990904, -⟩ := w802348 (D := D) hE hB
  refine ⟨_, w224517, w695525.w770315 hE, ?_, ?_, ?_, fun x y x' y' => S.w730880 hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    exact w990904 δ hδ
  · intro x y h
    cases h with
    | w324956 hγ hj => exact ⟨_, w902644 hγ _, rfl⟩
    | w433116 => exact ⟨_, fun _ => w284327, rfl⟩
    | top => exact ⟨_, fun _ => w695525.w735187, (w918709 hE).symm⟩
  · intro x y h
    cases h with
    | w324956 hγ hj => exact S.w723925 hγ hj hE
    | _ => exact w922032 (t := 0) rfl

theorem w152097 (hE : w369767 E) : w062227 {x | Cone (S.w083519 n E) x} ∧
    ∀ x, Cone (S.w083519 n E) x → w521195 x ∧ v050344 E x := by
  obtain ⟨w264715, G⟩ := S.w164239 hE
  refine ⟨?_, fun x hx => ?_⟩
  · convert G.w214263 using 1
    exact Set.ext fun _ => S.w670066
  obtain ⟨y, h⟩ := S.w670066.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.w119062 h
  refine ⟨by simpa using (w623087.w117678 hE (by have := S.w868376; omega) hδ (G.w882150 h)).1 0, ?_⟩
  exact h.w933115 (w140289 E).1 fun _ _ => v893965.v062926 hE

theorem w726535 (hγ : w727035 p γ) (hγ' : w727035 p γ') (hj : j ≤ n) (hE : w369767 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨w264715, G⟩ := S.w164239 hE
  refine G.w039021 (.gen (.w324956 (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (w625531 (w902644 hγ j) (w902644 hγ' j) 1 hE).1]
  exact .box (.gen (.w324956 hγ hj)) (.gen (.w324956 hγ' hj))

theorem w501587 (hγ : w727035 p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : w369767 E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨w264715, G⟩ := S.w164239 hE
  refine G.w039021 (.gen (.w324956 (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (w625531 (w902644 hγ j) (w902644 hγ j) c hE).2.1]
  exact .smul c (.gen (.w324956 hγ hj))

omit [W.IsDense] in
private theorem w182975 (hγ : w727035 p γ) (hj : j ≤ n) : Cone (S.w083519 n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem w196861 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, w727035 p (f i))
    (hj : j ≤ n) (hE : w369767 E) : S.G (∑ i ∈ s, f i) n j E = w381257 s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [w381257] using S.w501587 w727035.v665726 0 hj hE
  | insert a s ha ih =>
    have h := fun i (hi : i ∈ s) => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.w726535 (hf a (Finset.mem_insert_self a s)) (w727035.v078602 h) hj hE, ih h,
      w665105 (S.w152097 hE).1 ha fun i hi => S.w182975 (hf i hi) hj]

theorem w214842 (hE : w369767 E) : S.G (w157580 p) n n E ⊞₂ w433116 D n E = w851296 W E := by
  obtain ⟨w264715, G⟩ := S.w164239 hE
  refine G.w039021 (.box (.gen (.w324956 w925589 le_rfl)) (.gen .w433116)) ?_
  rw [w433116, ← (w625531 (w902644 w925589 n) (fun _ => w284327) 1 hE).1,
    w695525.w057658 (γ' := fun _ => 1) (fun i hi => by simp [low, hi, w244948]) E,
    w918709 hE]
  exact .gen .top

theorem w515524 (hγ : w727035 p γ) (hγ' : w727035 p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd : w727035 p (γ' - γ) := hγ'.v121055 hγ.1.1
  refine w368836.w995287 (w368836.w503721 (S.w907751 hγ (hj.trans hj'))
    (S.w907751 hγ hj').eqv (S.w907751 hd hj').eqv (S.w635785 hγ hj hj')) (fun _ _ => rfl)
    fun E hE => ?_
  rw [← S.w726535 hγ hd hj' hE, add_tsub_cancel_of_le le]

private theorem w934758 (lam : ℝ≥0) (hE : w369767 E) :
    S.G (lam • w157580 p) n n E ⊞₂ lam • w433116 D n E = lam • w851296 W E := by
  rw [S.w501587 w925589 lam le_rfl hE, ← w903466.w658576, S.w214842 hE]

theorem w862361 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) :
    Le (S.G γ n j) fun E => lam • w851296 W E :=
  w368836.w995287 (w368836.w503721 (S.w907751 hγ hj)
    (S.w907751 (w925589.smul lam) le_rfl).eqv ((w810188 n).eqv.smul lam)
    (S.w515524 hγ (w925589.smul lam) (w911996.v581318 hγ le) hj le_rfl)) (fun _ _ => rfl)
    fun _ hE => S.w934758 lam hE

private theorem w169297 (hγ : w727035 p γ) (lam : ℝ≥0) : Cone (S.w083519 n E) (S.co γ lam n E) := by
  refine .box ?_ (.smul lam (.gen (Or.inr (Or.inl rfl))))
  rw [← S.w951578]
  exact S.w182975 (w002013 hγ lam) le_rfl

theorem w994413 (hγ : w727035 p γ) (lam : ℝ≥0) (n : ℕ) : w762319 (S.co γ lam n) :=
  ⟨(S.w228972 _ n (w002013 hγ lam)).eqv.box ((w810188 n).eqv.smul lam), fun _ hE =>
    ((S.w152097 hE).2 _ (S.w169297 hγ lam)).1⟩

theorem w117004 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) (hE : w369767 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • w851296 W E := by
  have hK := (S.w152097 hE).1
  have hd := w002013 hγ lam
  simp only [co]
  rw [← S.w951578, ← hK.v084743 (S.w182975 hγ le_rfl) (S.w182975 hd le_rfl)
    (hK.smul lam _ (.gen (Or.inr (Or.inl rfl)))), ← S.w726535 hγ hd le_rfl hE,
    add_tsub_cancel_of_le (w911996.v581318 hγ le), S.w934758 lam hE]

theorem w724711 (hγ : w727035 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : w369767 E) :
    w530770 (S.G γ n j E) (S.co γ lam n E) = j * (lam * w254600 p γ - w025060 p γ γ) := by
  have h := (S.w152097 hE).1.add _ (S.w182975 hγ le_rfl) _ (S.w169297 hγ lam) _ (S.w182975 hγ hj)
  rw [S.w117004 hγ le hE, w659468, w044525, S.w308441 hγ hj hE,
    S.gram γ γ n j n E hγ hγ hj le_rfl hE, min_eq_left hj] at h
  linear_combination -h

theorem w500293 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod (p ^ n)}
    (hE : w369767 fun ω α => E α ω) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ α x, Cone (S.w083519 n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, w521195 x ∧ v050344 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.w083519 n (E α)) x → Cone (S.w083519 n (E α')) x' →
        w530770 x x' = 0 := by
  obtain ⟨hu, hi⟩ := w834876.1 hE
  obtain ⟨ℒ, w900957, sub, hN, -⟩ :=
    w895519 hi (fun α => (S.w152097 (hu α)).1) fun α x hx => (S.w152097 (hu α)).2 x hx
  refine ⟨ℒ, w900957, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' => ?_⟩
  have h2 : w369767 (v908891 (E α) (E α')) := hE.comp (w904530
    ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y => ⟨Pi.single α y.1 + Pi.single α' y.2, by simp [e, e.symm]⟩)
  have h1 := (S.w152097 (hu α)).2 x hx
  have h := w368836.w627729 h2.v255836 h1.1 h1.2 (w140289 _).1.zero
    ((S.w152097 (hu α')).2 x' hx').2
  rwa [w360789, w468558] at h

end w911996
end w357961.w534253.w357961.w560388
