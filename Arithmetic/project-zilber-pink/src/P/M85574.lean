module

public import P.M63347
public import P.M98904
import P.M11882
import P.M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466 w352097
namespace v232698
variable {R : w913560} (S : v232698 R)
abbrev w769829 := w357961.w075803.w769829 R S.lam S.A
abbrev w668408 := w357961.w075803.w668408 S.d R S.lam
abbrev v208099 := w357961.w075803.v208099 S.d R S.lam
abbrev w083006 := w357961.w075803.w083006 S.d R S.lam
abbrev w733139 := w357961.w075803.w733139 S.d R S.lam
abbrev w154632 := w357961.w075803.w154632 S.d R S.lam
def ht (y : ℕ → S.A.M.F) : ℝ := w973788 R.U fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)

theorem w040137 (g : w675311) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y := by
  exact (isometry_smul _ (g i)).lipschitzWith
theorem w396783 (g : w675311) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by simp [w058570.v050755, w058570.w396783]⟩
def w415434 (g : w675311) : S.w769829 → S.w769829 :=
  (w758492.w364122 (fun i y => g i • y) 1 (S.w040137 g) (S.w396783 g)).choose
theorem w743507 (a : ℝ≥0) (i : ℕ) :
    LipschitzWith 1 fun y : S.A.M.F => (y.v311397 (a * S.lam i)).w219048 := by
  exact .of_dist_le_mul fun x y =>
    (w560912.w473092 (w136977 S.A) _ _).trans ((w560912.w743507 (a * S.lam i)).dist_le_mul x y)
theorem w291664 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).v311397 (a * S.lam i)).w219048) 0 ≤ C := by
  exact ⟨0, .of_forall fun i => by rw [w352097.w291664, w560912.w598705, dist_self, mul_zero]⟩
def w179099 (a : ℝ≥0) : S.w769829 → S.w769829 :=
  (w758492.w364122 (fun i y => (y.v311397 (a * S.lam i)).w219048) 1 (S.w743507 a) (S.w291664 a)).choose

private abbrev v930451 := w857404 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem w001342 (g : w675311) : LipschitzWith 1 (S.w415434 g) := by
  exact (w758492.w364122 _ 1 (S.w040137 g) (S.w396783 g)).choose_spec.1
private def v930451.map {S : v232698 R} (f : ℕ → S.A.M.F → S.A.M.F) (w994276 : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.v930451) : S.v930451 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (w994276 i).dist_le_mul (p.val i) 0)
      (abs_nonneg _)) hi⟩
private def v930451.v481252 {S : v232698 R} (g : w675311) : S.v930451 → S.v930451 :=
  v930451.map (fun i y => g i • y) (S.w040137 g) fun i => S.A.tow058570.w396783 (g i)
private def v930451.v311397 {S : v232698 R} (a : ℝ≥0) : S.v930451 → S.v930451 :=
  v930451.map (fun i y => (y.v311397 (a * S.lam i)).w219048) (S.w743507 a) fun i => by
    rw [w352097.w291664, w560912.w598705]

private theorem w414370 (g : w675311) (p : S.v930451) : S.w415434 g (w758492.mk p) = w758492.mk (p.v481252 g) := by
  exact (w758492.w364122 _ 1 (S.w040137 g) (S.w396783 g)).choose_spec.2 p _ fun _ => rfl
private theorem w059096 (a : ℝ≥0) (p : S.v930451) : S.w179099 a (w758492.mk p) = w758492.mk (p.v311397 a) := by
  exact (w758492.w364122 _ 1 (S.w743507 a) (S.w291664 a)).choose_spec.2 p _ fun _ => rfl
variable {S} {x z : S.w769829} {y y' : ℕ → S.A.M.F}
private theorem v930451.w844922 (p q : S.v930451) :
    Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (w758492.mk p) (w758492.mk q))) := by
  exact (w758492.w844922 p q).congr fun i => w226807 S i _
private theorem v930451.rep (p : S.v930451) (h : S.w668408 y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    S.v208099 y (w758492.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, w758492.v116813.2 (e.congr fun i => (w226807 S i _).symm)⟩
  filter_upwards [hC, e.eventually (Iic_mem_nhds one_pos)] with i h₁ h₂
  rw [w226807] at h₁ ⊢
  have := div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i))
    (Nat.cast_nonneg (S.lam i))
  rw [add_div] at this
  linarith
private theorem w719174 (h : (fun i => (y i).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine (h.add (w118561 S (squeeze_zero_norm (fun i => ?_) e))).congr_left
    fun i => add_sub_cancel _ _
  rw [norm_div, Real.norm_natCast, Real.norm_eq_abs, abs_sub_comm]
  exact div_le_div_of_nonneg_right (w560912.w869930 (w136977 S.A) _ _) (Nat.cast_nonneg _)
private theorem w892854 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  exact w815415 S (h.mono fun i hi => by rwa [abs_of_nonneg dist_nonneg])
private theorem w112034 (c : ℝ≥0) :
    (fun i => ((⌈(c : ℝ) * S.lam i⌉₊ : ℕ) : ℝ)) =O[(R.U : Filter ℕ)]
      fun i => R.J i ^ (1 / 10 : ℝ) := by
  simpa using w235287 (fun i => by positivity) ((w503979 S).const_mul_left _) 0
private theorem w668408.w104495 (h : S.w668408 y) (fin : ∀ i, S.A.w152852 (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  exact (IsBigO.of_norm_le fun i => by
    rw [Real.norm_of_nonneg (S.d.w285291 (fin i))]; exact le i).trans (h.height.const_mul_left t)
theorem v208099.w844922 (h : S.v208099 y x) (h' : S.v208099 y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact v930451.w844922 ⟨y, hy⟩ ⟨y', hy'⟩
theorem v208099.w826453 (h : S.v208099 y x) (h' : S.v208099 y' z) :
    Tendsto (fun i => w903466.w530770 (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ)
      (𝓝 (w903466.w530770 x z)) := by
  obtain ⟨-, hy, rfl⟩ := h
  obtain ⟨-, hy', rfl⟩ := h'
  exact (w758492.w826453 (⟨y, hy⟩ : S.v930451) ⟨y', hy'⟩).congr fun i => by ring
theorem v208099.w795797 (h : S.v208099 y x) :
    Tendsto (fun i => w903466.w225675 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (w903466.w225675 x)) ∧
    Tendsto (fun i => w903466.w225675 (y i).w219048 / S.lam i) (R.U : Filter ℕ) (𝓝 (w903466.w225675 x)) ∧
    Tendsto (fun i => dist (y i) (y i).w219048 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  obtain ⟨ha, hy, rfl⟩ := h
  have n₁ := (w758492.w795797 (⟨y, hy⟩ : S.v930451)).congr
    (f₂ := fun i => w903466.w225675 (y i) / S.lam i) fun i => w226807 S i _
  have n₃ : Tendsto (fun i => dist (y i) (y i).w219048 / S.lam i) R.U (𝓝 0) := by
    simpa [w352097.w979750 (w136977 S.A), abs_div] using
      ha.mean.tendsto_div_nhds_zero.abs
  refine ⟨n₁, n₁.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) n₃), n₃⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (Nat.cast_nonneg _)
theorem w668408.w809363 (h : S.w668408 y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧
      0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := w712902 S h.height
  have t := w329950 R.U hC
  refine ⟨t, ge_of_tendsto t ?_⟩
  filter_upwards [w627796 S] with i hi
  exact div_nonneg (S.d.w285291 (h.fin i)) hi.le
theorem w668408.v153612 (h : S.w668408 y)
    (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), w903466.w225675 (y i) ≤ C * S.lam i) :
    ∃ x, S.v208099 y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨w758492.mk ⟨y, C, ?_⟩, h, _, rfl⟩
  filter_upwards [hC, w582702 S] with i hi hl
  rw [w226807, div_le_iff₀ (by linarith)]
  exact hi
theorem v208099.v886026 (h : S.v208099 y x) (h' : S.w668408 y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.v208099 y' x := by
  obtain ⟨-, hy, rfl⟩ := h
  exact v930451.rep ⟨y, hy⟩ h' e
theorem w792601 (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ w904492.w327685 (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.w668408 y' ∧ (∀ i, w904492.w327685 (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  obtain ⟨y', k, e⟩ : ∃ y' : ℕ → S.A.M.F, (∀ i, S.A.w152852 (y' i) ∧ w904492.w327685 (y' i) (ρ i)) ∧
      y' =ᶠ[(R.U : Filter ℕ)] y :=
    ⟨fun i => if S.A.w152852 (y i) ∧ w904492.w327685 (y i) (ρ i) then y i else 0, fun i => by
      dsimp only
      split_ifs with hi
      exacts [hi, ⟨.v665726, w904492.w327685.v665726.v558824 (Nat.zero_le _)⟩], h.mono fun i hi => ite_eq_left hi⟩
  exact ⟨y', ⟨fun i => (k i).1, ⟨ρ, fun i => (k i).2, hρ⟩,
    hm.congr' (e.fun_comp w560912.v463997).symm .rfl,
    hD.congr' (e.fun_comp S.d.D).symm .rfl⟩, fun i => (k i).2, e⟩
private theorem w668408.w161048 (h : S.w668408 y) (h' : S.w668408 y') {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y := by
  refine le_of_tendsto_of_tendsto (w668408.w809363 h').1 ((w668408.w809363 h).1.const_mul t) ?_
  filter_upwards [w627796 S] with i hi
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem w647756 : S.v208099 (fun _ => 0) 0 := by
  refine ⟨⟨fun _ => .v665726, ⟨fun _ => 0, fun _ => w904492.w327685.v665726, ?_⟩, ?_, ?_⟩, _, w758492.v974325⟩
  · simp only [Nat.cast_zero]; exact isBigO_zero _ _
  · simp only [w560912.w745794]; exact isLittleO_zero _ _
  · simp only [v622112.w379477]; exact isBigO_zero _ _
private theorem w668408.box (h : S.w668408 y) (h' : S.w668408 y') :
    S.w668408 (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, hρ, w873977⟩ := h.range
  obtain ⟨ρ', w694965, w222874⟩ := h'.range
  have box (i : ℕ) := w977116 S.d S.hA.nonneg S.hA.box (r := ρ i + ρ' i + 1) (by omega)
    (h.fin i) (h'.fin i) ((hρ i).v558824 (by omega)) ((w694965 i).v558824 (by omega))
  have m := (w896932 S (f := fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ))
    (by simpa using (w873977.add w222874).add (w952201 R 1))).const_mul_left (2 * S.c₀)
  have adm : S.w668408 (fun i => y i ⊞₂ y' i) := ⟨fun i => (h.fin i).box (h'.fin i),
    ⟨_, fun i => (hρ i).box (w694965 i), by push_cast; exact w873977.add w222874⟩,
    by simpa only [w560912.w115079] using h.mean.add h'.mean,
    (IsBigO.of_norm_le fun i => by
      rw [Real.norm_of_nonneg (S.d.w285291 ((h.fin i).box (h'.fin i)))]
      exact box i).trans ((h.height.add h'.height).add m.isBigO)⟩
  refine ⟨adm, (le_of_tendsto_of_tendsto (w668408.w809363 adm).1 (((w668408.w809363 h).1.add
    (w668408.w809363 h').1).add m.tendsto_div_nhds_zero) ?_).trans_eq (add_zero _)⟩
  filter_upwards [w627796 S] with i hi
  exact (div_le_div_of_nonneg_right (box i) hi.le).trans_eq (by ring)
theorem v208099.box (h : S.v208099 y x) (h' : S.v208099 y' z) :
    S.v208099 (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ha', hy', rfl⟩ := h'
  have hb := w668408.box ha ha'
  obtain ⟨⟨w, w821038⟩, hw, e⟩ := w758492.w935435 (⟨y, hy⟩ : S.v930451) ⟨y', hy'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext hw
  exact ⟨⟨hb.1, w821038, e⟩, hb.2⟩
theorem v208099.smul (h : S.v208099 y x) (t : ℝ≥0) : ∃ y', S.v208099 y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, w904492.w327685 (y i) ρ → w904492.w327685 (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨ha, hy, rfl⟩ := h
  choose y' fin le w305471 w501155 using fun i => w317189 S.d (ha.fin i) t
  obtain ⟨ρ, hρ, w873977⟩ := ha.range
  have e := w892854 (y := fun i => t • y i) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (w305471 i))
  have adm : S.w668408 y' := ⟨fin, ⟨_, fun i => w501155 i _ (hρ i),
      w235287 (fun i => by positivity) (w873977.const_mul_left _) 1⟩,
    w719174 (by simpa only [w560912.w064075] using ha.mean.const_mul_left (t : ℝ)) e,
    w668408.w104495 ha fin le⟩
  refine ⟨y', ?_, w668408.w161048 ha adm le, w305471, w501155⟩
  exact v930451.rep (w758492.w132716 t ⟨y, hy⟩) adm e
theorem v208099.v481252 (h : S.v208099 y x) (g : w675311) :
    S.v208099 (fun i => g i • y i) (S.w415434 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, w873977⟩ := ha.range
  have hD i : S.d.D (g i • y i) = S.d.D (y i) := S.d.w316874 (g i) (ha.fin i)
  have adm : S.w668408 (fun i => g i • y i) :=
    ⟨fun i => (ha.fin i).v481252 (g i), ⟨ρ, fun i => w028290 (hρ i) (g i), w873977⟩,
      ha.mean.congr_left fun i => (S.A.tow058570.w882102 (g i) (y i)).symm,
      ha.height.congr_left fun i => (hD i).symm⟩
  exact ⟨⟨adm, _, S.w414370 g ⟨y, hy⟩⟩, by simp only [v232698.ht, hD]⟩
theorem v208099.v311397 (h : S.v208099 y x) (a : ℝ≥0) : ∃ y', S.v208099 y' (S.w179099 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).v311397 (a * S.lam i)).w219048) ≤ 3) ∧
    ∀ i, w904492.w327685 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨ha, hy, rfl⟩ := h
  obtain ⟨ρ, hρ, -⟩ := ha.range
  choose y' fin le w305471 w501155 using fun i => w866923 S.d (ha.fin i) (hρ i) (a * S.lam i)
  have w980239 i : w904492.w327685 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
    convert w501155 i using 2; push_cast; ring
  have e := w892854 (y := fun i => ((y i).v311397 (a * S.lam i)).w219048) (c := 2)
    (.of_forall fun i => (dist_comm _ _).trans_le (w305471 i))
  have w389279 i : S.d.D (y' i) ≤ 1 * S.d.D (y i) := by rw [one_mul]; exact le i
  have adm : S.w668408 y' := ⟨fin, ⟨_, w980239, w112034 (2 * a)⟩, w719174 (by
    simp only [w560912.w432460 (w136977 S.A)]; exact isLittleO_zero _ _) e,
    w668408.w104495 ha fin w389279⟩
  refine ⟨y', ?_, by simpa using w668408.w161048 ha adm w389279, fun i => (w305471 i).trans (by norm_num), w980239⟩
  rw [S.w059096]
  exact v930451.rep (v930451.v311397 a ⟨y, hy⟩) adm e
theorem w083006.w050328 {a} (h : x ∈ S.w083006 a) : x ∈ S.w733139 := by
  exact ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem w083006.mono {a a'} (h : x ∈ S.w083006 a) (ha : a ≤ a') : x ∈ S.w083006 a' := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨y, hy, hl.mono fun i hi => hi.v558824 (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (Nat.cast_nonneg _)))⟩
theorem w083006.smul {a} (h : x ∈ S.w083006 a) (t : ℝ≥0) : t • x ∈ S.w083006 (t * a) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y₁, h₁, -, -, w330244⟩ := v208099.smul hy t
  obtain ⟨ρ₁, w784983, -⟩ := h₁.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e := w892854 (y' := fun i => (y₁ i).v311397 (n i)) (c := t + 2) (by
    filter_upwards [hl] with i hi
    set c := ⌈(a : ℝ) * S.lam i⌉₊
    have := w052537 (w136977 S.A) (y₁ i) (⌈(t : ℝ) * c⌉₊ + 1 : ℕ) (n i)
    rw [w352097.w630759 (w330244 i _ hi)] at this
    have c₁ : (c : ℝ) < a * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    have c₂ : (a : ℝ) * S.lam i ≤ c := Nat.le_ceil _
    have c₃ : ((t * a : ℝ≥0) : ℝ) * S.lam i ≤ n i := Nat.le_ceil _
    have c₄ : (n i : ℝ) < (t * a : ℝ≥0) * S.lam i + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast at this c₃ c₄
    refine this.trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith [Nat.le_ceil ((t : ℝ) * c), t.coe_nonneg,
      Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ t * c)])
  have w217880 i : S.A.w152852 ((y₁ i).v311397 (n i)) := (h₁.1.fin i).v311397 _
  exact ⟨_, v208099.v886026 h₁ ⟨w217880, ⟨n, fun i => w755830 (w784983 i) _, w112034 (t * a)⟩,
    w719174 h₁.1.mean e, w668408.w104495 h₁.1 w217880 (t := 1) fun i => by
      rw [one_mul]; exact S.d.w969329 (h₁.1.fin i) _⟩ e, .of_forall fun i => w755830 (w784983 i) _⟩
private theorem w083006.box {a a'} (h : x ∈ S.w083006 a) (h' : z ∈ S.w083006 a') :
    x ⊞₂ z ∈ S.w083006 (a + a' + 2) := by
  obtain ⟨y, hy, hl⟩ := h
  obtain ⟨y', hy', hl'⟩ := h'
  refine ⟨_, (v208099.box hy hy').1, ?_⟩
  filter_upwards [hl, hl', w582702 S] with i h₁ h₂ h₃
  refine (h₁.box h₂).v558824 ((Nat.cast_le (α := ℝ)).1 ?_)
  have := Nat.le_ceil (((a + a' + 2 : ℝ≥0) : ℝ) * S.lam i)
  push_cast at this ⊢
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a * S.lam i),
    Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ a' * S.lam i)]
private theorem w083006.v481252 {a} (h : x ∈ S.w083006 a) (g : w675311) : S.w415434 g x ∈ S.w083006 a := by
  obtain ⟨y, hy, hl⟩ := h
  exact ⟨_, (v208099.v481252 hy g).1, hl.mono fun i hi => w028290 hi (g i)⟩
private theorem v208099.w396231 (h : S.v208099 y x) (a : ℝ≥0) : S.w179099 a x ∈ S.w083006 (2 * a) := by
  obtain ⟨y', hy', -, -, w501155⟩ := v208099.v311397 h a
  exact ⟨y', hy', .of_forall w501155⟩
theorem v208099.w050328 (h : S.v208099 y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
      dist (y i) ((y i).v311397 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.w733139 := by
  have hn := (v208099.w795797 h).2.2
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 4) (by positivity)
  refine ⟨S.w179099 a x, Set.mem_iUnion.2 ⟨2 * a, v208099.w396231 h a⟩, ?_⟩
  obtain ⟨-, hy, rfl⟩ := h
  rw [S.w059096]
  refine (le_of_tendsto_of_tendsto (v930451.w844922 _ _) (hn.add_const (ε / 4)) ?_).trans_lt
    (by linarith)
  filter_upwards [ha, (w352097.w838450 S).eventually_gt_atTop 0] with i hi hl
  show dist (y i) ((y i).v311397 (a * S.lam i)).w219048 / S.lam i ≤ _
  rw [div_add' _ _ _ hl.ne', div_le_div_iff_of_pos_right hl]
  linarith [dist_triangle (y i) (y i).w219048 ((y i).v311397 (a * S.lam i)).w219048,
    w560912.w473092 (w136977 S.A) (y i) ((y i).v311397 (a * S.lam i))]
private theorem w105648 {f : S.w769829 → S.w769829} (hf : Continuous f)
    (rep : ∀ y x, S.v208099 y x → ∃ y', S.v208099 y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.w083006 a, ∃ a', f x ∈ S.w083006 a') : ∀ x ∈ S.w733139, f x ∈ S.w733139 := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, closure_mono ?_ (image_closure_subset_closure_image hf ⟨x, hx, rfl⟩)⟩
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hw
  obtain ⟨a', h'⟩ := bdd a w ha
  exact Set.mem_iUnion.2 ⟨a', h'⟩
variable (S)
theorem w461947 : (0 : S.w769829) ∈ S.w733139 := by
  exact w083006.w050328 (a := 0) ⟨fun _ => 0, w647756, .of_forall fun i => by
    simpa using w904492.w327685.v665726⟩
theorem w223065 (t : ℝ≥0) : ∀ x ∈ S.w733139, t • x ∈ S.w733139 := by
  exact w105648 (LipschitzWith.of_dist_le_mul fun x y => (w903466.v039638 t x y).le).continuous
    (fun _ _ h => (v208099.smul h t).imp fun _ h => h.1) fun a _ h => ⟨t * a, w083006.smul h t⟩
theorem w665507 : ∀ x ∈ S.w733139, ∀ z ∈ S.w733139, x ⊞₂ z ∈ S.w733139 := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (v208099.box hy hy').1⟩,
    map_mem_closure₂ (f := fun a b => a ⊞₂ b) w903466.w327532 hx hz ?_⟩
  intro a ha b hb
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 ha
  obtain ⟨c', hc'⟩ := Set.mem_iUnion.1 hb
  exact Set.mem_iUnion.2 ⟨_, w083006.box hc hc'⟩
theorem w096957 (g : w675311) : ∀ x ∈ S.w733139, S.w415434 g x ∈ S.w733139 := by
  exact w105648 (S.w001342 g).continuous (fun _ _ h => ⟨_, (v208099.v481252 h g).1⟩)
    fun a _ h => ⟨a, w083006.v481252 h g⟩
theorem w396231 (a : ℝ≥0) : ∀ x ∈ S.w733139, S.w179099 a x ∈ S.w083006 (2 * a) := by
  rintro x ⟨⟨y, hy⟩, -⟩
  exact v208099.w396231 hy a
theorem w758399 (x : S.w769829) : S.w415434 1 x = x := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  rw [S.w414370]
  exact w758492.v767143 (.of_forall fun i => one_smul _ (p.val i))
theorem w900181 (g h : w675311) (x : S.w769829) : S.w415434 (g * h) x = S.w415434 g (S.w415434 h x) := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  rw [S.w414370, S.w414370, S.w414370]
  exact w758492.v767143 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem w835216 (g : w675311) (x z : S.w769829) : S.w415434 g (x ⊞₂ z) = S.w415434 g x ⊞₂ S.w415434 g z := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  obtain ⟨q, rfl⟩ := w758492.v011895 z
  obtain ⟨w, hw, e⟩ := w758492.w935435 p q
  obtain ⟨w', hw', e'⟩ := w758492.w935435 (v930451.v481252 g p) (v930451.v481252 g q)
  rw [e, S.w414370, S.w414370, S.w414370, e']
  exact w758492.v767143 (.of_forall fun i => (congrArg _ (hw i)).trans
    ((S.A.tow058570.w648701 _ _ _).trans (hw' i).symm))
theorem w916420 (g : w675311) (t : ℝ≥0) (x : S.w769829) : S.w415434 g (t • x) = t • S.w415434 g x := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  rw [w758492.v691370, S.w414370, S.w414370, w758492.v691370]
  exact w758492.v767143 (.of_forall fun i => S.A.tow058570.w527087 (g i) t (p.val i))
theorem w916630 (g : w675311) (x z : S.w769829) : w903466.w530770 (S.w415434 g x) (S.w415434 g z) = w903466.w530770 x z := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  obtain ⟨q, rfl⟩ := w758492.v011895 z
  rw [S.w414370, S.w414370]
  exact tendsto_nhds_unique (w758492.w826453 (v930451.v481252 g p) (v930451.v481252 g q)) ((w758492.w826453 p q).congr
    fun i => congrArg _ (w058570.w808764 _ (g i) (p.val i) (q.val i)).symm)
end v232698

end w357961.w075803
