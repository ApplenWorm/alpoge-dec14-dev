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

theorem w040137 (g : w675311) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => g i • y :=
  (S.A.tow058570.w342734 (g i)).lipschitzWith
theorem w396783 (g : w675311) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (g i • (0 : S.A.M.F)) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [w058570.v050755, w058570.w396783, dist_self, mul_zero]⟩
def w415434 (g : w675311) : S.w769829 → S.w769829 := (w758492.w364122 (fun i y => g i • y) 1 (S.w040137 g) (S.w396783 g)).choose
theorem w743507 (a : ℝ≥0) (i : ℕ) : LipschitzWith 1 fun y : S.A.M.F => (y.v311397 (a * S.lam i)).w219048 :=
  .of_dist_le_mul fun y z => (w560912.w473092 (w136977 S.A) _ _).trans ((w560912.w743507 _).dist_le_mul y z)
theorem w291664 (a : ℝ≥0) : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
    |1 / (S.lam i : ℝ)| * dist (((0 : S.A.M.F).v311397 (a * S.lam i)).w219048) 0 ≤ C :=
  ⟨0, .of_forall fun i => by rw [w352097.w291664, w560912.w598705, dist_self, mul_zero]⟩
def w179099 (a : ℝ≥0) : S.w769829 → S.w769829 :=
  (w758492.w364122 (fun i y => (y.v311397 (a * S.lam i)).w219048) 1 (S.w743507 a) (S.w291664 a)).choose

private abbrev v930451 := w857404 R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)

private theorem w001342 (g : w675311) : LipschitzWith 1 (S.w415434 g) :=
  (w758492.w364122 _ 1 (S.w040137 g) (S.w396783 g)).choose_spec.1

private def v930451.map {S : v232698 R} (f : ℕ → S.A.M.F → S.A.M.F) (w994276 : ∀ i, LipschitzWith 1 (f i))
    (zero : ∀ i, f i 0 = 0) (p : S.v930451) : S.v930451 :=
  ⟨fun i => f i (p.val i), p.bdd.imp fun _ h => h.mono fun i hi => le_trans
    (mul_le_mul_of_nonneg_left (by simpa [zero] using (w994276 i).dist_le_mul (p.val i) 0) (abs_nonneg _)) hi⟩
private def v930451.v481252 {S : v232698 R} (g : w675311) : S.v930451 → S.v930451 :=
  v930451.map (fun i y => g i • y) (S.w040137 g) fun i => S.A.tow058570.w396783 (g i)
private def v930451.v311397 {S : v232698 R} (a : ℝ≥0) : S.v930451 → S.v930451 :=
  v930451.map (fun i y => (y.v311397 (a * S.lam i)).w219048) (S.w743507 a) fun i => by rw [w352097.w291664, w560912.w598705]

private theorem w414370 (g : w675311) (p : S.v930451) : S.w415434 g (w758492.mk p) = w758492.mk (p.v481252 g) :=
  (w758492.w364122 _ 1 (S.w040137 g) (S.w396783 g)).choose_spec.2 p _ fun _ => rfl
private theorem w059096 (a : ℝ≥0) (p : S.v930451) : S.w179099 a (w758492.mk p) = w758492.mk (p.v311397 a) :=
  (w758492.w364122 _ 1 (S.w743507 a) (S.w291664 a)).choose_spec.2 p _ fun _ => rfl

variable {S} {x z : S.w769829} {y y' : ℕ → S.A.M.F}
private theorem v930451.w844922 (p q : S.v930451) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (w758492.mk p) (w758492.mk q))) :=
  (w758492.w844922 p q).congr fun i => w226807 S i _

private theorem v930451.rep (p : S.v930451) (h : S.w668408 y)
    (e : Tendsto (fun i => dist (p.val i) (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.v208099 y (w758492.mk p) := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨h, ⟨1 + C, ?_⟩, w758492.v116813.2 (e.congr fun i => (w226807 S i _).symm)⟩
  filter_upwards [hC, e.eventually_le_const one_pos] with i h₁ h₂
  rw [w226807] at h₁ ⊢
  refine (div_le_div_of_nonneg_right (dist_triangle_left (y i) 0 (p.val i)) (Nat.cast_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add h₂ h₁

private theorem w719174 (h : (fun i => (y i).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) :
    (fun i => (y' i).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have diff : (fun i => (y i).v463997 - (y' i).v463997) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (w560912.w869930 (w136977 S.A) _ _).trans (le_abs_self _))
  simpa using h.sub (diff.trans_isLittleO (w118561 S e))

private theorem w892854 {c : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (y' i) ≤ c) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
  w815415 S (h.mono fun _ hi => (abs_of_nonneg dist_nonneg).trans_le hi)

private theorem w668408.w104495 (h : S.w668408 y) (fin : ∀ i, S.A.w152852 (y' i)) {t : ℝ}
    (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.w285291 (fin i))).trans_le ((le i).trans (le_abs_self _)))) (h.height.const_mul_left t)

theorem v208099.w844922 (h : S.v208099 y x) (h' : S.v208099 y' z) :
    Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  exact v930451.w844922 ⟨y, b⟩ ⟨y', b'⟩
theorem v208099.w826453 (h : S.v208099 y x) (h' : S.v208099 y' z) :
    Tendsto (fun i => w903466.w530770 (y i) (y' i) / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (w903466.w530770 x z)) := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  refine (w758492.w826453 ⟨y, b⟩ ⟨y', b'⟩).congr fun i => ?_
  rw [one_div, inv_pow, inv_mul_eq_div]
theorem v208099.w795797 (h : S.v208099 y x) :
    Tendsto (fun i => w903466.w225675 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (w903466.w225675 x)) ∧
    Tendsto (fun i => w903466.w225675 (y i).w219048 / S.lam i) (R.U : Filter ℕ) (𝓝 (w903466.w225675 x)) ∧
    Tendsto (fun i => dist (y i) (y i).w219048 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  have centre : Tendsto (fun i => dist (y i) (y i).w219048 / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [w979750 (w136977 S.A)] using h.1.mean.abs_left.tendsto_div_nhds_zero
  have w012600 : Tendsto (fun i => w903466.w225675 (y i) / S.lam i) (R.U : Filter ℕ) (𝓝 (w903466.w225675 x)) := by
    obtain ⟨-, b, rfl⟩ := h
    exact (w758492.w795797 ⟨y, b⟩).congr fun i => w226807 S i _
  refine ⟨w012600, w012600.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) centre), centre⟩
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ 0) (Nat.cast_nonneg _)
theorem w668408.w809363 (h : S.w668408 y) :
    Tendsto (fun i => S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 (S.ht y)) ∧ 0 ≤ S.ht y := by
  obtain ⟨C, hC⟩ := w712902 S h.height
  have lim := w329950 R.U hC
  exact ⟨lim, ge_of_tendsto lim ((w627796 S).mono fun i hi => div_nonneg (S.d.w285291 (h.fin i)) hi.le)⟩
theorem w668408.v153612 (h : S.w668408 y) (hb : ∃ C, ∀ᶠ i in (R.U : Filter ℕ), w903466.w225675 (y i) ≤ C * S.lam i) :
    ∃ x, S.v208099 y x := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨_, h, ⟨C, ?_⟩, rfl⟩
  filter_upwards [hC, w582702 S] with i hi h₁
  rwa [w226807, div_le_iff₀ (by linarith)]
theorem v208099.v886026 (h : S.v208099 y x) (h' : S.w668408 y')
    (e : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) : S.v208099 y' x := by
  obtain ⟨-, b, rfl⟩ := h
  exact v930451.rep ⟨y, b⟩ h' e
theorem w792601 (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ)
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ w904492.w327685 (y i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hm : (fun i => (y i).v463997) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ))
    (hD : (fun i => S.d.D (y i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i) :
    ∃ y', S.w668408 y' ∧ (∀ i, w904492.w327685 (y' i) (ρ i)) ∧ ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := by
  classical
  set y' : ℕ → S.A.M.F := fun i => if S.A.w152852 (y i) ∧ w904492.w327685 (y i) (ρ i) then y i else 0
  have good : ∀ i, S.A.w152852 (y' i) ∧ w904492.w327685 (y' i) (ρ i) := fun i => by
    simp only [y']
    split_ifs with hi
    exacts [hi, ⟨.v665726, w904492.w327685.v665726.v558824 (Nat.zero_le _)⟩]
  have w118672 : ∀ᶠ i in (R.U : Filter ℕ), y' i = y i := h.mono fun i hi => ite_eq_left hi
  exact ⟨y', ⟨fun i => (good i).1, ⟨ρ, fun i => (good i).2, hρ⟩,
    hm.congr' (w118672.mono fun i hi => by simp only [hi]) .rfl,
    hD.congr' (w118672.mono fun i hi => by simp only [hi]) .rfl⟩, fun i => (good i).2, w118672⟩
private theorem w668408.w161048 (h : S.w668408 y) (h' : S.w668408 y') {t : ℝ} (le : ∀ i, S.d.D (y' i) ≤ t * S.d.D (y i)) :
    S.ht y' ≤ t * S.ht y :=
  le_of_tendsto_of_tendsto h'.w809363.1 (h.w809363.1.const_mul t) ((w627796 S).mono fun i hi => by
    simp only [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le i) hi.le)

theorem w647756 : S.v208099 (fun _ => 0) 0 :=
  ⟨⟨fun _ => .v665726, ⟨fun _ => 0, fun _ => .v665726, w952201 R _⟩,
    by simpa only [w560912.w745794] using isLittleO_zero _ _,
    by simpa only [S.d.w379477] using isBigO_zero _ _⟩, _, w758492.v974325⟩
private theorem w668408.box (h : S.w668408 y) (h' : S.w668408 y') :
    S.w668408 (fun i => y i ⊞₂ y' i) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨ρ, w501155, hρ⟩ := h.range
  obtain ⟨ρ', w980239, w694965⟩ := h'.range
  have range : (fun i => ((ρ i + ρ' i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
    simpa only [Nat.cast_add] using (hρ.add w694965).add (w952201 R _)
  have w194281 := (w896932 S range).const_mul_left (2 * S.c₀)
  have le : ∀ i, S.d.D (y i ⊞₂ y' i) ≤
      S.d.D (y i) + S.d.D (y' i) + 2 * S.c₀ * ((ρ i + ρ' i + 1 : ℕ) : ℝ) ^ 2 := fun i =>
    w977116 S.d S.hA.nonneg S.hA.box (by omega) (h.fin i) (h'.fin i) ((w501155 i).v558824 (by omega))
      ((w980239 i).v558824 (by omega))
  have fin := fun i => (h.fin i).box (h'.fin i)
  have adm : S.w668408 fun i => y i ⊞₂ y' i := by
    refine ⟨fin, ⟨fun i => ρ i + ρ' i, fun i => (w501155 i).w789712 (w980239 i), ?_⟩, ?_, ?_⟩
    · simpa only [Nat.cast_add] using hρ.add w694965
    · simpa only [w560912.w115079] using h.mean.add h'.mean
    · refine IsBigO.trans (.of_bound' (.of_forall fun i => ?_)) ((h.height.add h'.height).add w194281.isBigO)
      exact (Real.norm_of_nonneg (S.d.w285291 (fin i))).trans_le ((le i).trans (le_abs_self _))
  have lim := (h.w809363.1.add h'.w809363.1).add w194281.tendsto_div_nhds_zero
  rw [add_zero] at lim
  refine ⟨adm, le_of_tendsto_of_tendsto adm.w809363.1 lim ((w627796 S).mono fun i hi => ?_)⟩
  simp only [← add_div]
  exact div_le_div_of_nonneg_right (le i) hi.le
theorem v208099.box (h : S.v208099 y x) (h' : S.v208099 y' z) :
    S.v208099 (fun i => y i ⊞₂ y' i) (x ⊞₂ z) ∧ S.ht (fun i => y i ⊞₂ y' i) ≤ S.ht y + S.ht y' := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨w004400, b', rfl⟩ := h'
  obtain ⟨⟨w, hw⟩, e, sum⟩ := w758492.w935435 (⟨y, b⟩ : S.v930451) ⟨y', b'⟩
  obtain rfl : w = fun i => y i ⊞₂ y' i := funext e
  exact ⟨⟨(w668408.box adm w004400).1, hw, sum⟩, (w668408.box adm w004400).2⟩
theorem v208099.smul (h : S.v208099 y x) (t : ℝ≥0) : ∃ y', S.v208099 y' (t • x) ∧ S.ht y' ≤ t * S.ht y ∧
    (∀ i, dist (y' i) (t • y i) ≤ 2) ∧
    ∀ i ρ, w904492.w327685 (y i) ρ → w904492.w327685 (y' i) (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨adm, b, rfl⟩ := h
  choose y' fin hD w305471 w501155 using fun i => w317189 S.d (adm.fin i) t
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  have e : Tendsto (fun i => dist (t • y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    w892854 (.of_forall fun i => (dist_comm _ _).trans_le (w305471 i))
  have w004400 : S.w668408 y' :=
    ⟨fin, ⟨_, fun i => w501155 i _ (hy i), w235287 (fun i => by positivity) (hρ.const_mul_left t) 1⟩,
      w719174 (by simpa only [w560912.w064075] using adm.mean.const_mul_left t) e, w668408.w104495 adm fin hD⟩
  exact ⟨y', v930451.rep (w758492.w132716 t ⟨y, b⟩) w004400 e, w668408.w161048 adm w004400 hD, w305471, w501155⟩
theorem v208099.v481252 (h : S.v208099 y x) (g : w675311) :
    S.v208099 (fun i => g i • y i) (S.w415434 g x) ∧ S.ht (fun i => g i • y i) = S.ht y := by
  obtain ⟨adm, b, rfl⟩ := h
  have hD : ∀ i, S.d.D (g i • y i) = S.d.D (y i) := fun i => S.d.w316874 (g i) (adm.fin i)
  obtain ⟨ρ, hy, hρ⟩ := adm.range
  refine ⟨⟨⟨fun i => (adm.fin i).v481252 _, ⟨ρ, fun i => w028290 (hy i) _, hρ⟩, ?_, ?_⟩, _, S.w414370 g ⟨y, b⟩⟩, ?_⟩
  · simpa only [w058570.v050755, w058570.w882102] using adm.mean
  · simpa only [hD] using adm.height
  · simp only [ht, hD]
theorem v208099.v311397 (h : S.v208099 y x) (a : ℝ≥0) : ∃ y', S.v208099 y' (S.w179099 a x) ∧ S.ht y' ≤ S.ht y ∧
    (∀ i, dist (y' i) (((y i).v311397 (a * S.lam i)).w219048) ≤ 3) ∧
    ∀ i, w904492.w327685 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := by
  obtain ⟨adm, b, rfl⟩ := h
  obtain ⟨ρ, hy, -⟩ := adm.range
  choose y' fin hD w305471 w501155 using fun i => w866923 S.d (adm.fin i) (hy i) (a * S.lam i)
  have w980239 : ∀ i, w904492.w327685 (y' i) ⌈((2 * a : ℝ≥0) : ℝ) * S.lam i⌉₊ := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, mul_assoc] using w501155 i
  have hD' : ∀ i, S.d.D (y' i) ≤ 1 * S.d.D (y i) := fun i => (hD i).trans_eq (one_mul _).symm
  have e : Tendsto (fun i => dist ((y i).v311397 (a * S.lam i)).w219048 (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    w892854 (.of_forall fun i => (dist_comm _ _).trans_le (w305471 i))
  have w004400 : S.w668408 y' :=
    ⟨fin, ⟨_, w980239, w235287 (fun i => by positivity) ((w503979 S).const_mul_left _) 0⟩,
      w719174 (by simpa only [w560912.w432460 (w136977 S.A)] using isLittleO_zero _ _) e,
      w668408.w104495 adm fin hD'⟩
  refine ⟨y', ?_, one_mul (S.ht y) ▸ w668408.w161048 adm w004400 hD', fun i => (w305471 i).trans (by norm_num), w980239⟩
  rw [S.w059096 a ⟨y, b⟩]
  exact v930451.rep _ w004400 e

theorem w083006.w050328 {a} (h : x ∈ S.w083006 a) : x ∈ S.w733139 :=
  ⟨h.imp fun _ hy => hy.1, subset_closure (Set.mem_iUnion.2 ⟨a, h⟩)⟩
theorem w083006.mono {a a'} (h : x ∈ S.w083006 a) (ha : a ≤ a') : x ∈ S.w083006 a' :=
  h.imp fun _ hy => ⟨hy.1, hy.2.mono fun _ hi => hi.v558824 (Nat.ceil_mono (by gcongr))⟩
theorem w083006.smul {a} (h : x ∈ S.w083006 a) (t : ℝ≥0) : t • x ∈ S.w083006 (t * a) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', w177215, -, -, w501155⟩ := v208099.smul rep t
  obtain ⟨ρ, hy', -⟩ := w177215.1.range
  set n : ℕ → ℕ := fun i => ⌈((t * a : ℝ≥0) : ℝ) * S.lam i⌉₊
  have e : Tendsto (fun i => dist (y' i) ((y' i).v311397 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    refine w892854 (c := t + 2) (hy.mono fun i hi => ?_)
    have move := w052537 (w136977 S.A) (y' i) (⌈(t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊⌉₊ + 1 : ℕ) (n i)
    rw [w630759 (w501155 i _ hi)] at move
    refine move.trans (abs_le.2 ?_)
    have h₁ := mul_le_mul_of_nonneg_left (Nat.le_ceil ((a : ℝ) * S.lam i)) t.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)).le
      t.coe_nonneg
    have h₃ := Nat.le_ceil ((t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊)
    have h₄ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * ⌈(a : ℝ) * S.lam i⌉₊ by positivity)
    have h₅ := Nat.le_ceil ((t : ℝ) * a * S.lam i)
    have h₆ := Nat.ceil_lt_add_one (show 0 ≤ (t : ℝ) * a * S.lam i by positivity)
    simp only [n]
    push_cast
    constructor <;> linarith [t.coe_nonneg]
  have fin := fun i => (w177215.1.fin i).v311397 (n i)
  have w980239 := fun i => w755830 (hy' i) (n i)
  refine ⟨fun i => (y' i).v311397 (n i), w177215.v886026 ⟨fin, ⟨n, w980239, ?_⟩, w719174 w177215.1.mean e, ?_⟩ e,
    .of_forall w980239⟩
  · exact w235287 (fun i => by positivity) ((w503979 S).const_mul_left _) 0
  · exact w668408.w104495 w177215.1 fin fun i => (S.d.w969329 (w177215.1.fin i) _).trans_eq (one_mul _).symm
private theorem w083006.box {a a'} (h : x ∈ S.w083006 a) (h' : z ∈ S.w083006 a') : x ⊞₂ z ∈ S.w083006 (a + a' + 2) := by
  obtain ⟨y, rep, hy⟩ := h
  obtain ⟨y', w177215, hy'⟩ := h'
  refine ⟨_, (v208099.box rep w177215).1, ?_⟩
  filter_upwards [hy, hy', w582702 S] with i hi hi' h₁
  refine (hi.w789712 hi').v558824 (Nat.cast_le (α := ℝ).1 (le_trans ?_ (Nat.le_ceil _)))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := Nat.ceil_lt_add_one (show 0 ≤ (a' : ℝ) * S.lam i by positivity)
  push_cast
  linarith
private theorem w083006.v481252 {a} (h : x ∈ S.w083006 a) (g : w675311) : S.w415434 g x ∈ S.w083006 a := by
  obtain ⟨y, rep, hy⟩ := h
  exact ⟨_, (v208099.v481252 rep g).1, hy.mono fun i hi => w028290 hi (g i)⟩
private theorem v208099.w396231 (h : S.v208099 y x) (a : ℝ≥0) : S.w179099 a x ∈ S.w083006 (2 * a) := by
  obtain ⟨y', rep, -, -, w501155⟩ := h.v311397 a
  exact ⟨y', rep, .of_forall w501155⟩
theorem v208099.w050328 (h : S.v208099 y x)
    (ht : ∀ ε > 0, ∃ a : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) ((y i).v311397 (a * S.lam i)) ≤ ε * S.lam i) :
    x ∈ S.w733139 := by
  refine ⟨⟨y, h⟩, Metric.mem_closure_iff.2 fun ε hε => ?_⟩
  obtain ⟨a, ha⟩ := ht (ε / 2) (half_pos hε)
  refine ⟨S.w179099 a x, Set.mem_iUnion.2 ⟨_, h.w396231 a⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have bound := h.w795797.2.2.add_const (ε / 2)
  obtain ⟨-, b, rfl⟩ := h
  rw [S.w059096 a ⟨y, b⟩, ← zero_add (ε / 2)]
  refine le_of_tendsto_of_tendsto (v930451.w844922 _ _) bound ?_
  filter_upwards [ha, w582702 S] with i hi h₁
  have w881442 := dist_triangle (y i) (y i).w219048 ((y i).v311397 (a * S.lam i)).w219048
  have short := w560912.w473092 (w136977 S.A) (y i) ((y i).v311397 (a * S.lam i))
  rw [div_add' _ _ _ (by positivity)]
  exact div_le_div_of_nonneg_right (w881442.trans (by linarith)) (Nat.cast_nonneg _)
private theorem w105648 {f : S.w769829 → S.w769829} (hf : Continuous f) (rep : ∀ y x, S.v208099 y x → ∃ y', S.v208099 y' (f x))
    (bdd : ∀ a, ∀ x ∈ S.w083006 a, ∃ a', f x ∈ S.w083006 a') : ∀ x ∈ S.w733139, f x ∈ S.w733139 := by
  rintro x ⟨⟨y, hy⟩, hx⟩
  refine ⟨rep y x hy, map_mem_closure hf hx fun z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 (bdd a z ha)
variable (S)
theorem w461947 : (0 : S.w769829) ∈ S.w733139 :=
  w083006.w050328 (a := 0) ⟨_, w647756, .of_forall fun _ => w904492.w327685.v665726.v558824 (Nat.zero_le _)⟩
theorem w223065 (t : ℝ≥0) : ∀ x ∈ S.w733139, t • x ∈ S.w733139 :=
  w105648 (LipschitzWith.of_dist_le_mul fun x z => (w903466.v039638 t x z).le).continuous
    (fun _ _ h => (h.smul t).imp fun _ h' => h'.1) fun _ _ h => ⟨_, w083006.smul h t⟩
theorem w665507 : ∀ x ∈ S.w733139, ∀ z ∈ S.w733139, x ⊞₂ z ∈ S.w733139 := by
  rintro x ⟨⟨y, hy⟩, hx⟩ z ⟨⟨y', hy'⟩, hz⟩
  refine ⟨⟨_, (v208099.box hy hy').1⟩, map_mem_closure₂ w327532 hx hz fun x hx z hz => ?_⟩
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
  obtain ⟨a', ha'⟩ := Set.mem_iUnion.1 hz
  exact Set.mem_iUnion.2 ⟨_, w083006.box ha ha'⟩
theorem w096957 (g : w675311) : ∀ x ∈ S.w733139, S.w415434 g x ∈ S.w733139 :=
  w105648 (S.w001342 g).continuous (fun _ _ h => ⟨_, (h.v481252 g).1⟩) fun a _ h => ⟨a, w083006.v481252 h g⟩
theorem w396231 (a : ℝ≥0) : ∀ x ∈ S.w733139, S.w179099 a x ∈ S.w083006 (2 * a) :=
  fun _ ⟨⟨_, hy⟩, _⟩ => v208099.w396231 hy a
theorem w758399 (x : S.w769829) : S.w415434 1 x = x := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  exact (S.w414370 1 p).trans (w758492.v767143 (.of_forall fun i => one_smul _ (p.val i)))
theorem w900181 (g h : w675311) (x : S.w769829) : S.w415434 (g * h) x = S.w415434 g (S.w415434 h x) := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  rw [S.w414370, S.w414370, S.w414370]
  exact w758492.v767143 (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem w835216 (g : w675311) (x z : S.w769829) : S.w415434 g (x ⊞₂ z) = S.w415434 g x ⊞₂ S.w415434 g z := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  obtain ⟨q, rfl⟩ := w758492.v011895 z
  obtain ⟨w, hw, sum⟩ := w758492.w935435 p q
  obtain ⟨w', hw', sum'⟩ := w758492.w935435 (v930451.v481252 g p) (v930451.v481252 g q)
  rw [sum, S.w414370, S.w414370, S.w414370, sum']
  refine w758492.v767143 (.of_forall fun i => ?_)
  rw [hw']
  exact (congrArg (g i • ·) (hw i)).trans (S.A.tow058570.w648701 (g i) _ _)
theorem w916420 (g : w675311) (t : ℝ≥0) (x : S.w769829) : S.w415434 g (t • x) = t • S.w415434 g x := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  rw [w758492.v691370, S.w414370, S.w414370, w758492.v691370]
  exact w758492.v767143 (.of_forall fun i => S.A.tow058570.w527087 (g i) t (p.val i))
theorem w916630 (g : w675311) (x z : S.w769829) : w903466.w530770 (S.w415434 g x) (S.w415434 g z) = w903466.w530770 x z := by
  obtain ⟨p, rfl⟩ := w758492.v011895 x
  obtain ⟨q, rfl⟩ := w758492.v011895 z
  rw [S.w414370, S.w414370]
  refine tendsto_nhds_unique (w758492.w826453 _ _) ((w758492.w826453 p q).congr fun i => ?_)
  exact congrArg _ (S.A.tow058570.w808764 (g i) (p.val i) (q.val i)).symm
end v232698

end w357961.w075803
