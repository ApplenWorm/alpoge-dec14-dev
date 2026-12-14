module
public import P.M11166
public import P.M53546

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace w357961.w083745

variable (Z : v359527) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : w733841 w142571.v818032 (Z.Δ ℓ)) (hp : w478303 w142571.v818032 (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem w696797 {x : w142571 v642603} (hx : x.v818032) (β : ℝ) : R.T.v229830 (R.w617739 x β) :=
  (R.w696797 w982588 (Z.model.w025881 hℓ).w727006 hp hx β).1

theorem w616332 (v : Matrix ρ κ ℤ) {x : κ → w142571 v642603} (hx : ∀ i, (x i).v818032) (b : κ → ℝ) :
    v747052.Sub.v814383 v (fun i => R.w617739 (x i) (b i)) ∈ R.T.C ρ ∧
      v747052.Sub.v814383 v (fun i => R.w617739 (x i) (b i)) ≤ R.T.o.pow ρ := by
  have hr := fun i => w696797 Z hℓ R hp (hx i) (b i)
  refine ⟨?_, w337399 v fun i => by simpa only [v747052.Sub.w972527] using (hr i).2.1⟩
  exact Finset.sup_induction (R.T.bot_mem' ρ) (fun _ h _ h' => (R.T.C ρ).supClosed h h')
    fun i _ => R.T.w944867 _ _ (hr i).1

theorem w580673 [DecidableEq ρ] {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032) :
    ∫ b, (R.T.v857391 (R.T.v609327 (R.w752587 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  have hΔ := Z.model.w025881 hℓ
  have hB := R.w682970 w982588 hΔ.w727006 hp s hs
  have w890153 : ∀ ξ, 0 < ξ → (s.v563462 ξ).v225906 w142571.v818032 := fun ξ hξ =>
    ⟨fun i => w982588.scale (hs.1 i) hξ, hs.2⟩
  have hm := fun r : ℝ => w616332 Z hℓ R hp s.v hs.1 fun i => r - s.β i
  apply le_antisymm
  ·
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
      (fun n : ℕ => (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
      (.of_forall fun r n m hnm => sub_le_sub_right (w743819 (hm r).1 (hm r).2
        (Nat.cast_add_one_pos n) (Nat.cast_add_one_pos m) (by simpa)) _)
      (.of_forall fun r => ((v556251.w253585 (hm r).1 (hm r).2).2.2.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n =>
      w677707 fun ξ hξ => (hB.2 _ ξ (by positivity) hξ).2.1.trans
        ((hΔ.le _ (w890153 ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
  ·
    obtain ⟨C, hC⟩ := w640246 s.v
    refine w677707 (C := C / Real.log ℓ) fun ξ hξ => ?_
    have h := w909660 Z hℓ (w890153 ξ hξ) hC
    rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))] at h
    linarith [(hB.2 1 ξ one_pos hξ).2.2]

variable (v : Matrix ρ κ ℤ) {x : κ → w142571 v642603} (hx : ∀ i, (x i).v818032) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def w904932 (t : ℝ) : ℝ := R.T.v857391 (R.T.v609327 (v747052.Sub.v814383 v fun i => R.w617739 (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def w917990 (t : ℝ) : ℝ := w322504.w553964 (M := Z.M) (v747052.Sub.v814383 (w837720 ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem w126261 : Antitone (w904932 Z R v x b) := fun t t' h => by
  have m := fun t : ℝ => w616332 Z hℓ R hp v hx fun i => t + b i
  exact w871111 (m t').1 (m t).1 (m t).2 (v199028 v fun i =>
    R.w185364 w982588 (Z.model.w025881 hℓ).w727006 hp (hx i) (by linarith))

omit hℓ hp hx in
theorem w168976 : Antitone (w917990 Z v x b) := fun t t' h =>
  w322504.w168669 (v199028 _ fun i => (Z.F (x i)).anti (by linarith))

theorem w851710 {ε : ℝ} (hε : 0 < ε) : w904932 Z R v x b (-ε) - w904932 Z R v x b 0 ≤
    ∑ i, (w228818 (x i).norm (b i - ε) - w228818 (x i).norm (b i)) := by
  have hr := fun i t => R.w696797 w982588 (Z.model.w025881 hℓ).w727006 hp (hx i) t
  refine (w203746 v (fun i => (hr i _).1) (fun i => (hr i _).1) fun i =>
    R.w185364 w982588 (Z.model.w025881 hℓ).w727006 hp (hx i) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hr i _).2, (hr i _).2, neg_add_eq_sub, zero_add]

omit hℓ hp in
theorem w112014 {ε : ℝ} (hε : 0 < ε) : w917990 Z v x b (-ε) - w917990 Z v x b 0 ≤
    ∑ i, (w228818 (x i).norm (b i - ε) - w228818 (x i).norm (b i)) := by
  refine (w320594 (M := Z.M) (w837720 ℚ v) fun i => (Z.F (x i)).anti (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Z.rep.w818045 w982588 Z.model (hx i), neg_add_eq_sub, zero_add]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def v036057 (δ : ℝ) : w911996 v642603 ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => w142571.v665726, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem w202609 (δ : ℝ) : (v036057 v x b δ).v225906 w142571.v818032 :=
  ⟨fun | .inl i => hx i | .inr _ => w982588.zero,
    fun j => ⟨.inr j, fun j' => by simp [v036057, Matrix.one_apply]⟩⟩

theorem w403521 (δ t : ℝ) : R.T.v857391 (R.T.v609327 (R.w752587 (v036057 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else w904932 Z R v x b t := by
  simp only [w733841.w752587, v036057]
  rw [w695713 (V := R.w617739 w142571.v665726 (t - δ)) v fun _ => rfl,
    R.w732028 w982588 (Z.model.w025881 hℓ).w727006 hp]
  by_cases h : t ≤ δ
  · simp [h, sup_eq_right.2 (w616332 Z hℓ R hp v hx _).2, w892834]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

omit hℓ hp hx in
theorem w978076 (δ t : ℝ) : w704412 (v036057 v x b δ).v (fun i => Z.F ((v036057 v x b δ).x i)) (v036057 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else w917990 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  simp only [w704412, w828466, v036057, w837720, Matrix.fromCols_map,
    Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [w695713 (V := (Z.F w142571.v665726).step (t - δ)) _ fun _ => rfl, Z.rep.zero,
    w560912.w767154]
  by_cases h : t ≤ δ
  · simp [h, w322504.w038050, Z.rep.mass]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

theorem w673913 {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, w904932 Z R v x b r = ∫ r in s..t, w917990 Z v x b r := by
  have w573381 := w202609 v hx b
  refine w407606 (m := Fintype.card ρ)
    (e := fun r => if r < 0 then (Fintype.card ρ : ℝ) else 0)
    (w126261 Z hℓ R hp v hx b) (w168976 Z v b)
    (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h <;>
    simp only [← w403521 Z hℓ R hp v hx b, ← w978076 Z v b]
  · exact (R.w682970 w982588 (Z.model.w025881 hℓ).w727006 hp _ (w573381 δ)).1
  · exact w356496 Z.rep.mass (w573381 δ).2 _ _
  · rw [w580673 Z hℓ R hp (w573381 δ), ← Z.rep.deg _ (w573381 δ), w445076]
    simp only [Finite.of_fintype, ↓reduceDIte, w704412]
    convert rfl
end Cut

theorem w630772 : w904932 Z R v x b 0 = w917990 Z v x b 0 := by
  classical
  have hu : Tendsto (fun ε => ∑ i, (w228818 (x i).norm (b i - ε) - w228818 (x i).norm (b i)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (w810497 (x i).norm (b i)).sub_const (w228818 (x i).norm (b i))
  have hf := w126261 Z hℓ R hp v hx b
  have hg := w168976 Z v (x := x) b
  exact le_antisymm (w873848 hf hg (w673913 Z hℓ R hp v hx b) hu
      fun _ => w112014 Z v hx b)
    (w873848 hg hf (fun h => (w673913 Z hℓ R hp v hx b h).symm) hu
      fun _ => w851710 Z hℓ R hp v hx b)

end w357961.w083745
