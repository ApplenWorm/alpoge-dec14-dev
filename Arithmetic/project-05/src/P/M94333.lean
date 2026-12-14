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
  (R.w696797 w982588 (Z.model.w071617.w727006 ℓ hℓ) hp hx β).1

theorem w616332 (v : Matrix ρ κ ℤ) {x : κ → w142571 v642603} (hx : ∀ i, (x i).v818032) (b : κ → ℝ) :
    v747052.Sub.v814383 v (fun i => R.w617739 (x i) (b i)) ∈ R.T.C ρ ∧
      v747052.Sub.v814383 v (fun i => R.w617739 (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨v556251.w603950 v fun i => (w696797 Z hℓ R hp (hx i) _).1,
    w337399 v fun i => (w696797 Z hℓ R hp (hx i) _).2.1.trans (v747052.Sub.w972527 _).le⟩

theorem w580673 [DecidableEq ρ] {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032) :
    ∫ b, (R.T.v857391 (R.T.v609327 (R.w752587 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, w483221⟩ := R.w682970 w982588 (Z.model.w071617.w727006 ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.v563462 ξ).v225906 w142571.v818032 :=
    fun hξ => ⟨fun i => w982588.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => w616332 Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (w483221 _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => w677707 fun ξ hξ =>
        (w483221 _ ξ (pos n) hξ).2.1.trans ((Z.model.w071617.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (w743819 (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((v556251.w253585 (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := w640246 s.v
    refine w677707 (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (w483221 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact w909660 Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → w142571 v642603} (hx : ∀ i, (x i).v818032) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def w904932 (t : ℝ) : ℝ := R.T.v857391 (R.T.v609327 (v747052.Sub.v814383 v fun i => R.w617739 (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def w917990 (t : ℝ) : ℝ := w322504.w553964 (M := Z.M) (v747052.Sub.v814383 (w837720 ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem w126261 : Antitone (w904932 Z R v x b) := fun _ _ h =>
  w871111 (w616332 Z hℓ R hp v hx _).1 (w616332 Z hℓ R hp v hx _).1 (w616332 Z hℓ R hp v hx _).2
    (v199028 v fun i => R.w185364 w982588 (Z.model.w071617.w727006 ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem w168976 : Antitone (w917990 Z v x b) := fun _ _ h =>
  w322504.w168669 (v199028 _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem w851710 {ε : ℝ} (hε : 0 < ε) : w904932 Z R v x b (-ε) - w904932 Z R v x b 0 ≤
    ∑ i, (w228818 (x i).norm (b i - ε) - w228818 (x i).norm (b i)) := by
  have hf := Z.model.w071617.w727006 ℓ hℓ
  refine (w203746 v (fun i => w696797 Z hℓ R hp (hx i) _) (fun i => w696797 Z hℓ R hp (hx i) _)
    fun i => R.w185364 w982588 hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.w696797 w982588 hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem w112014 {ε : ℝ} (hε : 0 < ε) : w917990 Z v x b (-ε) - w917990 Z v x b 0 ≤
    ∑ i, (w228818 (x i).norm (b i - ε) - w228818 (x i).norm (b i)) := by
  refine (w320594 _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.w818045 w982588 Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def v036057 (δ : ℝ) : w911996 v642603 ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => w142571.v665726, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem w202609 (δ : ℝ) : (v036057 v x b δ).v225906 w142571.v818032 :=
  ⟨by rintro (i | j); exacts [hx i, w982588.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem w403521 (δ t : ℝ) : R.T.v857391 (R.T.v609327 (R.w752587 (v036057 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else w904932 Z R v x b t := by
  rw [w733841.w752587, v036057, w695713 v fun _ => R.w732028 w982588 (Z.model.w071617.w727006 ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (w616332 Z hℓ R hp v hx _).2, w892834]
  · rw [v747052.Sub.w263093, sup_bot_eq, w904932]

omit hℓ hp hx in
theorem w978076 (δ t : ℝ) : w704412 (v036057 v x b δ).v (fun i => Z.F ((v036057 v x b δ).x i)) (v036057 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else w917990 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : w837720 ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (w837720 ℚ v) 1 := by
    rw [w837720, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [w704412, w828466, v036057, e, w695713 (V := (Z.F w142571.v665726).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, w560912.w767154]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [v747052.Sub.w594939, sup_top_eq, w322504.w038050, Z.rep.mass, mul_one]
  · rw [v747052.Sub.w263093, sup_bot_eq, w917990]

theorem w673913 {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, w904932 Z R v x b r = ∫ r in s..t, w917990 Z v x b r := by
  refine w407606 (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (w126261 Z hℓ R hp v hx b) (w168976 Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [w403521 Z hℓ R hp v hx] using
      (R.w682970 w982588 (Z.model.w071617.w727006 ℓ hℓ) hp _ (w202609 v hx b δ)).1
  · simp only [← w978076]
    exact w356496 Z.rep.mass (w202609 v hx b δ).2 _ _
  · simp only [← w978076, ← w403521 Z hℓ R hp v hx]
    rw [w580673 Z hℓ R hp (w202609 v hx b δ), ← Z.rep.deg _ (w202609 v hx b δ), w694990, w083718]
end Cut

theorem w630772 : w904932 Z R v x b 0 = w917990 Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (w810497 (x i).norm (b i)).sub_const (w228818 (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (w873848 (w126261 Z hℓ R hp v hx b) (w168976 Z v b)
      (w673913 Z hℓ R hp v hx b) tail fun _ => w112014 Z v hx b)
    (w873848 (w168976 Z v b) (w126261 Z hℓ R hp v hx b)
      (fun h => (w673913 Z hℓ R hp v hx b h).symm) tail fun _ => w851710 Z hℓ R hp v hx b)

end w357961.w083745
