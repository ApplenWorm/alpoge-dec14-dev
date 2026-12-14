module

public import P.M46114

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

theorem w401502 {D δ c l L : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hL : L ≤ c * l)
    (h : D ^ 2 ≤ 12 * δ * √(9 / 2 * (l ^ 2 * L)) + 9 * δ ^ 2) :
    D ≤ √(12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l := by
  have s : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg l), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (sq_nonneg l)]
    refine Real.sqrt_le_sqrt ?_
    calc 9 / 2 * (l ^ 2 * L) ≤ 9 / 2 * (l ^ 2 * (c * l)) := by gcongr
      _ = _ := by field_simp
  calc D ≤ √((12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2) := by
        refine Real.le_sqrt_of_sq_le (h.trans ?_)
        have : 9 * (δ / l) ^ 2 * l ^ 2 = 9 * δ ^ 2 := by field_simp
        nlinarith [mul_le_mul_of_nonneg_left s hδ]
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace v232698
variable {R : w913560} (S : v232698 R) (q l₁ l₂ : ℕ → ℕ)
def v974137 (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev w319570 (v : Fin 3) (i : ℕ) : S.A.M.F := w785716 S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.w687699 i) v
variable {S q l₁ l₂} {c : ℝ}

theorem v974137.w778835 (h : S.v974137 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.v594492 i ^ 3 := by
  filter_upwards [h.2, S.w790758] with i ⟨_, _, _, hq⟩ ⟨_, hl⟩
  have := h.1
  rw [NNReal.coe_natCast]
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ S.lam i ^ 2 * (c * S.lam i) := by gcongr
    _ = c * S.lam i ^ 3 := by ring
    _ ≤ _ := by gcongr

theorem v974137.delta (h : S.v974137 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.w687699 i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.w687699 i ≤ 2 + 2 * c := by
  filter_upwards [h.w778835, R.w793483] with i hc ⟨r₁, r₂, _⟩
  have := mul_le_mul_of_nonneg_left r₂ h.1
  refine ⟨r₁, add_le_add le_rfl ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast r₁)]
  linarith

theorem v974137.w037948 (h : S.v974137 q l₁ l₂ c) (v : Fin 3) : S.w143539 1 (S.w319570 q l₁ l₂ v) ∧ ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, v747052.v968609 (w127576 w142571.v818032 S.A.F (w738688 (q i) (l₁ i) (l₂ i))) Unit ((S.w319570 q l₁ l₂ v i).step a) := by
  refine (eventually_and.1 ?_ :)
  filter_upwards [h.2, h.w778835, S.w035727.eventually_gt_atTop 0, R.w661113 c, R.w661113 (2 * S.c₀), R.w661113 1] with
    i ⟨w358612, _, hl, _⟩ hc w702372 w525304 w956788 t1
  obtain ⟨f, hD, w⟩ := w662245 (ρ := R.w687699 i) (l := S.lam i) S.hA (by exact_mod_cast w702372.ne')
    (w055201 (q := q i) (l₁ := l₁ i) (l₂ := l₂ i) v)
  rw [← w945494] at f hD w
  refine ⟨⟨f, by rw [one_mul]; exact w154408 _ _, hD.trans ?_⟩, w⟩
  have w962180 : w903466.w225675 (v687841 S.A.tow058570 (S.lam i) (q i) (l₁ i) (l₂ i) v) ≤ R.v594492 i ^ 2 := by
    refine (pow_le_pow_iff_left₀ (w603083 _) (by positivity) two_ne_zero).1 ?_
    rw [((w759707 _ _ (by omega) hl).2 v).1, ← pow_mul]
    exact hc.trans (w551011 w525304 t1 (by norm_num))
  have c0 := S.hA.nonneg
  calc _ ≤ S.c₀ * (R.v594492 i ^ 2 + R.v594492 i ^ 2) := by gcongr; exact one_le_pow₀ t1
    _ = 2 * S.c₀ * R.v594492 i ^ 2 := by ring
    _ ≤ _ := w551011 w956788 t1 (by norm_num)

theorem v974137.w503446 (h : S.v974137 q l₁ l₂ c) : (fun i => dist (w634286 S.A (S.w319570 q l₁ l₂ · i))
    (w392362 S.A.tow058570 (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  have lim : Tendsto (fun i => √(12 * (2 + 2 * c) * √(9 / 2 * (c / S.lam i)) + 9 * ((2 + 2 * c) / S.lam i) ^ 2))
      (R.U : Filter ℕ) (𝓝 0) := by
    have h₁ := S.w035727.const_div_atTop c
    have h₂ := S.w035727.const_div_atTop (2 + 2 * c)
    simpa using ((((h₁.const_mul (9 / 2)).sqrt.const_mul (12 * (2 + 2 * c))).add ((h₂.pow 2).const_mul 9)).sqrt)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [h.2, h.delta, S.w035727.eventually_gt_atTop 0, lim.eventually_le_const hε] with
    i ⟨w358612, odd, hl, hq⟩ ⟨r, hδ⟩ w702372 small
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_natCast]
  exact (w401502 w702372 (by linarith [h.1]) hq (w113558 S.hA w358612 odd hl r hδ)).trans (by gcongr)

theorem v974137.v395425 (h : S.v974137 q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.w668408 (y v)) {I : ℕ → Finset v642603}
    (hI : ∀ i, Disjoint (I i) (w738688 (q i) (l₁ i) (l₂ i)))
    (w961203 : ∀ i v a, v747052.v968609 (w127576 w142571.v818032 S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 → S.v286093}
    (hw : ∀ v, S.w623087 (fun p => S.A.w420401 p.2 (y v p.1)) (w v)) :
    S.w623087 (fun p => w958327 S.A p.2 fun v => w v p ⊞₂ v687841 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) v)
      fun p => w958327 S.A p.2 (w · p) ⊞₂ w392362 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) := by
  have my := fun v => w566324 (hy v)
  have w187845 := fun v => (h.w037948 v).1
  have add : ∀ᶠ i in (R.U : Filter ℕ), w634286 S.A (fun v => y v i ⊞₂ S.w319570 q l₁ l₂ v i) =
      w634286 S.A (y · i) ⊞₂ w634286 S.A (S.w319570 q l₁ l₂ · i) := by
    filter_upwards [eventually_all.2 my, eventually_all.2 w187845, eventually_all.2 fun v => (h.w037948 v).2] with i my w187845 wf
    exact w179127 (fun v => (my v).2.1) (fun v => (w187845 v).2.1) (hI i) (w961203 i) wf
  have h₁ := eventually_all.2 fun v => w876949 (my v).v925712 (w187845 v).v925712
  have h₂ := (w142713 le_rfl fun v => (my v).box (w187845 v)).2
  obtain ⟨ty, h₄⟩ := w142713 one_le_two my
  have w589363 := (w142713 one_le_two w187845).1
  simp only [one_mul] at ty w589363
  have h₃ := w876949 ty w589363
  have small : (fun p : ℕ × Nat.Primes => 2 * ∑ v, dist (S.A.w420401 p.2 (y v p.1)) (w v p) + (6 + 3 * (2 + 2 * c) +
      dist (w634286 S.A (S.w319570 q l₁ l₂ · p.1)) (w392362 S.A.tow058570 (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1))))
      =o[R.w113581] fun p => (S.lam p.1 : ℝ) :=
    ((IsLittleO.fun_sum fun v _ => hw v).const_mul_left 2).add
      ((S.w096962 _).add (h.w503446.comp_tendsto R.w150986))
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) small
  filter_upwards [h₁, h₂, h₃, h₄, R.w150986.eventually (add.and (h.2.and h.delta))] with
    p h₁ h₂ h₃ h₄ ⟨add, ⟨w358612, _, hl, _⟩, r, hδ⟩
  rw [one_mul, Real.norm_of_nonneg dist_nonneg, ← w852189]
  simp only [← w774430]
  exact (w670428 p.2 add (fun v => (w104804 (by omega) hl r v).trans hδ) h₁ h₂ h₃ h₄).trans (le_abs_self _)
end v232698

end w357961.w075803
