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
  have e : √(9 / 2 * (c / l)) * l ^ 2 = √(9 / 2 * (c / l) * (l ^ 2) ^ 2) := by
    rw [Real.sqrt_mul' (9 / 2 * (c / l)) (by positivity : (0 : ℝ) ≤ (l ^ 2) ^ 2),
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ l ^ 2)]
  have key : √(9 / 2 * (l ^ 2 * L)) ≤ √(9 / 2 * (c / l)) * l ^ 2 := by
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    have : 9 / 2 * (c / l) * (l ^ 2) ^ 2 = 9 / 2 * (l ^ 2 * (c * l)) := by field_simp
    rw [this]
    gcongr
  have sq : D ^ 2 ≤ (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 := by
    have : (12 * δ * √(9 / 2 * (c / l)) + 9 * (δ / l) ^ 2) * l ^ 2 =
        12 * δ * (√(9 / 2 * (c / l)) * l ^ 2) + 9 * δ ^ 2 := by field_simp
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left key (by positivity : (0 : ℝ) ≤ 12 * δ)]
  calc D ≤ |D| := le_abs_self D
    _ ≤ _ := Real.abs_le_sqrt sq
    _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg l), Real.sqrt_sq hl.le]

namespace v232698
variable {R : w913560} (S : v232698 R) (q l₁ l₂ : ℕ → ℕ)
def v974137 (c : ℝ) : Prop := 0 ≤ c ∧
  ∀ᶠ i in (R.U : Filter ℕ), 3 ≤ q i ∧ Odd (q i) ∧ l₁ i ≠ l₂ i ∧ Real.log (q i) ≤ c * S.lam i
abbrev w319570 (v : Fin 3) (i : ℕ) : S.A.M.F := w785716 S.A (S.lam i) (q i) (l₁ i) (l₂ i) (R.w687699 i) v
variable {S q l₁ l₂} {c : ℝ}

theorem v974137.w778835 (h : S.v974137 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ),
    ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) ≤ c * R.v594492 i ^ 3 := by
  filter_upwards [h.2, S.w790758] with i hi hb
  obtain ⟨-, -, -, hq⟩ := hi
  obtain ⟨-, hlt⟩ := hb
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  push_cast
  calc (S.lam i : ℝ) ^ 2 * Real.log (q i) ≤ (S.lam i : ℝ) ^ 2 * (c * S.lam i) := by gcongr
    _ = c * (S.lam i : ℝ) ^ 3 := by ring
    _ ≤ c * R.v594492 i ^ 3 := by
      have := h.1
      gcongr

theorem v974137.delta (h : S.v974137 q l₁ l₂ c) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.w687699 i ∧
    2 + 2 * (((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i)) / R.w687699 i ≤ 2 + 2 * c := by
  filter_upwards [h.w778835, R.w793483] with i hc hb
  obtain ⟨h1, h3, -⟩ := hb
  have hr : (0 : ℝ) < R.w687699 i := by exact_mod_cast h1
  refine ⟨by exact_mod_cast hr, ?_⟩
  have : ((S.lam i : ℝ≥0) : ℝ) ^ 2 * Real.log (q i) / R.w687699 i ≤ c := by
    rw [div_le_iff₀ hr]
    exact hc.trans (mul_le_mul_of_nonneg_left h3 h.1)
  rw [mul_div_assoc]
  linarith

theorem v974137.w037948 (h : S.v974137 q l₁ l₂ c) (v : Fin 3) : S.w143539 1 (S.w319570 q l₁ l₂ v) ∧
    ∀ᶠ i in (R.U : Filter ℕ),
    ∀ a, v747052.v968609 (w127576 w142571.v818032 S.A.F (w738688 (q i) (l₁ i) (l₂ i))) Unit ((S.w319570 q l₁ l₂ v i).step
        a) := by
  have key : ∀ᶠ i in (R.U : Filter ℕ), (S.A.w152852 (S.w319570 q l₁ l₂ v i) ∧
      w904492.w327685 (S.w319570 q l₁ l₂ v i) (1 * R.w687699 i) ∧
      S.d.D (S.w319570 q l₁ l₂ v i) ≤ R.v594492 i ^ (22 + 1)) ∧
      ∀ a, v747052.v968609 (w127576 w142571.v818032 S.A.F (w738688 (q i) (l₁ i) (l₂ i))) Unit ((S.w319570 q l₁ l₂ v
          i).step a) := by
    filter_upwards [h.2, h.w778835, S.w035727.eventually_ge_atTop 1, R.w661113 (S.c₀ * (c + 2)),
        R.w661113 1]
      with i hi w570746 w239942 w619423 h1
    obtain ⟨hq, -, w713276, -⟩ := hi
    have hl : ((S.lam i : ℕ) : ℝ≥0) ≠ 0 := by
      have : S.lam i ≠ 0 := fun e => by norm_num [e] at w239942
      exact_mod_cast this
    obtain ⟨fin, hD, word⟩ := w662245 (ρ := R.w687699 i) S.hA hl (w055201 (q := q i) (l₁ :=
        l₁ i) (l₂ := l₂ i) v)
    have w225675 := ((w759707 S.A.tow058570 (S.lam i) (q := q i) (l₁ := l₁ i) (l₂ :=
        l₂ i) (by omega) w713276).2 v).1
    rw [w945494] at w225675
    simp only [v232698.w319570, w785716, w945494]
    refine ⟨⟨fin, by rw [one_mul]; exact w154408 _ _, ?_⟩, word⟩
    set N := w903466.w225675 (w501155 S.A.tow058570 (S.lam i) (w845315 (q i) (l₁ i) (l₂ i) v))
    have C0 := S.hA.nonneg
    have w823203 : 1 ≤ R.v594492 i ^ 3 := one_le_pow₀ h1
    have hN : N + 1 ≤ (c + 2) * R.v594492 i ^ 3 := by nlinarith [sq_nonneg (N - 1 / 2), h.1, w225675, w570746,
        w823203]
    calc _ ≤ S.c₀ * (N + 1) := hD
      _ ≤ S.c₀ * ((c + 2) * R.v594492 i ^ 3) := by gcongr
      _ = S.c₀ * (c + 2) * R.v594492 i ^ 3 := by ring
      _ ≤ R.v594492 i ^ (22 + 1) := w551011 w619423 h1 (by norm_num)
  exact ⟨key.mono fun _ h => h.1, key.mono fun _ h => h.2⟩

theorem v974137.w503446 (h : S.v974137 q l₁ l₂ c) : (fun i => dist (w634286 S.A (S.w319570 q l₁ l₂ · i))
    (w392362 S.A.tow058570 (S.lam i) (q i) (l₁ i) (l₂ i))) =o[(R.U : Filter ℕ)] fun i => (S.lam i :
        ℝ) := by
  set δ := 2 + 2 * c
  have t0 : Tendsto (fun i => (S.lam i : ℝ)⁻¹) (R.U : Filter ℕ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp S.w035727
  have lim : Tendsto (fun i => √(12 * δ * √(9 / 2 * (c / S.lam i)) + 9 * (δ /
      S.lam i) ^ 2)) (R.U : Filter ℕ) (𝓝 0) := by
    have := ((((t0.const_mul c).const_mul (9 / 2)).sqrt.const_mul (12 * δ)).add
      (((t0.const_mul δ).pow 2).const_mul 9)).sqrt
    simpa [div_eq_mul_inv] using this
  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [h.delta, h.2, S.w035727.eventually_gt_atTop 0,
      lim.eventually (eventually_le_nhds hε)]
    with i hd hi hl hφ
  obtain ⟨hq, ho, w713276, hL⟩ := hi
  have d := w113558 S.hA hq ho w713276 hd.1 hd.2
  have b := w401502 (by exact_mod_cast hl) (by linarith [h.1] : (0 : ℝ) ≤
      δ) (by push_cast; exact hL) d
  push_cast at b
  rw [Real.norm_of_nonneg dist_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact b.trans (mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg _))

theorem v974137.v395425 (h : S.v974137 q l₁ l₂ c) {y : Fin 3 → ℕ → S.A.M.F} (hy : ∀ v, S.w668408 (y v)) {I : ℕ →
    Finset v642603}
    (hI : ∀ i, Disjoint (I i) (w738688 (q i) (l₁ i) (l₂ i)))
    (w961203 : ∀ i v a, v747052.v968609 (w127576 w142571.v818032 S.A.F (I i)) Unit ((y v i).step a)) {w : Fin 3 →
             S.v286093}
    (hw : ∀ v, S.w623087 (fun p => S.A.w420401 p.2 (y v p.1)) (w v)) :
    S.w623087 (fun p => w958327 S.A p.2 fun v => w v p ⊞₂ v687841 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1)
        (l₂ p.1) v)
      fun p => w958327 S.A p.2 (w · p) ⊞₂ w392362 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1) :=
          by
  have my := fun v => w566324 (hy v)
  have w187845 := fun v => (h.w037948 v).1
  have hw' : ∀ v, (fun p => dist (S.A.w420401 p.2 (y v p.1)) (w v p)) =o[R.w113581] fun p => (S.lam p.1 :
      ℝ) := hw
  have he := ((IsLittleO.sum fun v (_ : v ∈ Finset.univ) => hw' v).const_mul_left 2).add
    ((S.w096962 (6 + 3 * (2 + 2 * c))).add (h.w503446.comp_tendsto R.w150986))
  have ty := w142713 (by norm_num) my
  have w589363 := w142713 (by norm_num) w187845
  have one : ∀ {z : ℕ → S.A.M.F}, (∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (z i) ∧ w904492.w327685 (z i) (3 *
      (1 * R.w687699 i)) ∧
      S.d.D (z i) ≤ R.v594492 i ^ 60) → ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (z i) ∧ w904492.w327685 (z i) (3 *
          R.w687699 i) ∧
      S.d.D (z i) ≤ R.v594492 i ^ 60 := fun hz => hz.mono fun _ hi => by rwa [one_mul] at hi
  have bound : ∀ᶠ p in R.w113581, dist (w958327 S.A p.2 fun v => w v p ⊞₂ v687841 (S.A.res p.2) (S.lam p.1) (q
      p.1) (l₁ p.1) (l₂ p.1) v)
      (w958327 S.A p.2 (w · p) ⊞₂ w392362 (S.A.res p.2) (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) ≤
      2 * ∑ v, dist (S.A.w420401 p.2 (y v p.1)) (w v p) + ((6 + 3 * (2 + 2 * c)) +
        dist (w634286 S.A (S.w319570 q l₁ l₂ · p.1)) (w392362 S.A.tow058570 (S.lam p.1) (q p.1) (l₁ p.1)
            (l₂ p.1))) := by
    filter_upwards [R.w150986.eventually h.delta, R.w150986.eventually h.2,
      R.w150986.eventually (eventually_all.2 my),
          R.w150986.eventually (eventually_all.2 fun v => (h.w037948 v).2),
      eventually_all.2 fun v => w876949 (my v).v925712 (w187845 v).v925712, ty.2,
      (w142713 (le_refl 2) fun v => (my v).box (w187845 v)).2, w876949 (one ty.1) (one w589363.1)]
      with p hd hi hyi hfw h₁ h₄ h₂ h₃
    obtain ⟨hq, -, w713276, -⟩ := hi
    have add := w179127 (ρ := R.w687699 p.1) (fun v => by simpa using (hyi v).2.1) (fun v => w154408
        _ _) (hI p.1)
      (w961203 p.1) hfw
    have := w670428 p.2 (y := (y · p.1)) (f := (S.w319570 q l₁ l₂ · p.1))
      (u := w392362 S.A.tow058570 (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (f' :=
          v687841 S.A.tow058570 (S.lam p.1) (q p.1) (l₁ p.1) (l₂ p.1)) (w := (w · p)) add
      (fun v => (w104804 (by omega) w713276 hd.1 v).trans hd.2) h₁ h₂ h₃ h₄
    simpa only [w774430, w852189] using this
  exact IsBigO.trans_isLittleO (.of_bound' (bound.mono fun p hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
end v232698

end w357961.w075803
