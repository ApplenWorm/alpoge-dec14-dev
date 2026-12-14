module
public import P.M91480

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w150153
open w913560 w016296

variable {R : w913560} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem w172128 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp w508728

theorem w027870 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) := by
  filter_upwards [w508728.eventually_ge_atTop (Real.exp 1)] with i hi
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hi)).2 hi

theorem w723450 {z : ℕ → ℝ} (hz : R.w300071 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, w027870, w171240] with i hz hl w513829
  rw [← Real.log_le_iff_le_exp w513829]
  unfold w913560.w195082 at hz
  nlinarith

theorem w291607 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.w300071 x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.w045432 fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine w945152 (w616845 8) (fun i => by positivity) ?_
  filter_upwards [h, w723450 hx, w171240] with i ⟨hc, h1, h2⟩ hxJ w513829
  have hc0 : (0 : ℝ) < c i := Nat.cast_pos.2 (by omega)
  have hA : a i * Real.exp (y i) / c i * R.J i ≤ Real.exp (x i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    linarith
  have t1 : 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) ≤ 4 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) w513829]
    nlinarith
  have t2 : 2 * (c i : ℝ) / Real.exp (y i) ≤ 2 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) w513829]
    nlinarith
  have w823203 : 2 * (c i : ℝ) / Real.exp (x i + Real.log (c i)) ≤ 2 / R.J i := by
    rw [Real.exp_add, Real.exp_log hc0, div_le_div_iff₀ (by positivity) w513829]
    nlinarith
  have : (8 : ℝ) / R.J i = 4 / R.J i + 2 / R.J i + 2 / R.J i := by ring
  linarith

theorem w311346 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (w713276 : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun w713276
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable] at h
  rw [h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem w056912 {Z : σ → w453644} {z : σ → ℕ → ℝ} (h : R.v490046 Z z) {α γ : σ} (w713276 : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.w300071 fun i => z α i + Real.log (c i)) :
    R.v322820 (w220534 c • Z α + w220534 a • Z γ) fun i => z α i + Real.log (c i) := by
  have hm := h.w542664 fun i v => (c i : ℤ) * v α + a i * v γ
  have hL : ∀ i, (w220534 c • Z α + w220534 a • Z γ) i = fun ω => (c i : ℤ) * Z α i ω + a i * Z γ i ω := fun i => by
    funext ω
    simp only [Pi.add_apply, w908549]
  refine w866993 (fun i => ?_) hs ?_
  · rw [hL i]
    exact ((h.1 α i).v908891 (h.1 γ i)).comp fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2
  refine w945152 (hm.add (w291607 (h.2.1 α) hc)) (fun _ => w859181 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  have w428092 : (Measure.pi fun β => w631431 (z β i)).map (fun v => (c i : ℤ) * v α + a i * v γ) =
      ((w631431 (z α i)).prod (w631431 (z γ i))).map fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2 := by
    rw [← w311346 (fun β => w631431 (z β i)) w713276, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  refine (w460993 _ ((Measure.pi fun β => w631431 (z β i)).map fun v => (c i : ℤ) * v α + a i * v γ) _).trans
    (add_le_add (le_of_eq (by rw [hL i])) ?_)
  rw [w428092]
  exact w564441 _ _ hc.1 hac

theorem w934989 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.v860484 (w220534 Q)) (hQ : Q = 1 ∨ R.v115716 (fun i => Real.log (Q i)) < t) :
    R.w045432 fun i => w514042 ((w631431 (z i)).map fun x => x % (Q i : ℤ)) (w842384 (Q i)) := by
  rcases hQ with rfl | hQ
  · simp only [Pi.one_apply, Nat.cast_one, w017908, w883264]
    exact w939843
  have w463900 := (w172128 (R := R)).add hE.w457222.1
  rw [zero_add] at w463900
  refine w945152 (w302222 (z := z) (u := Q) ?_) (fun _ => w859181 _ _)
    (Eventually.of_forall fun i => w790946 _ (h1 i))
  filter_upwards [w463900.eventually_lt hz hQ, w171240] with i hi w513829
  have w307765 : (0 : ℝ) < Q i := Nat.cast_pos.2 (h1 i)
  rw [← add_div, div_lt_div_iff_of_pos_right w513829] at hi
  calc R.J i * Q i = Real.exp (Real.log (R.J i) + Real.log (Q i)) := by
        rw [Real.exp_add, Real.exp_log w513829, Real.exp_log w307765]
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hi.le

theorem w871138 {X Y : κ → w453644} {W : τ → w453644} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.v490046 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.w265173 (Sum.elim (fun k => w220534 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.v115716 (w β))) := by
  intro Q h1 hE hQ
  have hk := fun k : κ => (w291607 (a := fun _ => 1) (h.2.1 (.inl k)) hu).add
    ((w934989 ht (h1 (.inl k)) (hE _) (hQ _)).add (w934989 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))
  have hw := fun β : τ => w934989 (h.2.1 (.inr (.inr β))).v840176 (h1 (.inr (.inr β))) (hE _) (hQ _)
  unfold w913560.w733192
  refine w945152 (h.2.2.add ((w045432.v078602 hk).add (w045432.v078602 hw))) (fun _ => w859181 _ _) ?_
  filter_upwards [hu] with i hu
  have := fun s => w772196 (u := (Q s i : ℤ)) (by exact_mod_cast h1 s i)
  let φ : κ → ℤ × ℤ → ℤ × ℤ := fun k p =>
    ((u i * p.1 + p.2) % (Q (.inl k) i : ℤ), p.1 % (Q (.inr (.inl k)) i : ℤ))
  let ψ : τ → ℤ → ℤ := fun β v => v % (Q (.inr (.inr β)) i : ℤ)
  let F : (κ ⊕ κ ⊕ τ → ℤ) → κ ⊕ κ ⊕ τ → ℤ := fun v =>
    v569708 (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))
  have hF : (fun ω α => (Sum.elim (fun k => w220534 u • X k + Y k) (Sum.elim X W)) α i ω % (Q α i : ℤ)) =
      fun ω => F fun α => Sum.elim X (Sum.elim Y W) α i ω := by
    funext ω α
    rcases α with k | k | β <;> simp [F, φ, ψ, v569708]
  rw [hF]
  refine (w460993 _ ((Measure.pi fun α => w631431
      (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) α i)).map F) _).trans
    (add_le_add (w512642 (w080701.Loc.v361912 fun α => h.1 α i) F _) ?_)
  refine (w396073 _ (fun α => w842384 (Q α i)) φ ψ).trans
    (add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl)
  exact w129250 (x i) (y i) hu.1 (by exact_mod_cast h1 _ i) (by exact_mod_cast h1 _ i)

end w357961.w075803.w150153
