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

theorem w027870 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp w508728).eventually_ge_atTop 1

theorem w723450 {z : ℕ → ℝ} (hz : R.w300071 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, w027870, w171240] with i h₁ h₂ w513829
  rw [← Real.log_le_iff_le_exp w513829]
  rw [w195082] at h₁
  nlinarith

theorem w291607 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.w300071 x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.w045432 fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine w045432.add (w045432.add ?_ (w302222 (h.mono fun _ h => h.2.1))) (w302222 ?_)
  · refine w945152 (w616845 4) (fun i => by positivity) ?_
    filter_upwards [h, w723450 hx, w171240] with i h hx w513829
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) w513829]
    linarith
  · filter_upwards [h, w723450 hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem w311346 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (w713276 : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun w713276
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem w056912 {Z : σ → w453644} {z : σ → ℕ → ℝ} (h : R.v490046 Z z) {α γ : σ} (w713276 : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.w300071 fun i => z α i + Real.log (c i)) :
    R.v322820 (w220534 c • Z α + w220534 a • Z γ) fun i => z α i + Real.log (c i) := by
  refine w866993 (fun i => ((h.1 α i).v908891 (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.w542664 fun i v => (c i : ℤ) * v α + a i * v γ).add (w291607 (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => w859181 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (w460993 _ _ _).trans (add_le_add le_rfl ?_)
  have := w564441 (z α i) (z γ i) hc.1 hac
  rwa [← w311346 (fun α => w631431 (z α i)) w713276, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem w934989 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.v860484 (w220534 Q)) (hQ : Q = 1 ∨ R.v115716 (fun i => Real.log (Q i)) < t) :
    R.w045432 fun i => w514042 ((w631431 (z i)).map fun x => x % (Q i : ℤ)) (w842384 (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, w017908, w883264]
    exact w939843
  refine (w302222 ?_).mono (fun _ => w859181 _ _) fun i => w790946 _ (h1 i)
  have h₁ := w172128.add hE.w457222.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, w171240] with i hi w513829
  have w307765 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right w513829, ← Real.log_mul w513829.ne' w307765.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos w513829 w307765)).1 hi).le

theorem w871138 {X Y : κ → w453644} {W : τ → w453644} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.v490046 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.w265173 (Sum.elim (fun k => w220534 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.v115716 (w β))) := by
  intro Q h1 hE hQ
  have w860464 : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have w286148 : ∀ k, R.w045432 fun i => w514042 (((w631431 (x i)).prod (w631431 (y i))).map (φ i k))
      ((w842384 (Q (.inl k) i)).prod (w842384 (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.w300071 x := h.2.1 (.inl k)
    refine ((w291607 (a := fun _ => 1) hx hu).add ((w934989 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (w934989 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => w859181 _ _) ?_
    filter_upwards [hu] with i hu using w129250 _ _ hu.1 (w860464 _ _) (w860464 _ _)
  have hW : ∀ β, R.w045432 fun i => w514042 ((w631431 (w β i)).map (ψ i β)) (w842384 (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.w300071 (w β) := h.2.1 (.inr (.inr β))
    w934989 hw.v840176 (h1 _) (hE _) (hQ (.inr (.inr β)))
  have w428092 := h.w542664 fun i v =>
    v569708 (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (w428092.add ((w045432.v078602 w286148).add (w045432.v078602 hW))).mono (fun _ => w859181 _ _) fun i => ?_
  have := fun s => w772196 (w860464 s i)
  have w066773 := w396073 (fun s => w631431 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => w842384 (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at w066773
  refine (w460993 _ _ _).trans (add_le_add (le_of_eq ?_) w066773)
  refine congrArg (fun F => w514042 (w682678.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end w357961.w075803.w150153
