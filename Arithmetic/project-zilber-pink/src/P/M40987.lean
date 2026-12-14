module
public import P.M61676
import P.M64699
import P.M67877

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w913560
open w016296 w150153
variable {R : w913560} {κ τ : Type} [Fintype κ] [Fintype τ]
structure w206550 (R : w913560) (X Y : κ → w453644) (W : τ → w453644) (x y : ℕ → ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  w024166 : R.v490046 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  w037897 : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  w619415 : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.v115716 fun i => Real.log (u i)
  w412954 : R.w300071 y
  size : R.w300071 fun i => x i + Real.log (u i)
variable {X Y : κ → w453644} {W : τ → w453644} {x y w u}
private theorem w206550.w905847 (h : R.w206550 X Y W x y w u) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.v115716 fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.w412954.2
  refine v064218 (C := c) ?_
  filter_upwards [h.w619415, hc, w027870 (R := R), w171240] with i hu hy hl w513829
  have h0 : 0 ≤ Real.log (u i) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ u i))
  rw [abs_of_nonneg (div_nonneg h0 w513829.le), div_le_iff₀ w513829]
  linarith [hu.2]
private theorem w206550.w314667 (h : R.w206550 X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 y)) := by
  have := h.w412954.v840176.add ((w172128 (R := R)).const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [h.w037897] with i hi
  rw [hi, add_div, mul_div_assoc]
private theorem w206550.v380109 (h : R.w206550 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.v115716 fun i => Real.log (u i))) :=
  (hz.add h.w905847).congr fun _ => (add_div _ _ _).symm
private theorem w206550.v899235 (h : R.w206550 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.v115716 fun i => Real.log (u i))) :=
  (hz.sub h.w905847).congr fun _ => (sub_div _ _ _).symm
private theorem w206550.v487102 (h : R.w206550 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 1 ≤ R.J i ∧
    2 ≤ u i ∧ 0 ≤ Real.log (R.J i) ∧ R.J i * u i ≤ Real.exp (y i) ∧ Real.exp (x i) = Real.exp (y i) * R.J i ^ 2 := by
  filter_upwards [h.w619415, h.w037897, w171240, w027870] with i hu hx w513829 hl
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h1 := Real.add_one_le_exp (Real.log (R.J i))
  rw [Real.exp_log w513829] at h1
  refine ⟨w513829, by linarith, hu.1, by linarith, ?_, ?_⟩
  · calc R.J i * u i = Real.exp (Real.log (u i) + Real.log (R.J i)) := by
          rw [Real.exp_add, Real.exp_log hu0, Real.exp_log w513829, mul_comm]
      _ ≤ Real.exp (y i) := Real.exp_le_exp.2 hu.2
  · rw [hx, Real.exp_add, show 2 * Real.log (R.J i) = Real.log (R.J i) + Real.log (R.J i) by ring,
      Real.exp_add, Real.exp_log w513829, sq]
private theorem w206550.w898849 (h : R.w206550 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.v487102] with i ⟨w513829, hJ1, hu, _, hy, hx⟩
  refine ⟨by omega, hy, ?_⟩
  have hu' : (2 : ℝ) ≤ u i := by exact_mod_cast hu
  rw [hx, Nat.cast_one, one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (u i : ℝ) * R.J i by nlinarith) (Real.exp_pos (y i)).le]
private theorem w206550.w136951 (h : R.w206550 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h1 := h.w905847.eventually (lt_mem_nhds (half_lt_self h.depth))
  have h2 := (w172128 (R := R)).eventually (gt_mem_nhds (show (0 : ℝ) < (R.v115716 fun i => Real.log (u i)) / 6 by
    linarith [h.depth]))
  filter_upwards [h.v487102, h1, h2] with i ⟨w513829, hJ1, hu, hl, hy, hx⟩ h1 h2
  rw [lt_div_iff₀ w513829] at h1
  rw [div_lt_iff₀ w513829] at h2
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast (by omega : 0 < u i)
  have h3 : R.J i ^ 3 ≤ u i := by
    have e : Real.exp (Real.log (R.J i) + Real.log (R.J i) + Real.log (R.J i)) = R.J i ^ 3 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log w513829]
      ring
    rw [← e, ← Real.exp_log hu0]
    exact Real.exp_le_exp.2 (by linarith)
  have := Real.exp_pos (y i)
  refine ⟨by omega, ?_, ?_⟩
  · rw [hx]
    exact hy.trans (le_mul_of_one_le_right this.le (one_le_pow₀ hJ1))
  · rw [hx, Nat.cast_one, one_mul]
    calc R.J i * (Real.exp (y i) * R.J i ^ 2) = R.J i ^ 3 * Real.exp (y i) := by ring
      _ ≤ u i * Real.exp (y i) := mul_le_mul_of_nonneg_right h3 this.le
private theorem w206550.w521622 (h : R.w206550 X Y W x y w u) : R.w300071 fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hc'⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.w412954.1, h.v487102] with i hy ⟨_, _, hu, _⟩
    have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast (by omega : 1 ≤ u i))
    linarith
  · filter_upwards [hc', h.w037897, h.v487102] with i h1 h2 ⟨_, _, _, hl, _⟩
    linarith
private theorem w848129 (Z : w453644) : w220534 (fun _ => 1) • Z = Z := funext fun _ => funext fun _ => by simp

theorem w206550.w187910 (h : R.w206550 X Y W x y w u) (k : κ) :
    R.v322820 (X k + w220534 u • Y k) fun i => y i + Real.log (u i) := by
  have := w056912 h.w024166 (α := Sum.inr (Sum.inl k)) (γ := Sum.inl k) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.w136951 h.w521622
  rw [w848129, add_comm] at this
  exact this
theorem w206550.w093031 (h : R.w206550 X Y W x y w u) (k : κ) :
    R.v322820 (w220534 u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := w056912 h.w024166 (α := Sum.inl k) (γ := Sum.inr (Sum.inl k)) (by simp) (a := fun _ => 1) (c := u)
    (Eventually.of_forall fun i => Nat.coprime_one_left _) h.w898849 h.size
  rw [w848129] at this
  exact this
theorem w206550.w333755 (h : R.w206550 X Y W x y w u) : R.v115716 (fun i => Real.log (u i)) ≤ R.v115716 y ∧ R.v115716 x = R.v115716 y ∧
    R.v115716 (fun i => x i + Real.log (u i)) = R.v115716 y + R.v115716 (fun i => Real.log (u i)) ∧
    R.v115716 (fun i => y i + Real.log (u i)) = R.v115716 y + R.v115716 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.w905847 h.w412954.v840176 ?_, v999886 h.w314667,
    v999886 (h.v380109 h.w314667), v999886 (h.v380109 h.w412954.v840176)⟩
  filter_upwards [h.w619415, h.v487102] with i hu ⟨w513829, _, _, hl, _⟩
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) w513829.le
theorem w206550.w265512 (h : R.w206550 X Y W x y w u) :
    R.w265173 (Sum.elim (fun k => X k + w220534 u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.v115716 y + R.v115716 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.v115716 y - R.v115716 fun i => Real.log (u i)) fun β => R.v115716 (w β))) := by
  let e := ((Equiv.sumAssoc κ κ τ).symm.trans ((Equiv.sumComm κ κ).sumCongr (Equiv.refl τ))).trans
    (Equiv.sumAssoc κ κ τ)
  have hc : R.v490046 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    convert h.w024166.comp e.toEmbedding using 1 <;> funext a <;> rcases a with k | k | β <;> rfl
  have := w871138 hc h.w136951 (h.v380109 h.w412954.v840176) (h.v899235 h.w314667)
  rw [show (fun k => X k + w220534 u • Y k) = fun k => w220534 u • Y k + X k from funext fun k => add_comm _ _]
  exact this
theorem w206550.w944287 (h : R.w206550 X Y W x y w u) :
    R.w265173 (Sum.elim (fun k => w220534 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.v115716 y + R.v115716 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.v115716 y - R.v115716 fun i => Real.log (u i)) fun β => R.v115716 (w β))) :=
  w871138 h.w024166 h.w898849 (h.v380109 h.w314667) (h.v899235 h.w412954.v840176)
theorem w361043 {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ → w453644} (l : ∀ α i, Loc (Z α i))
    (w683382 : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.w733192 Z fun α i => ∏ b with c b = w683382 α, Q b i) :
    ∃ H : κ → Set w675311, w686907 H ∧ ∀ b, ∀ g ∈ H b, ∀ α, w683382 α = c b → R.v341837 (Q b) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin (κ × σ)).toEmbedding.trans Fin.valEmbedding
  let P : ℕ → Prop := fun i => (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)
  let g : w675311 := fun i => if hi : P i then (w196662 w683382 c (fun α => l α i) hi.1 hi.2 idx).choose else 1
  let I : κ → ℕ → Finset v642603 := fun b i => {α | w683382 α = c b}.toFinset.image fun α => w080701.v558972 (Q b i) (idx (b, α))
  have hI : ∀ i, Pairwise fun a b => Disjoint (I a i) (I b i) := fun i a b hab => by
    refine Finset.disjoint_left.2 fun m ha hb => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨α', -, he⟩ := Finset.mem_image.1 hb
    exact hab (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : w354531).1 ω m = ω m}, ⟨g, I, hI, fun _ => rfl⟩, ?_⟩
  intro b h hh α hb
  refine w045432.mono' (w045432.v305283 hu 2) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hQ] with i hi
  have e : g i = (w196662 w683382 c (fun α => l α i) hi.1 hi.2 idx).choose := dite_eq_left hi
  refine (w196662 w683382 c (fun α => l α i) hi.1 hi.2 idx).choose_spec b α hb (h i) fun ω => ?_
  rw [← e]
  exact hh i ω (w080701.v558972 (Q b i) (idx (b, α))) (Finset.mem_image.2 ⟨α, by simpa using hb, rfl⟩)
end w913560

end w357961.w075803
