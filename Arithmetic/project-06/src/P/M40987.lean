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
  refine (v860484.w457222 ⟨c, ?_⟩).1
  filter_upwards [hc, h.w619415, w027870] with i hc hu w513829
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem w206550.w314667 (h : R.w206550 X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.v115716 y)) := by
  have := h.w412954.v840176.add (w172128.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.w037897.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem w206550.v380109 (h : R.w206550 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.v115716 fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.w905847

private theorem w206550.v899235 (h : R.w206550 X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.v115716 fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.w905847

private theorem w206550.w898849 (h : R.w206550 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.w037897, h.w619415, w027870, w171240] with i hx hu hl w513829
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log w513829, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem w206550.w136951 (h : R.w206550 X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := w172128 (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.w037897, h.w619415, w027870, w171240, h3.eventually_lt h.w905847 h.depth]
    with i hx hu hl w513829 hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right w513829] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log w513829, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem w206550.w521622 (h : R.w206550 X Y W x y w u) : R.w300071 fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.w412954.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.w037897, w027870] with i h₁ h₂ h₃
    linarith

private theorem w848129 (Z : w453644) : w220534 (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem w206550.w187910 (h : R.w206550 X Y W x y w u) (k : κ) :
    R.v322820 (X k + w220534 u • Y k) fun i => y i + Real.log (u i) := by
  have := w056912 h.w024166 (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.w136951 h.w521622
  rwa [w848129, add_comm] at this
theorem w206550.w093031 (h : R.w206550 X Y W x y w u) (k : κ) :
    R.v322820 (w220534 u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := w056912 h.w024166 (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.w898849 h.size
  rwa [w848129] at this
theorem w206550.w333755 (h : R.w206550 X Y W x y w u) : R.v115716 (fun i => Real.log (u i)) ≤ R.v115716 y ∧ R.v115716 x = R.v115716 y ∧
    R.v115716 (fun i => x i + Real.log (u i)) = R.v115716 y + R.v115716 (fun i => Real.log (u i)) ∧
    R.v115716 (fun i => y i + Real.log (u i)) = R.v115716 y + R.v115716 fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.w905847 h.w412954.v840176 ?_, v999886 h.w314667,
    v999886 (h.v380109 h.w314667), v999886 (h.v380109 h.w412954.v840176)⟩
  filter_upwards [h.w619415, w027870, w171240] with i hu hl w513829
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) w513829.le
theorem w206550.w265512 (h : R.w206550 X Y W x y w u) :
    R.w265173 (Sum.elim (fun k => X k + w220534 u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.v115716 y + R.v115716 fun i => Real.log (u i))
        (Sum.elim (fun _ => R.v115716 y - R.v115716 fun i => Real.log (u i)) fun β => R.v115716 (w β))) := by
  have hswap : R.v490046 (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.w024166.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    w871138 hswap h.w136951 (h.v380109 h.w412954.v840176) (h.v899235 h.w314667)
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
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset v642603 := fun b i => Finset.univ.image fun α => w080701.v558972 (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    w196662 w683382 c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (w045432.v305283 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end w913560

end w357961.w075803
