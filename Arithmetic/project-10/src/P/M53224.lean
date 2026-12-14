module

public import P.M84580
public import P.M40987
import P.M19805

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

private theorem w468971 (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ w507849 n r ≤ 1 ∧ c * w507849 n r ≤ ε := by
  have h : Tendsto (fun r => c * w507849 n r) atTop (𝓝 0) := by simpa using (w525006 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((w525006 n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem w481041 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem w401384 {m v T : ℝ} (hm : 0 ≤ m) (w573381 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add w573381]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm w573381.le]
  gcongr

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c)
set_option linter.unusedVariables false in
theorem w131628 (hn : 0 < R.n) (d : w194980 R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.v860484 (w220534 N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.tow678855.v001272, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.w156585 d x - ε * w225675 x ≤ τ.w464261 x := by
  set T := ∑ k, d.t k
  set M := ∑ k, w225675 (w255221.v407895 W d k)
  set s := √W.tow678855.w020316
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN w595136 ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := w468971 R.n (T * s) (half_pos hε)
  obtain ⟨v, w573381, hv₁, hv₂⟩ := w481041 M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, w197232, w464261⟩ := w255221.w755088 W d hN w595136 hr w573381
  have w292883 : τ.𝔞 ≤ v * (M + s) := by
    rw [w197232]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (w464261 x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [w678855.v001272.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact w401384 τ.m.cast_nonneg w573381 count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem w061458 (hn : 0 < R.n) (d : w194980 R) (x : W.X) : W.w156585 d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.w131628 hn d
  have hx : 0 ≤ w225675 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, w464261⟩ := hC 1 (w913560.w058786 1) (fun _ => one_pos) (δ / (2 * w225675 x + 1)) (by positivity)
  have small : δ / (2 * w225675 x + 1) * (2 * w225675 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.w343230 τ x, w464261 x, mul_le_mul_of_nonneg_right bound hx]

theorem w241125 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → w453644} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.v322820 (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.v115716 (z α)) (hu : R.w265173 Z t) (x : W.X) :
    ∑ α, t α * w530770 x (W.tow678855.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have w024166 : ∀ k : {α // 0 < t α}, R.v490046 (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert w913560.v490046.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : w194980 R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, w683382 := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, w162176 := fun k => k.2, w024166 := w024166
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      w849682 := fun α => α.2.trans_le (ht α).2
      w405995 := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.w061458 hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.tow678855.w460050 (w678855.w889322.w845256 (w024166 k)) (e k)]
  rfl

theorem w553336 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → w453644} {z} (h : R.v490046 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, v296260 R.n W.κ (fun j => w (α, j)) * R.v115716 (z α) := by
  refine le_antisymm (W.tow678855.w122147 h.w905906 h.w519313 w) (le_trans (le_of_eq ?_)
    (W.w241125 hn h.w905906 (fun α => ⟨(h.2.1 α).w748896.1, le_rfl⟩) h.v482476 _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.tow678855.w739833 (w678855.w889322.w845256 h), mul_comm]

theorem w798046 (hn : 0 < R.n) {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) : W.tow678855.w451201 𝔭 Set.univ := by
  intro σ _ Z z w512847 _
  have w002935 := w678855.w889322.w845256 w512847
  refine W.tow678855.w649063 h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.tow678855.w340089 w002935, ← W.tow678855.w648077 w002935, W.w553336 hn w512847, W.w553336 hn w512847, W.w553336 hn w512847,
    ← Finset.sum_add_distrib]
  simp only [v296260, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end w370565

end w357961.w075803
