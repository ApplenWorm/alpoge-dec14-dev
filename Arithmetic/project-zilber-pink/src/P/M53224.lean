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
  have hc : Tendsto (fun r => c * w507849 n r) atTop (𝓝 0) := by
    simpa using (w525006 n).const_mul c
  exact ((eventually_gt_atTop 0).and (((w525006 n).eventually (ge_mem_nhds one_pos)).and
    (hc.eventually (ge_mem_nhds hε)))).exists

private theorem w481041 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have c₁ : Continuous fun v : ℝ => v * M := continuous_id.mul continuous_const
  have c₂ : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num))
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) := c₁.tendsto' 0 0 (zero_mul M)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    c₂.tendsto' 0 0 (by rw [Real.zero_rpow (by norm_num), mul_zero])
  obtain ⟨v, w573381, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    (((h₁.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)).and
      ((h₂.mono_left nhdsWithin_le_nhds).eventually (ge_mem_nhds hε)))).exists
  exact ⟨v, w573381, h₁, h₂⟩

private theorem w401384 {m v T : ℝ} (hm : 0 ≤ m) (w573381 : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : m ^ (3 / 4 : ℝ) * v = (m * v) ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow hm w573381.le, mul_assoc, ← Real.rpow_add w573381]
    norm_num
  rw [split]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mul_nonneg hm w573381.le) h (by norm_num))
    (Real.rpow_nonneg w573381.le _)

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c)
set_option linter.unusedVariables false in
theorem w131628 (hn : 0 < R.n) (d : w194980 R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.v860484 (w220534 N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.tow678855.v001272, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.w156585 d x - ε * w225675 x ≤ τ.w464261 x := by
  set S := ∑ k, w225675 (w255221.v407895 W d k)
  set T := ∑ k, d.t k
  set q := √W.tow678855.w020316
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hT : 0 ≤ T := Finset.sum_nonneg fun k _ => (d.w162176 k).le
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  refine ⟨T * (S + q), fun N hN w595136 ε hε => ?_⟩
  obtain ⟨r, hr, hr1, hrε⟩ := w468971 R.n (T * q) (half_pos hε)
  obtain ⟨v, w573381, w651042, w057364⟩ := w481041 S (5 * (S + q) * T ^ (3 / 4 : ℝ)) (half_pos hε)
  obtain ⟨τ, hcop, hm, w197232, w169087⟩ := w255221.w755088 W d hN w595136 hr w573381
  have he : 0 ≤ w507849 R.n r := by unfold w507849; positivity
  have w495259 : 0 ≤ (τ.m : ℝ) * v := mul_nonneg (Nat.cast_nonneg _) w573381.le
  have w641307 : S + w507849 R.n r * q ≤ S + q := by nlinarith
  refine ⟨τ, fun k => Eventually.of_forall (hcop k), ?_, ?_, fun x => ?_⟩
  · calc τ.bound = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (S + w507849 R.n r * q) := by
          rw [w678855.v001272.bound, w197232]; ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (S + q) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (w401384 (Nat.cast_nonneg _) w573381 hm) (by norm_num))
            w641307 (add_nonneg hS (mul_nonneg he hq)) ?_
          exact mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg hT _) (Real.rpow_nonneg w573381.le _))
      _ = 5 * (S + q) * T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by ring
      _ ≤ ε := by linarith
  · calc (τ.m : ℝ) * τ.𝔞 = ((τ.m : ℝ) * v) * (S + w507849 R.n r * q) := by rw [w197232]; ring
      _ ≤ T * (S + q) := mul_le_mul hm w641307 (add_nonneg hS (mul_nonneg he hq)) hT
  · have small : v * S + T * (w507849 R.n r * q) ≤ ε := by
      have : T * (w507849 R.n r * q) = T * q * w507849 R.n r := by ring
      linarith
    have := mul_le_mul_of_nonneg_right small (dist_nonneg : 0 ≤ w225675 x)
    linarith [w169087 x]

theorem w061458 (hn : 0 < R.n) (d : w194980 R) (x : W.X) : W.w156585 d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.w131628 hn d
  have one : R.v860484 (w220534 fun _ => 1) := by
    have e : w220534 (fun _ => 1) = fun _ => (1 : ℤ) := funext fun _ => Nat.cast_one
    rw [e]
    exact w913560.w058786 1
  have hx : 0 ≤ w225675 x := dist_nonneg
  have w305471 : ∀ ε > 0, W.w156585 d x ≤ W.D x + 2 * ε * w225675 x := fun ε hε => by
    obtain ⟨τ, -, hb, -, hg⟩ := hC _ one (fun _ => one_pos) ε hε
    have := mul_le_mul_of_nonneg_right hb hx
    linarith [W.w343230 τ x, hg x]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hpos : 0 < 2 * w225675 x + 1 := by linarith
  have h := w305471 (δ / (2 * w225675 x + 1)) (div_pos hδ hpos)
  have : 2 * (δ / (2 * w225675 x + 1)) * w225675 x ≤ δ := by
    rw [show 2 * (δ / (2 * w225675 x + 1)) * w225675 x = δ * (2 * w225675 x) / (2 * w225675 x + 1) by ring,
      div_le_iff₀ hpos]
    nlinarith
  linarith

theorem w241125 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → w453644} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.v322820 (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.v115716 (z α)) (hu : R.w265173 Z t) (x : W.X) :
    ∑ α, t α * w530770 x (W.tow678855.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let d : w194980 R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, w683382 := id, Z := fun α => Z α.1, z := fun α => z α.1,
      t := fun α => t α.1, w162176 := fun α => α.2,
      card := fun k => (Finset.card_le_one.2 fun a ha b hb => by simp_all).trans (by norm_num)
      w024166 := fun k => by
        have w512847 : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
        have hz : (fun α : {a : {α // 0 < t α} // id a = k} => z α.1.1) = fun _ => z k.1 :=
          funext fun α => congrArg (fun a : {α // 0 < t α} => z a.1) α.2
        show R.v490046 (fun α : {a // id a = k} => Z α.1.1) fun α => z α.1.1
        rw [w512847, hz]
        exact (h k.1).comp ⟨fun _ => (), fun a b _ => Subtype.ext (a.2.trans b.2.symm)⟩
      w849682 := fun α => α.2.trans_le (ht α.1).2
      w405995 := fun Q hQ w717004 =>
        hu.comp (fun α i => (h α).1 () i) (Function.Embedding.subtype _) Q hQ (fun k => (w717004 k).1)
          fun k => Or.inr (w717004 k).2 }
  have block : ∀ k : {α // 0 < t α},
      W.K (fun α : {a // id a = k} => Z α.1.1) (fun p => top R.n 1 p.2) = W.tow678855.ζ 1 (Z k.1) := by
    intro k
    have w512847 : (fun α : {a : {α // 0 < t α} // id a = k} => Z α.1.1) = fun _ => Z k.1 :=
      funext fun α => congrArg (fun a : {α // 0 < t α} => Z a.1) α.2
    let e : {a : {α // 0 < t α} // id a = k} ≃ Unit :=
      { toFun := fun _ => (), invFun := fun _ => ⟨k, rfl⟩, left_inv := fun a => Subtype.ext a.2.symm,
        right_inv := fun _ => rfl }
    rw [w512847]
    exact W.tow678855.w460050 (w678855.w889322.w845256 (h k.1)) e fun p => top R.n 1 p.2
  have lam : W.w156585 d x = ∑ α, t α * w530770 x (W.tow678855.ζ 1 (Z α)) := by
    rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ w713276 =>
      lt_of_le_of_ne (ht α).1 fun h0 => w713276 (by rw [← h0, zero_mul]),
      Finset.sum_subtype (p := fun α => 0 < t α) _ (fun α => by simp)]
    exact Finset.sum_congr rfl fun k _ => by rw [← block k]
  exact lam ▸ W.w061458 hn d x

theorem w553336 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → w453644} {z} (h : R.v490046 Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, v296260 R.n W.κ (fun j => w (α, j)) * R.v115716 (z α) := by
  refine le_antisymm (W.tow678855.w122147 h.w905906 (w678855.w889322.w845256 h).2 w) ?_
  have low := W.w241125 hn h.w905906 (fun α => ⟨(h.2.1 α).w748896.1, le_rfl⟩) h.v482476 (W.K Z w)
  calc ∑ α, v296260 R.n W.κ (fun j => w (α, j)) * R.v115716 (z α)
      = ∑ α, R.v115716 (z α) * w530770 (W.K Z w) (W.tow678855.ζ 1 (Z α)) := Finset.sum_congr rfl fun α _ => by
        rw [W.tow678855.w739833 (w678855.w889322.w845256 h), mul_comm]
    _ ≤ _ := low

theorem w798046 (hn : 0 < R.n) {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) : W.tow678855.w451201 𝔭 Set.univ := by
  intro σ _ Z z hc _
  have hF := w678855.w889322.w845256 hc
  refine W.tow678855.w649063 h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ s
  rw [← W.tow678855.w340089 hF, ← W.tow678855.w648077 hF, W.w553336 hn hc, W.w553336 hn hc,
    W.w553336 hn hc, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [v296260, Pi.add_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_add, NNReal.coe_mul, add_mul,
    Finset.sum_add_distrib]
end w370565

end w357961.w075803
