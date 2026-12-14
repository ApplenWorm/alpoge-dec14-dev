import P.M27517
import P.M35156
import P.M18852

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.v071449
open Matrix Complex w581521 w581521.L w175273.S Set Filter Topology
open w228282 (w221971 v708981)

theorem w044163 {ι : Type} {z : ι → ℂ} (hz : Summable fun i => ‖z i‖) (b : ∀ i, ‖z i‖ ≤ 1) :
    (∀ j N, Summable fun i => z i ^ (j + 1) * ((1 + z i) / 2) ^ N) ∧ Tendsto (fun N => ∑' i, z i ^ (0 + 1) * ((1 + z i) / 2) ^ N)
      atTop (𝓝 (∑' i, ((if z i = 1 then 1 else 0 : ℝ) : ℂ))) := by
  have c : ∀ i, z i ≠ 1 → ‖(1 + z i) / 2‖ < 1 := fun i e => by
    have := norm_combo_lt_of_ne (norm_one (α := ℂ)).le (b i) e.symm one_half_pos one_half_pos (add_halves 1)
    rwa [show (1 + z i) / 2 = (1 / 2 : ℝ) • (1 : ℂ) + (1 / 2 : ℝ) • z i by simp; ring]
  have k : ∀ j N i, ‖z i ^ (j + 1) * ((1 + z i) / 2) ^ N‖ ≤ ‖z i‖ := fun j N i => by
    rw [norm_mul, norm_pow, norm_pow, pow_succ', mul_assoc]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (b i)) (by positivity)
      (pow_le_one₀ (norm_nonneg _) ?_))
    by_cases e : z i = 1
    · simp [e]
    · exact (c i e).le
  refine ⟨fun j N => hz.of_norm_bounded (k j N), tendsto_tsum_of_dominated_convergence hz (fun i => ?_) (.of_forall (k 0))⟩
  split_ifs with e
  · simp [e]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (c i e)).const_mul (z i)
theorem w231237 {ι : Type} {z : ι → ℝ} (hz : Summable z) {r : ℝ} (h : 0 < r) : {i | r ≤ z i}.Finite :=
  Set.Finite.subset (hz.tendsto_cofinite_zero.eventually_lt_const h) fun i (u : r ≤ z i) (v : z i < r) => v.not_ge u
theorem w277985 {ι κ : Type} {z : ι → ℂ} {z' : κ → ℂ} (hz : Summable fun i => ‖z i‖) (hz' : Summable fun i => ‖z' i‖)
    (h : ∀ j, ∑' i, z i ^ (j + 1) = ∑' i, z' i ^ (j + 1)) (i : ι) (hi : ∀ k, ‖z' k‖ < ‖z i‖) : z i = 0 := by_contra fun c => by
  obtain ⟨m, m1, w066881⟩ := exists_max_image _ (fun i => ‖z i‖) (w231237 hz (norm_pos_iff.2 c)) ⟨i, le_refl ‖z i‖⟩
  have p := (norm_pos_iff.2 c).trans_le m1
  have s : ∀ {ι : Type} {w : ι → ℂ}, (Summable fun i => ‖w i‖) → Summable fun i => ‖w i / z m‖ := fun u => by
    simpa only [norm_div] using u.div_const _
  have b : ∀ k, ‖z' k / z m‖ < 1 := fun k => by rw [norm_div, div_lt_one p]; exact (hi k).trans_le m1
  obtain ⟨a1, a2⟩ := w044163 (s hz) fun k => by
    rw [norm_div, div_le_one p]; exact (le_total ‖z i‖ ‖z k‖).elim (w066881 k) fun u => u.trans m1
  obtain ⟨w747348, w583709⟩ := w044163 (s hz') fun k => (b k).le
  have e : ∀ N j, ∑' i, (z i / z m) ^ (j + 1) * ((1 + z i / z m) / 2) ^ N = ∑' i, (z' i / z m) ^ (j + 1) * ((1 + z' i / z m) / 2) ^ N := by
    intro N
    induction N with
    | zero => intro j; simp only [pow_zero, mul_one, div_pow, tsum_div_const, h]
    | succ N ih =>
      intro j
      have r : ∀ x : ℂ, x ^ (j + 1) * ((1 + x) / 2) ^ (N + 1) = (x ^ (j + 1) * ((1 + x) / 2) ^ N + x ^ (j + 1 + 1) * ((1 + x) / 2) ^ N) / 2 :=
        fun x => by ring
      simp only [r, tsum_div_const, (a1 j N).tsum_add (a1 (j + 1) N), (w747348 j N).tsum_add (w747348 (j + 1) N), ih]
  have := tendsto_nhds_unique (a2.congr fun N => e N 0) w583709
  rw [tsum_congr fun k => congrArg ofReal (if_neg fun q : z' k / z m = 1 => (b k).ne (by rw [q, norm_one])), ← ofReal_tsum, ← ofReal_tsum,
    tsum_zero, ofReal_inj] at this
  refine (Summable.tsum_pos ((s hz).of_nonneg_of_le (fun _ => by positivity) fun k => ?_) (fun _ => by positivity) m ?_).ne' this
  · split_ifs with q
    · rw [q, norm_one]
    · exact norm_nonneg _
  · rw [if_pos (div_self (norm_pos_iff.1 p))]; exact one_pos
theorem w546767 {H : Type} [Group H] (Γ : Subgroup H) {T : Set H} (hT : T.Finite) :
    ∃ M : ℕ, 0 < M ∧ ∀ ν : H, (∀ j : ℕ, ∃ t ∈ T, t⁻¹ * ν ^ j ∈ Γ) → ν ^ M ∈ Γ := by
  refine ⟨hT.toFinset.card.factorial, Nat.factorial_pos _, fun ν h => ?_⟩
  choose t t1 t2 using h
  obtain ⟨i, u, j, v, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (hT.toFinset.card + 1))
    (t := hT.toFinset) (by simp) (f := t) fun j _ => hT.mem_toFinset.2 (t1 j)
  wlog l : i < j generalizing i j
  · exact this j v i u ne.symm e.symm (by omega)
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt l) (show j - i ≤ hT.toFinset.card by have := Finset.mem_range.1 v; omega)
  rw [hc, pow_mul]
  refine pow_mem ?_ c
  have := mul_mem (inv_mem (t2 i)) (t2 j)
  rwa [e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, ← Nat.add_sub_cancel' l.le, pow_add, inv_mul_cancel_left] at this

variable {n : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ}
theorem w232222 (x y : ℂ) : w221971 (x + y) = w221971 x * w221971 y := by rw [w221971, mul_add, exp_add]; rfl
theorem w335586 (x : ℂ) : w221971 x ≠ 0 := exp_ne_zero _
theorem w149672 (x : ℂ) : ‖w221971 x‖ = Real.exp (-(2 * Real.pi * x.im)) := by simp [w221971, norm_exp]
theorem w072040 (χ χ' : w295602 n ℚ) : v508012 ℂ (χ + χ') = v508012 ℂ χ + v508012 ℂ χ' := funext fun _ => Rat.cast_add _ _
section
variable {R : Type} [Field R] [CharZero R] {s s' : w295602 n R}
def v885041 (D : w194980 n) (s : w295602 n R) : w427199 n R := 1 + ad D.L R s
theorem w407332 (h : s ∈ G D R 2) (v : w295602 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← v989340 (D := D) v, mulVec_add, mulVec_add, w156768 h (v881710 v), w612142 h (w066881 v), add_zero, add_zero]; exact w361513 h (v674970 v)
theorem w584623 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  w231635 fun v => by rw [← mulVec_mulVec, w612142 h (w407332 h' v), zero_mulVec]
theorem w222806 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : v885041 D s * v885041 D s' = v885041 D (s + s') := by
  simp only [v885041, w512220, mul_add, add_mul, w584623 h h', one_mul, mul_one, add_zero, add_assoc]
theorem w603365 : v885041 D (0 : w295602 n R) = 1 := by rw [v885041, w611040, add_zero]
theorem w469098 (h : s ∈ G D R 2) : v885041 D s * v885041 D (-s) = 1 := by rw [w222806 h (neg_mem h), add_neg_cancel, w603365]
theorem w356968 (h : s ∈ G D R 2) : (v885041 D s).det ≠ 0 := (isUnit_det_of_right_inverse (w469098 h)).ne_zero
theorem w183159 (h : s ∈ G D R 2) : w954675 D.L (v885041 D s) := fun x => by
  rw [v885041, add_mulVec, one_mulVec, w512220, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), w584623 (w407332 h x) h, w343292]
  noncomm_ring
end
theorem w024719 (a b : w427199 n ℝ) : v708981 (a * b) = v708981 a * v708981 b := Matrix.map_mul (f := ofRealHom)
theorem w178345 : v708981 (1 : w427199 n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem w837064 (s : w295602 n ℝ) : v708981 (v885041 D s) = v885041 D (v337716 s) := by
  rw [v885041, v885041, w108612, ← w178345]; exact Matrix.map_add _ ofReal_add _ _
theorem w431701 (γ : w473129 n) : v708981 (w656176 ℝ γ) = w656176 ℂ γ := Matrix.ext fun _ _ => ofReal_intCast _
theorem w923417 (x : w295602 n ℂ) : x = v337716 (re ∘ x) + I • v337716 (im ∘ x) := funext fun i => by simp [v337716, mul_comm I]
theorem w302944 {m : ℕ} {L : w148367 m} {a : w427199 m ℝ} (h : w954675 L a) : w954675 L (v708981 a) := fun x => by
  have e : ∀ u, v708981 a * ad L ℂ (v337716 u) = ad L ℂ (v708981 a *ᵥ v337716 u) * v708981 a := fun u => by
    rw [v708981, ← w801708, w108612, w108612]; exact (w024719 _ _).symm.trans ((congrArg v708981 (h u)).trans (w024719 _ _))
  rw [w923417 x, mulVec_add, mulVec_smul, w512220, w512220, w758509, w758509, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e, e]
theorem w147126 {k : ℕ} {v : w295602 n ℝ} (h : v ∈ G D ℝ k) : v337716 v ∈ G D ℂ k := w498036 ofRealHom h
variable {a b : w427199 n ℝ} {s : w295602 n ℂ} {B B₀ : w196953 D μ₀} {g : w427199 (w293545 D μ₀) ℂ}
theorem w781904 (h : w323984 D μ₀ a) (u : s ∈ G D ℂ 2) : v708981 a *ᵥ s = s := by
  rw [← (w730162 u).2.2, mulVec_mulVec, ← w550759 ofRealHom]
  exact congrArg (· *ᵥ s) ((w024719 _ _).symm.trans (congrArg v708981 (w231635 fun v => by rw [← mulVec_mulVec, h.2.2.1 _ (w066881 v)])))
theorem w694766 (h : w323984 D μ₀ a) (u : s ∈ G D ℂ 2) : v708981 a * v885041 D s = v885041 D s * v708981 a := by
  rw [v885041, mul_add, add_mul, w302944 h.2.1, w781904 h u, mul_one, one_mul]
theorem w985350 (h : w323984 D μ₀ a) : (v708981 a).det ≠ 0 := (ofRealHom.map_det a).symm.trans_ne (ofReal_ne_zero.2 h.1)
theorem w748455 (h : w323984 D μ₀ a) (u : μ ∈ v202846 D μ₀) : v708981 a *ᵥ μ ∈ v202846 D μ₀ := h.2.2.2.le ⟨μ, u, rfl⟩
def v481252 (h : w427199 n ℂ) (B : w196953 D μ₀) : w196953 D μ₀ := (hᵀ * of B :)
def w894435 (B : w196953 D μ₀) (g : w427199 (w293545 D μ₀) ℂ) : w196953 D μ₀ := (of B * g :)
def v869863 (D : w194980 n) (μ₀ : w295602 n ℂ) : Set (w196953 D μ₀) := {B | ∃ μ, w012146 D μ₀ μ B}
def v115716 (a : w427199 n ℝ) : ℝ := 1 + ∑ i, ∑ j, |a i j|
theorem w873907 (h h' : w427199 n ℂ) : v481252 h' (v481252 h B) = v481252 (h * h') B :=
  show h'ᵀ * (hᵀ * of B) = (h * h')ᵀ * of B by rw [transpose_mul, Matrix.mul_assoc]
theorem w129485 : v481252 1 B = B := show (1 : w427199 n ℂ)ᵀ * of B = of B by rw [transpose_one, Matrix.one_mul]
theorem w814182 (h : w427199 n ℂ) : v481252 h (w894435 B g) = w894435 (v481252 h B) g := (Matrix.mul_assoc hᵀ (of B) g).symm
theorem w281198 {h : w427199 n ℂ} (m : w954675 D.L h) (d : h.det ≠ 0) (u : μ ∈ v202846 D μ₀) (f : w012146 D μ₀ (h *ᵥ μ) B) : w012146 D μ₀ μ (v481252 h B) :=
  ⟨u, show _ * (hᵀ * of B) = -(hᵀ * of B) by
    rw [← Matrix.mul_assoc, ← transpose_mul, m, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg],
    (rank_mul_eq_right_of_isUnit_det hᵀ (of B) (by rw [det_transpose]; exact d.isUnit)).trans f.2.2⟩
theorem w664489 (d : g.det ≠ 0) (f : w012146 D μ₀ μ B) : w012146 D μ₀ μ (w894435 B g) :=
  ⟨f.1, show _ * (of B * g) = -(of B * g) by rw [← Matrix.mul_assoc, f.2.1, Matrix.neg_mul],
    (rank_mul_eq_left_of_isUnit_det g (of B) d.isUnit).trans f.2.2⟩
theorem w399734 (h : w323984 D μ₀ a) (f : w012146 D μ₀ μ B) : ∃ μ', μ = v708981 a *ᵥ μ' ∧ w012146 D μ₀ μ' (v481252 (v708981 a) B) := by
  obtain ⟨μ', u, rfl⟩ := h.2.2.2.ge f.1
  exact ⟨μ', rfl, w281198 (w302944 h.2.1) (w985350 h) u f⟩
theorem w478022 (h : w323984 D μ₀ a) (f : B ∈ v869863 D μ₀) : v481252 (v708981 a) B ∈ v869863 D μ₀ := let ⟨_, f⟩ := f; (w399734 h f).imp fun _ u => u.2
theorem w341602 (B : w196953 D μ₀) (i j) : AnalyticAt ℂ (fun x : w196953 D μ₀ => x i j) B :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := B)) i) j
theorem w439844 (h : w427199 n ℂ) (B : w196953 D μ₀) : AnalyticAt ℂ (v481252 h) B := AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
  show AnalyticAt ℂ (fun x : w196953 D μ₀ => ∑ k, h k i * x k j) B from Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (w341602 B k j)
theorem w415075 (a : w427199 n ℝ) : 1 ≤ v115716 a := le_add_of_nonneg_right (by positivity)
theorem w678616 (a : w427199 n ℝ) (i j) : |a i j| ≤ v115716 a := by
  have := (Finset.single_le_sum (f := fun j => |a i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |a i j|) (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [v115716]; linarith
theorem w977174 (a b : w427199 n ℝ) : v115716 (a * b) ≤ v115716 a * v115716 b := by
  have : ∑ i, ∑ j, |(a * b) i j| ≤ (∑ i, ∑ k, |a i k|) * ∑ k, ∑ j, |b k j| := by
    simp only [Finset.sum_mul, mul_apply]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [abs_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => ∑ j, |b k j|) (fun _ _ => by positivity) (Finset.mem_univ k))
      (abs_nonneg _)
  have p := w415075 a
  have q := w415075 b
  simp only [v115716] at *
  nlinarith

structure w380327 (D : w194980 n) (μ₀ : w295602 n ℂ) (k : ℕ) (χ : w295602 n ℚ) (f : w196953 D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f (v869863 D μ₀)
  wt : ∀ B ∈ v869863 D μ₀, ∀ g, g.det ≠ 0 → f (w894435 B g) * g.det ^ k = f B
  index : ∀ s ∈ G D ℂ 2, ∀ B ∈ v869863 D μ₀, f (v481252 (v885041 D s) B) = w221971 (v508012 ℂ χ ⬝ᵥ s) * f B
variable {k k' : ℕ} {χ χ' : w295602 n ℚ} {f f' : w196953 D μ₀ → ℂ} {Γ : Subgroup (w473129 n)}
theorem w326814 (h : w951978 D μ₀ k χ f) : w380327 D μ₀ k χ f := ⟨h.holo, fun B ⟨μ, u⟩ => h.wt μ B u, fun s v B ⟨μ, u⟩ => h.index s v μ B u⟩
theorem w949758 (h : w232148 D μ₀ Γ k χ f) : w951978 D μ₀ k χ f :=
  ⟨h.holo, h.wt, h.index, fun μ B u => (h.bdd μ B u).imp fun _ v => ⟨0, fun a w => by simpa using v a w⟩⟩
theorem w380327.c (z : ℂ) : w380327 D μ₀ 0 0 fun _ => z := ⟨analyticOn_const, fun _ _ _ _ => by simp, fun _ _ _ _ => by simp [v508012, w221971, dotProduct]⟩
theorem w380327.mul (h : w380327 D μ₀ k χ f) (h' : w380327 D μ₀ k' χ' f') : w380327 D μ₀ (k + k') (χ + χ') (f * f') :=
  ⟨h.holo.mul h'.holo, fun B u g v => by rw [Pi.mul_apply, Pi.mul_apply, ← h.wt B u g v, ← h'.wt B u g v]; ring, fun s v B u => by
    rw [Pi.mul_apply, Pi.mul_apply, h.index s v B u, h'.index s v B u, w072040, add_dotProduct, w232222]; ring⟩
theorem w775171 (h : w232148 D μ₀ Γ k χ f) (h' : w232148 D μ₀ Γ k χ f') (c c' : ℂ) : w232148 D μ₀ Γ k χ (c • f + c' • f') := by
  refine ⟨(analyticOn_const.mul h.holo).add (analyticOn_const.mul h'.holo), fun μ B u g v => ?_, fun γ v μ B u => ?_, fun s v μ B u => ?_,
    fun μ B u => ?_⟩
  · show (c * f _ + c' * f' _) * _ = c * f B + c' * f' B
    rw [← h.wt μ B u g v, ← h'.wt μ B u g v]; ring
  · exact congrArg₂ (c * · + c' * ·) (h.inv γ v μ B u) (h'.inv γ v μ B u)
  · show c * f _ + c' * f' _ = _ * (c * f B + c' * f' B)
    rw [h.index s v μ B u, h'.index s v μ B u]; ring
  · obtain ⟨C, p⟩ := h.bdd μ B u
    obtain ⟨C', p'⟩ := h'.bdd μ B u
    refine ⟨‖c‖ * C + ‖c'‖ * C', fun a w => (norm_add_le (c * f _) (c' * f' _)).trans ?_⟩
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (p a w) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (p' a w) (norm_nonneg _))
def w822690 (D : w194980 n) (χ χ' : w295602 n ℚ) : Prop := ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x
theorem w262235 (u : s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ))) : s ∈ G D ℂ 2 :=
  Submodule.span_le.2 (forall_mem_image.2 fun _ v => w498036 (Rat.castHom ℂ) (D.low v)) u
theorem w762222 (χ x : w295602 n ℚ) : v508012 ℂ χ ⬝ᵥ v508012 ℂ x = ((χ ⬝ᵥ x : ℚ) : ℂ) := by simp [v508012, dotProduct]
theorem w822690.c (h : w822690 D χ χ') (u : s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ))) : v508012 ℂ χ ⬝ᵥ s = v508012 ℂ χ' ⬝ᵥ s :=
  LinearMap.eqOn_span' (f := dotProductBilin ℂ ℂ (v508012 ℂ χ)) (g := dotProductBilin ℂ ℂ (v508012 ℂ χ'))
    (forall_mem_image.2 fun x v => (w762222 χ x).trans ((congrArg _ (h x v)).trans (w762222 χ' x).symm)) u
def v141761 (D : w194980 n) (μ₀ : w295602 n ℂ) (Γ : Subgroup (w473129 n)) (k : ℕ) (χ : w295602 n ℚ) : Submodule ℂ (w196953 D μ₀ → ℂ) :=
  Submodule.span ℂ {F | ∃ χ', w232148 D μ₀ Γ k χ' F ∧ w822690 D χ' χ}
structure w632472 (D : w194980 n) (μ₀ : w295602 n ℂ) : Prop where
  grp : ∀ a b, w323984 D μ₀ a → w323984 D μ₀ b → w323984 D μ₀ (a * b) ∧ w323984 D μ₀ a⁻¹
  w821175 : ∀ μ ∈ v202846 D μ₀, ∀ s ∈ G D ℂ 2, v885041 D s *ᵥ μ ∈ v202846 D μ₀
  ex : ∀ μ ∈ v202846 D μ₀, ∃ B, w012146 D μ₀ μ B
  two : ∀ μ B B', w012146 D μ₀ μ B → w012146 D μ₀ μ B' → ∃ g, g.det ≠ 0 ∧ B' = w894435 B g
variable (c : w632472 D μ₀)
include c
theorem w632472.w665059 (u : s ∈ G D ℂ 2) (f : w012146 D μ₀ μ B) : w012146 D μ₀ (v885041 D (-s) *ᵥ μ) (v481252 (v885041 D s) B) :=
  w281198 (w183159 u) (w356968 u) (c.w821175 μ f.1 _ (neg_mem u)) (by rwa [mulVec_mulVec, w469098 u, one_mulVec])
theorem w632472.v905798 {s : w295602 n ℝ} (u : s ∈ G D ℝ 2) : w323984 D μ₀ (v885041 D s) := by
  refine ⟨w356968 u, w183159 u, fun t v => by rw [v885041, add_mulVec, one_mulVec, w612142 u v, add_zero], ?_⟩
  rw [show (v885041 D s).map ofReal = _ from w837064 s]
  exact Subset.antisymm (image_subset_iff.2 fun μ m => c.w821175 μ m _ (w147126 u)) fun μ m =>
    ⟨_, c.w821175 μ m _ (neg_mem (w147126 u)), by simp only [mulVec_mulVec, w469098 (w147126 u), one_mulVec]⟩
theorem w632472.w382262 {F} (h : F ∈ v141761 D μ₀ Γ k χ) : ∃ Φ ∈ w382262 D μ₀ Γ, ∀ μ B, w012146 D μ₀ μ B → (Φ μ = 0 ↔ F B = 0) := by
  classical
  obtain ⟨s, f, p, rfl⟩ : ∃ (s : Finset (w295602 n ℚ)) (f : w295602 n ℚ → w196953 D μ₀ → ℂ), (∀ χ' ∈ s, w232148 D μ₀ Γ k χ' (f χ') ∧ w822690 D χ' χ) ∧
      F = ∑ χ' ∈ s, f χ' := by
    induction h using Submodule.span_induction with
    | mem F h => exact h.elim fun χ' u => ⟨{χ'}, fun _ => F, by simpa using u, by simp⟩
    | zero => exact ⟨∅, 0, by simp, by simp⟩
    | smul z F _ h =>
      obtain ⟨s, f, p, rfl⟩ := h
      exact ⟨s, fun χ => z • f χ, fun χ u => ⟨by simpa using w775171 (p χ u).1 (p χ u).1 z 0, (p χ u).2⟩, Finset.smul_sum⟩
    | add F F' _ _ h h' =>
      obtain ⟨s, f, p, rfl⟩ := h
      obtain ⟨s', f', p', rfl⟩ := h'
      refine ⟨s ∪ s', fun χ => (if χ ∈ s then f χ else 0) + if χ ∈ s' then f' χ else 0, fun χ u => ?_, by
        simp [Finset.sum_add_distrib]⟩
      by_cases v : χ ∈ s <;> by_cases v' : χ ∈ s' <;> simp only [v, v', if_true, if_false, add_zero, zero_add]
      · exact ⟨by simpa using w775171 (p χ v).1 (p' χ v').1 1 1, (p χ v).2⟩
      · exact p χ v
      · exact p' χ v'
      · exact ((Finset.mem_union.1 u).elim v v').elim
  have q : ∀ μ B, w012146 D μ₀ μ B → ((if ∀ B, w012146 D μ₀ μ B → ∑ χ ∈ s, f χ B = 0 then 0 else 1 : ℂ) = 0 ↔ ∑ χ ∈ s, f χ B = 0) :=
    fun μ B u => ⟨fun e => by_contra fun z => by rw [if_neg fun y => z (y B u)] at e; exact one_ne_zero e, fun e => if_pos fun B' u' => by
      obtain ⟨g, d, rfl⟩ := c.two μ B' B u' u
      rw [← Finset.sum_congr rfl fun χ v => (p χ v).1.wt μ B' u' g d, ← Finset.sum_mul]
      exact mul_eq_zero_of_left e _⟩
  exact ⟨_, ⟨k, s, f, fun χ u => ⟨(p χ u).1, fun χ' u' x v => ((p χ u).2 x v).trans ((p χ' u').2 x v).symm⟩, q⟩,
    fun μ B u => (q μ B u).trans (by rw [Finset.sum_apply])⟩
theorem w632472.v954721 (A : v724242 D μ₀ Γ) {W} (h : w810138.F.v556251 (v202846 D μ₀) (w175273.w382262 D μ₀ Γ) W) : w228282.v954721 (Eqv D Γ) W = W := by
  obtain ⟨T, t, rfl⟩ := h
  refine Subset.antisymm ?_ fun μ u => ⟨μ, u, 1, one_mem _, 0, zero_mem _, by
    rw [show (1 : w473129 n).1.map _ = _ from w533388, w611040, add_zero, one_mul, one_mulVec]⟩
  rintro _ ⟨μ, u, γ, v, s, w, rfl⟩
  have a : w323984 D μ₀ (w656176 ℝ γ) := A.1 γ v
  have m := c.w821175 μ u.1 s (w262235 w)
  have m' := w748455 a m
  rw [← mulVec_mulVec, show γ.1.map _ = _ from (w431701 γ).symm]
  refine ⟨m', fun F y => ?_⟩
  obtain ⟨k, σ, f, p, q⟩ := t y
  obtain ⟨B, z⟩ := c.ex _ m'
  have w617143 := w281198 (w302944 a.2.1) (w985350 a) m z
  have := (q μ _ (w281198 (w183159 (w262235 w)) (w356968 (w262235 w)) u.1 w617143)).1 (u.2 F y)
  refine (q _ B z).2 ?_
  obtain rfl | ⟨χ₁, o⟩ := σ.eq_empty_or_nonempty
  · rfl
  rw [Finset.sum_congr rfl (g := fun χ => w221971 (v508012 ℂ χ₁ ⬝ᵥ s) * f χ B) fun χ o' => by
    rw [(w326814 (w949758 (p χ o').1)).index s (w262235 w) _ ⟨_, w617143⟩, w822690.c ((p χ o').2 χ₁ o) w, w431701]
    exact congrArg _ ((p χ o').1.inv γ v _ B z), ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (w335586 _)
omit c in
theorem w130554 (h : ∀ s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ)), w221971 (v508012 ℂ χ ⬝ᵥ s) = w221971 (v508012 ℂ χ' ⬝ᵥ s)) : w822690 D χ χ' :=
  fun x w => by_contra fun ne => by
    have d : ((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ) ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne ne)
    have := h ((2 * (((χ ⬝ᵥ x : ℚ) : ℂ) - (χ' ⬝ᵥ x : ℚ)))⁻¹ • v508012 ℂ x) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, w, rfl⟩))
    rw [dotProduct_smul, dotProduct_smul, w762222, w762222, w221971, w221971, ← div_eq_one_iff_eq (exp_ne_zero _), ← exp_sub, ← mul_sub,
      ← smul_sub, smul_eq_mul, mul_inv, inv_mul_cancel_right₀ d, show 2 * Real.pi * I * 2⁻¹ = Real.pi * I by ring, exp_pi_mul_I] at this
    norm_num at this
theorem w632472.split {W : Set (w295602 n ℂ)} (w : W ⊆ v202846 D μ₀) (e : w228282.v954721 (Eqv D Γ) W = W) {σ : Finset (w295602 n ℚ)} {f : w295602 n ℚ → w196953 D μ₀ → ℂ}
    (p : ∀ χ ∈ σ, w232148 D μ₀ Γ k χ (f χ)) (y : w012146 D μ₀ μ B) (w583709 : ∑ χ ∈ σ, f χ B ≠ 0)
    (w462446 : ∀ μ ∈ W, ∀ B, w012146 D μ₀ μ B → ∑ χ ∈ σ, f χ B = 0) : ∃ Φ ∈ w175273.w382262 D μ₀ Γ, Φ μ ≠ 0 ∧ ∀ μ ∈ W, Φ μ = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : w295602 n ℚ → Multiplicative (w228282.w534672 ℂ (D.u : Set (w295602 n ℚ))) →* ℂ, ∀ χ s, ψ χ s = w221971 (v508012 ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => w221971 (v508012 ℂ χ ⬝ᵥ s.toAdd.1), by simp [w221971]⟩, fun s t => by simp [w232222]⟩, fun _ _ => rfl⟩
  have w942729 := fun φ : w295602 n ℚ → ℂ => Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ) φ
  rw [← w942729] at w583709
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero w583709
  obtain ⟨χ₁, -, rfl⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, a1, a2⟩ := c.w382262 (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = ψ χ₁, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, w130554 fun s u => (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by
      rw [(Finset.mem_filter.1 v).2, hψ]; rfl)⟩)
  refine ⟨Φ, a1, mt (a2 μ B y).1 (by rwa [Finset.sum_apply]), fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' (w u')
  rw [a2 μ' B' y', Finset.sum_apply]
  refine linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B') (funext fun s => ?_) _ o
  have := w462446 _ (e.le ⟨μ', u', 1, one_mem _, _, neg_mem s.toAdd.2, by
    rw [show (1 : w473129 n).1.map _ = _ from w533388, one_mul, v885041]⟩) _ (c.w665059 (w262235 s.toAdd.2) y')
  rw [← w942729] at this
  rw [Finset.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ v => ?_
  rw [← (Finset.mem_filter.1 v).2, mul_comm, hψ]
  exact ((p χ (Finset.mem_filter.1 v).1).index _ (w262235 s.toAdd.2) _ _ y').symm
theorem w632472.w465068 (A : v724242 D μ₀ Γ) (W) : w810138.F.v556251 (v202846 D μ₀) (w175273.w382262 D μ₀ Γ) W ↔
    w810138.F.v556251 (v202846 D μ₀) (w175273.w382262 D.v906890 μ₀ Γ) W ∧ w228282.v954721 (Eqv D Γ) W = W := by
  refine ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, c.v954721 A h⟩, fun ⟨h, e⟩ => v805736.w446365.w844588.2 ⟨(v805736.w446365.w844588.1 h).1, fun μ u z => ?_⟩⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩, fun _ _ x v => by
      rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, w583709, w462446⟩ := (v805736.w446365.w844588.1 h).2 μ u z
  obtain ⟨B, y⟩ := c.ex μ u
  exact c.split (k := k) (σ := σ) (f := f) (v805736.w446365.w844588.1 h).1 e (fun χ o => ⟨(p χ o).1.1, (p χ o).1.2, (p χ o).1.3, (p χ o).1.4, (p χ o).1.5⟩) y
    (mt (q μ B y).2 w583709) fun μ v B y => (q μ B y).1 (w462446 μ v)
end w175273.v071449
