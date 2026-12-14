import P.M84990
import P.M57893
import P.M48218
import P.M88500
import P.M73508

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.v071449
open Matrix Complex w581521 w581521.L w175273.S Set Filter Topology
open w228282 (w221971 v708981)
variable {n : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {a b : w427199 n ℝ} {s : w295602 n ℂ} {B B' B₀ : w196953 D μ₀} {g : w427199 (w293545 D μ₀) ℂ}
  {k k' k₀ : ℕ} {χ χ' χ₀ : w295602 n ℚ} {f f' E : w196953 D μ₀ → ℂ} {Γ : Subgroup (w473129 n)} {p p' : ℤ}

theorem w063885 {ι : Type} {x x' z z' : ι → ℂ} {X X' Z Z' : ℕ → ℂ} (hx : ∀ j, HasSum (fun i => x i ^ (j + 1)) (X j))
    (hx' : ∀ j, HasSum (fun i => x' i ^ (j + 1)) (X' j)) (hz : ∀ j, HasSum (fun i => z i ^ (j + 1)) (Z j))
    (hz' : ∀ j, HasSum (fun i => z' i ^ (j + 1)) (Z' j)) {i i' : ι} (h : ∀ t t', ‖z' t' * x t‖ < ‖x' i' * z i‖) :
    ∃ j, X' j * Z j - Z' j * X j ≠ 0 := by_contra fun c => by
  refine norm_pos_iff.1 ((norm_nonneg _).trans_lt (h i i')) (w277985 (z := fun t : ι × ι => x' t.1 * z t.2) (z' := fun t : ι × ι => z' t.1 * x t.2)
    (by simpa only [zero_add, pow_one] using (hx' 0).summable.norm.mul_norm (hz 0).summable.norm)
    (by simpa only [zero_add, pow_one] using (hz' 0).summable.norm.mul_norm (hx 0).summable.norm) (fun j => ?_) (i', i) fun t => h _ _)
  simp only [mul_pow]
  rw [← tsum_mul_tsum_of_summable_norm (hx' j).summable.norm (hz j).summable.norm, ← tsum_mul_tsum_of_summable_norm
    (hz' j).summable.norm (hx j).summable.norm, (hx j).tsum_eq, (hx' j).tsum_eq, (hz j).tsum_eq, (hz' j).tsum_eq]
  exact sub_eq_zero.1 (not_not.1 fun w => c ⟨j, w⟩)
theorem w648853 {x e : ℂ} {C t : ℝ} {P r : ℕ} (C0 : 0 ≤ C) (e0 : e ≠ 0) (u : ‖x‖ ≤ C * ‖e‖ ^ (-P : ℤ)) (v : ‖e‖ ≤ t) :
    ‖x * e ^ (P + r)‖ ≤ C * t ^ r := by
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at u
  rw [norm_mul, norm_pow, pow_add, ← mul_assoc]
  gcongr
theorem w667671 {ι : Type} {e e' x z' : ι → ℂ} {x' z : ℂ} {i i' : ι} {C C' : ℝ} {P : ℕ} (c : 0 ≤ C) (c' : 0 ≤ C') (n : ∀ t, e t ≠ 0)
    (n' : ∀ t, e' t ≠ 0) (m : ∀ t, ‖e t‖ ≤ ‖e i‖) (b : ∀ t, ‖x t‖ ≤ C * ‖e t‖ ^ (-P : ℤ)) (b' : ∀ t, ‖z' t‖ ≤ C' * ‖e' t‖ ^ (-P : ℤ))
    (h : ∀ t, ‖e' i'‖ / 2 ≤ ‖e' t‖ → z' t = 0) (x0 : x' ≠ 0) (z0 : z ≠ 0) : ∀ᶠ r in atTop, ∀ t t',
      ‖z' t' * e' t' ^ (P + r) * (x t * e t ^ (P + r))‖ < ‖x' * e' i' ^ (P + r) * (z * e i ^ (P + r))‖ := by
  have e₁ := n i
  have e₂ := n' i'
  refine (((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul (C' * C)).eventually_lt_const
    ((mul_zero _).trans_lt (show 0 < ‖x'‖ * ‖z‖ * (‖e' i'‖ * ‖e i‖) ^ P by positivity))).mono fun r u t t' => lt_of_le_of_lt
      (b := C' * (‖e' i'‖ / 2) ^ r * (C * ‖e i‖ ^ r)) ?_ ?_
  · rw [norm_mul]
    refine mul_le_mul ?_ (w648853 c (n t) (b t) (m t)) (norm_nonneg _) (by positivity)
    rcases le_total (‖e' i'‖ / 2) ‖e' t'‖ with w | w
    · rw [h _ w, zero_mul, norm_zero]; positivity
    · exact w648853 c' (n' t') (b' t') w
  · simp only [norm_mul, norm_pow]
    exact (le_of_eq (by ring)).trans_lt ((mul_lt_mul_of_pos_right u (show 0 < (‖e' i'‖ * ‖e i‖) ^ r by positivity)).trans_eq (by ring))
def v010796 (B₀ B : w196953 D μ₀) (a : w427199 n ℝ) (s : w295602 n ℂ) (g : w427199 (w293545 D μ₀) ℂ) : Prop :=
  w323984 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ g.det ≠ 0 ∧ B = w894435 (v481252 (v885041 D s) (v481252 (v708981 a) B₀)) g
def w558391 (B₀ : w196953 D μ₀) (k : ℕ) (χ : w295602 n ℚ) (f : w196953 D μ₀ → ℂ) : Prop :=
  w380327 D μ₀ k χ f ∧ ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a → ‖f (v481252 (v708981 a) B₀)‖ ≤ C * v115716 a ^ N
def w534867 (f : w196953 D μ₀ → ℂ) : Prop := ∀ B ∈ v869863 D μ₀, f B ≠ 0
structure v870906 (B₀ : w196953 D μ₀) (k₀ : ℕ) (χ₀ : w295602 n ℚ) (E : w196953 D μ₀ → ℂ) : Prop extends w632472 D μ₀ where
  fr : B₀ ∈ v869863 D μ₀
  loc : ∃ (Ω : Set (w295602 (w293545 D μ₀) ℂ)) (fb : _ → w196953 D μ₀) (w : w196953 D μ₀ → _) (d : w196953 D μ₀ → w427199 _ ℂ), IsOpen Ω ∧ (∀ x, AnalyticAt ℂ fb x) ∧
    MapsTo fb Ω (v869863 D μ₀) ∧ (∀ B ∈ v869863 D μ₀, AnalyticAt ℂ w B ∧ AnalyticAt ℂ (fun B => (d B).det) B ∧ w B ∈ Ω ∧ (d B).det ≠ 0 ∧
      B = w894435 (fb (w B)) (d B)) ∧ ∀ x ∈ Ω, ∃ R : ℝ, ∀ᶠ y in 𝓝 x, ∃ a s g, v010796 B₀ (fb y) a s g ∧ ‖s‖ ≤ R ∧ ‖g.det⁻¹‖ ≤ R
  sec : w380327 D μ₀ k₀ χ₀ E
  ne : w534867 E
  dec : ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a → ∃ s ∈ G D ℝ 2, v115716 (a * v885041 D s) * ‖E (v481252 (v708981 a) B₀)‖ ^ (N + 1) ≤ C ∧
    v115716 (a * v885041 D s)⁻¹ * ‖E (v481252 (v708981 a) B₀)‖ ^ (N + 1) ≤ C
  sep : ∀ μ μ' B B', w012146 D μ₀ μ B → w012146 D μ₀ μ' B' → (∀ s ∈ G D ℂ 2, μ ≠ v885041 D s *ᵥ μ') → ∃ f, w558391 B₀ 0 0 f ∧ f B ≠ f B'
  ind : ∀ χ, ∃ (m : ℕ) (f f' : _), w558391 B₀ 0 (χ + m • χ₀) f ∧ w558391 B₀ 0 (m • χ₀) f' ∧ w534867 f ∧ w534867 f'
def w156585 (D : w194980 n) (Γ : Subgroup (w473129 n)) (𝒳 : Set (w295602 n ℚ)) : Subgroup Γ where
  carrier := {γ | ∃ s ∈ G D ℝ 2, w656176 ℝ γ.1 = v885041 D s ∧ ∀ χ ∈ 𝒳, w221971 (v508012 ℂ χ ⬝ᵥ v337716 s) = 1}
  one_mem' := ⟨0, zero_mem _, w533388.trans w603365.symm, fun _ _ => by simp [w221971, v337716, dotProduct]⟩
  mul_mem' := fun ⟨s, u, e, v⟩ ⟨s', u', e', v'⟩ => ⟨s + s', add_mem u u', (w283727 _ _).trans (by rw [e, e', w222806 u u']), fun χ w => by
    rw [show v337716 (s + s') = v337716 s + v337716 s' from funext fun _ => ofReal_add _ _, dotProduct_add, w232222, v χ w, v' χ w, one_mul]⟩
  inv_mem' := fun {γ} ⟨s, u, e, v⟩ => ⟨-s, neg_mem u, left_inv_eq_right_inv (w619373 γ.1).2 (by rw [e, w469098 u]), fun χ w => by
    rw [show v337716 (-s) = -v337716 s from funext fun _ => ofReal_neg _, dotProduct_neg, w221971, mul_neg, exp_neg, ← w221971, v χ w, inv_one]⟩
theorem w115535 (m : ℤ) : w221971 m = 1 := by rw [w221971, mul_comm, exp_int_mul_two_pi_mul_I]
theorem w419503 : Continuous (v115716 : w427199 n ℝ → ℝ) := by unfold v115716; fun_prop
theorem w246740 {R : Type} [RCLike R] : Continuous (v885041 D : w295602 n R → _) := by unfold v885041 ad; fun_prop
theorem w931134 {X : Type} [NormedAddCommGroup X] [ProperSpace X] {φ : X → ℝ} (h : Continuous φ) (R : ℝ) :
    ∃ C, 0 < C ∧ ∀ x, ‖x‖ ≤ R → φ x ≤ C :=
  let ⟨C, u⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn h.continuousOn
  ⟨|C| + 1, by positivity, fun x v => by linarith [le_abs_self C, (le_abs_self _).trans (u x (mem_closedBall_zero_iff.2 v))]⟩
theorem w632472.w502884 (c : w632472 D μ₀) (A : v724242 D μ₀ Γ) : ∃ M : ℕ, 0 < M ∧ ∀ z : w295602 n ℤ, w729349 (w684624 z) ∈ G D ℝ 2 →
    ∃ γ ∈ Γ, w656176 ℝ γ = v885041 D ((M : ℝ) • w729349 (w684624 z)) := by
  obtain ⟨T, t, h⟩ := A.2
  refine (w546767 Γ t).imp fun M q => ⟨q.1, fun z u => ?_⟩
  have e : (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ z) = ad D.L ℝ (w729349 (w684624 z)) := by
    ext; simp [ad, w729349, w684624, Matrix.sum_apply, -zsmul_eq_mul]
  have z0 : ad D.L ℤ z * ad D.L ℤ z = 0 := map_injective Int.cast_injective
    (show (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ by rw [map_mul, e, w584623 u u, map_zero])
  let ν : w473129 n := ⟨1 + ad D.L ℤ z, 1 - ad D.L ℤ z, by simp [mul_sub, add_mul, z0], by simp [sub_mul, mul_add, z0]⟩
  have r : ∀ j : ℕ, w656176 ℝ (ν ^ j) = v885041 D ((j : ℝ) • w729349 (w684624 z)) := fun j => by
    induction j with
    | zero => rw [pow_zero, w533388, Nat.cast_zero, zero_smul, w603365]
    | succ j ih =>
      rw [pow_succ, w283727, ih, Nat.cast_succ, add_smul, one_smul, ← w222806 (Submodule.smul_mem _ _ u) u]
      exact congrArg _ (show (Int.castRingHom ℝ).mapMatrix (1 + _) = _ by rw [map_add, map_one, e, v885041])
  exact ⟨_, q.2 ν fun j => h _ (show w323984 D μ₀ (w656176 ℝ _) from r j ▸ c.v905798 (Submodule.smul_mem _ _ u)), r M⟩
theorem w632472.w692588 (c : w632472 D μ₀) (A : v724242 D μ₀ Γ) {𝒳 : Set (w295602 n ℚ)} (h : 𝒳.Finite) : ∃ C : ℝ, ∀ s ∈ G D ℝ 2,
    ∃ γ ∈ w156585 D Γ 𝒳, ∃ r ∈ G D ℝ 2, w656176 ℝ γ.1 = v885041 D s * v885041 D r ∧ v115716 (v885041 D r) ≤ C := by
  have := h.fintype
  obtain ⟨M, M0, q⟩ := c.w502884 A
  obtain ⟨F, w042989, ρ, e⟩ := w810138.w047994.w004446 fun p : (Fin n ⊕ 𝒳) × Fin n => p.1.elim (fun i j => w260135 D ℚ i j) (fun χ => χ.1 ᵥ* w260135 D ℚ) p.2
  obtain ⟨C, -, w⟩ := w931134 (w419503.comp ((w246740 (D := D)).comp
    ((continuous_const (y := w260135 D ℝ)).matrix_mulVec continuous_id))) (M * F)
  refine ⟨C, fun s u => ?_⟩
  have p : (0 : ℝ) < M * F := by positivity
  obtain ⟨t, t1⟩ : ∃ t : w295602 n ℤ, ‖((M * F : ℝ) • w729349 (w684624 t)) - s‖ ≤ M * F := ⟨fun j => ⌊s j / (M * F)⌋, (pi_norm_le_iff_of_nonneg p.le).2 fun j => by
    have a1 := (le_div_iff₀ p).1 (Int.floor_le (s j / (M * F)))
    have a2 := (div_lt_iff₀ p).1 (Int.lt_floor_add_one (s j / (M * F)))
    simp only [Pi.sub_apply, Pi.smul_apply, w729349, w684624, Rat.cast_intCast, smul_eq_mul, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith⟩
  have e1 : w684624 (fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℚ) • w260135 D ℚ *ᵥ w684624 t := funext fun i => by
    simp [w684624, ← e, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have e2 : w729349 (w684624 fun i => ∑ j, ρ (.inl i, j) * t j) = (F : ℝ) • w260135 D ℝ *ᵥ w729349 (w684624 t) := by
    rw [e1, ← w304791 (R := ℝ)]; exact funext fun i => by simp [w729349, show w246276 ℝ (w260135 D ℚ) *ᵥ w729349 (w684624 t) = _ from w358567 _ _]
  have m := e2.symm ▸ (G D ℝ 2).smul_mem F (w066881 (w729349 (w684624 t)))
  obtain ⟨γ, g1, g2⟩ := q _ m
  refine ⟨⟨γ, g1⟩, ⟨_, Submodule.smul_mem _ _ m, g2, fun χ v => Eq.trans (congrArg w221971 ?_) (w115535 (M * ∑ j, ρ (.inr ⟨χ, v⟩, j) * t j))⟩,
    _, w066881 _, by rw [g2, w222806 u (w066881 _), id, mulVec_sub, (w730162 u).2.2, add_sub_cancel, e2, smul_smul, mulVec_smul], w _ t1⟩
  rw [(fun y => funext fun i => by simp [v337716, w729349, v508012] : ∀ y, v337716 ((M : ℝ) • w729349 y) = (M : ℂ) • v508012 ℂ y), dotProduct_smul, w762222, e1,
    dotProduct_smul, dotProduct_mulVec, ← Rat.cast_intCast]
  simp [← e, dotProduct, w684624, Finset.mul_sum, mul_assoc]

def v401834 {Λ : Subgroup Γ} (q : Γ ⧸ Λ) (B : w196953 D μ₀) : w196953 D μ₀ := v481252 (v708981 (w656176 ℝ q.out.1)) B
def v601406 (Λ : Subgroup Γ) (f : w196953 D μ₀ → ℂ) : Prop := ∀ γ ∈ Λ, ∀ B ∈ v869863 D μ₀, f (v481252 (v708981 (w656176 ℝ γ.1)) B) = f B
def w488775 (E : w196953 D μ₀ → ℂ) (B : w196953 D μ₀) (p : ℤ) (f : w196953 D μ₀ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, w323984 D μ₀ a → ‖f (v481252 (v708981 a) B)‖ ≤ C * ‖E (v481252 (v708981 a) B)‖ ^ p
def w943200 (E : w196953 D μ₀ → ℂ) (B : w196953 D μ₀) (Λ : Subgroup Γ) (c : ℕ) : Prop := ∃ u : Γ ⧸ Λ → ℝ, Summable u ∧
  ∀ a, w323984 D μ₀ a → ∀ γ : Γ, (‖E (v481252 (v708981 a) B)‖ * ‖E (v481252 (v708981 (a * w656176 ℝ γ.1)) B)‖) ^ c ≤ u γ
def w938601 (E : w196953 D μ₀ → ℂ) (B₀ : w196953 D μ₀) (Λ : Subgroup Γ) (p : ℤ) (k : ℕ) (χ : w295602 n ℚ) : Submodule ℂ (w196953 D μ₀ → ℂ) :=
  Submodule.span ℂ {f | ∃ χ', w380327 D μ₀ k χ' f ∧ w822690 D χ' χ ∧ v601406 Λ f ∧ w488775 E B₀ p f}
variable {Λ : Subgroup Γ} {c : ℕ} {𝒳 : Set (w295602 n ℚ)}
theorem w380327.v308409 (h : w380327 D μ₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) : v601406 (w156585 D Γ 𝒳) f := fun γ ⟨s, v, e, w⟩ B m => by
  have : w221971 (v508012 ℂ χ ⬝ᵥ v337716 s) = 1 := by
    clear h
    induction u using AddSubmonoid.closure_induction with
    | mem χ u => exact w χ u
    | zero => simp [w221971, v508012, dotProduct]
    | add χ χ' _ _ u u' => rw [w072040, add_dotProduct, w232222, u, u', one_mul]
  rw [e, w837064, h.index _ (w147126 v) B m, this, one_mul]
theorem v601406.v401834 (A : v724242 D μ₀ Γ) (h : v601406 Λ f) (m : B ∈ v869863 D μ₀) (γ : Γ) : f (v401834 (γ : Γ ⧸ Λ) B) = f (v481252 (v708981 (w656176 ℝ γ.1)) B) := by
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul Λ γ
  rw [v071449.v401834, e, Subgroup.coe_mul, w283727, w024719, ← w873907, h _ l.2 _ (w478022 (A.1 _ γ.2) m)]
variable (K : v870906 B₀ k₀ χ₀ E)
include K
theorem v870906.v122109 : w323984 D μ₀ 1 := w603365 (D := D) (R := ℝ) ▸ K.v905798 (zero_mem _)
theorem v870906.v585129 (h : B ∈ v869863 D μ₀) : ∃ a s g, v010796 B₀ B a s g := by
  obtain ⟨Ω, fb, w, d, -, -, -, l, l'⟩ := K.loc
  obtain ⟨-, -, u, v, e⟩ := l B h
  obtain ⟨R, r⟩ := l' _ u
  obtain ⟨a, s, g, ⟨p1, p2, w042049, w182631⟩, -⟩ := r.self_of_nhds
  exact ⟨a, s, g * d B, p1, p2, by rw [det_mul]; exact mul_ne_zero w042049 v, e.trans (by rw [w182631]; exact Matrix.mul_assoc _ g _)⟩
theorem v870906.val (h : v010796 B₀ B a s g) (q : w380327 D μ₀ k χ f) (u : w323984 D μ₀ b) :
    ‖f (v481252 (v708981 b) B)‖ = ‖w221971 (v508012 ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k * ‖f (v481252 (v708981 (a * b)) B₀)‖ := by
  obtain ⟨p1, p2, w042049, rfl⟩ := h
  obtain ⟨μ, m⟩ := w478022 (K.grp a b p1 u).1 K.fr
  have := q.wt _ ⟨_, K.w665059 p2 m⟩ g w042049
  rw [q.index s p2 _ ⟨μ, m⟩] at this
  rw [w814182, w873907, ← w694766 u p2, ← w873907, w873907 (v708981 a), ← w024719, ← norm_pow, ← norm_mul, ← norm_mul, mul_right_comm, ← this,
    mul_assoc, ← mul_pow, mul_inv_cancel₀ w042049, one_pow, mul_one]
theorem v870906.f670928 (m : B ∈ v869863 D μ₀) (u : w323984 D μ₀ a) : 0 < ‖E (v481252 (v708981 a) B)‖ := norm_pos_iff.2 (K.ne _ (w478022 u m))
theorem v870906.v159054 (m : B ∈ v869863 D μ₀) : ∃ a, w323984 D μ₀ a ∧ ∀ k χ, ∃ κ : ℝ, 0 < κ ∧ ∀ f, w380327 D μ₀ k χ f → ∀ b, w323984 D μ₀ b →
    ‖f (v481252 (v708981 b) B)‖ = κ * ‖f (v481252 (v708981 (a * b)) B₀)‖ :=
  let ⟨a, _, _, h⟩ := K.v585129 m
  ⟨a, h.1, fun _ _ => ⟨_, mul_pos (norm_pos_iff.2 (w335586 _)) (pow_pos (norm_pos_iff.2 (inv_ne_zero h.2.2.1)) _), fun _ q _ => K.val h q⟩⟩
theorem v870906.mono (h : w488775 E B₀ p f) (u : p' ≤ p) : w488775 E B₀ p' f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨C', C0, h⟩ := h
  obtain ⟨m, rfl⟩ := Int.le.dest u
  refine ⟨C' * max 1 C ^ m, by positivity, fun a v => (h a v).trans ?_⟩
  obtain ⟨s, -, q, -⟩ := d a v
  have e := K.f670928 K.fr v
  have : ‖E (v481252 (v708981 a) B₀)‖ ≤ max 1 C := (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right
    (((le_self_pow₀ w N.succ_ne_zero).trans (le_mul_of_one_le_left (by positivity) (w415075 _))).trans q)
  rw [zpow_add₀ e.ne', zpow_natCast, mul_comm (_ ^ p'), mul_assoc]
  gcongr
theorem v870906.w236842 (h : w558391 B₀ k χ f) : ∀ᶠ m : ℕ in atTop, w488775 E B₀ (-m) f := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨q, C', N', h⟩ := h
  refine (eventually_ge_atTop ((N + 1) * N')).mono fun m u => K.mono (p := -((N + 1) * N' : ℕ)) ⟨|C'| * |C| ^ N', by positivity,
    fun a v => ?_⟩ (by omega)
  obtain ⟨s, w, r, -⟩ := d a v
  have e := K.f670928 K.fr v
  have := h _ (K.grp _ _ v (K.v905798 w)).1
  rw [w024719, ← w873907, w837064, q.index _ (w147126 w) _ (w478022 v K.fr), norm_mul, w149672,
    show (v508012 ℂ χ ⬝ᵥ v337716 s).im = 0 by simp [dotProduct, v508012, v337716]] at this
  have z := w415075 (a * v885041 D s)
  rw [_root_.zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), pow_mul]
  refine (mul_le_mul_of_nonneg_right ((le_of_eq (by simp)).trans (this.trans (mul_le_mul_of_nonneg_right (le_abs_self C')
    (by positivity)))) (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (r.trans (le_abs_self C)) _) (abs_nonneg _)
theorem v870906.w942729 (A : v724242 D μ₀ Γ) (h : 𝒳.Finite) : ∃ c, ∀ B ∈ v869863 D μ₀, w943200 E B (w156585 D Γ 𝒳) c := by
  obtain ⟨C, N, d⟩ := K.dec
  obtain ⟨R, r⟩ := K.w692588 A h
  obtain ⟨m, hm⟩ := v805736.w418758.w766719 (fun (γ : Γ) (p : Fin n × Fin n) => γ.1.1 p.1 p.2)
    (fun _ _ e => Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))) (fun γ => v115716 (w656176 ℝ γ.1)) 1 1
    (fun γ => w415075 _) fun γ p => by simpa using w678616 (w656176 ℝ γ.1) p.1 p.2
  refine ⟨(N + 1) * m, fun B u => ?_⟩
  obtain ⟨a₁, a1, t⟩ := K.v159054 u
  obtain ⟨κ, w269957, t⟩ := t k₀ χ₀
  refine ⟨_, (hm.hasSum.tsum_fiberwise (QuotientGroup.mk (s := w156585 D Γ 𝒳))).summable.mul_left (((κ * κ) ^ (N + 1) * (C * C * R)) ^ m),
    fun a v γ => ?_⟩
  have v1 := (K.grp _ _ a1 v).1
  have v' := (K.grp _ _ v (A.1 _ γ.2)).1
  have v2 := (K.grp _ _ a1 v').1
  obtain ⟨s, w, -, q⟩ := d _ v1
  obtain ⟨s', w', q', -⟩ := d _ v2
  obtain ⟨l, l1, ρ, w079641, w166225, w285968⟩ := r _ (add_mem (neg_mem w) w')
  have cm : v885041 D s * w656176 ℝ γ.1 = w656176 ℝ γ.1 * v885041 D s := by
    rw [v885041, mul_add, add_mul, (A.1 _ γ.2).2.1, (A.1 _ γ.2).2.2.1 s w, mul_one, one_mul]
  have e : w656176 ℝ (γ * l).1 = (a₁ * a * v885041 D s)⁻¹ * (a₁ * (a * w656176 ℝ γ.1) * v885041 D s') * v885041 D ρ := by
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left (a₁ * a * v885041 D s) (w656176 ℝ (γ * l).1) (K.grp _ _ v1 (K.v905798 w)).1.1.isUnit,
      Subgroup.coe_mul, w283727, w166225, ← w222806 (neg_mem w) w', mul_assoc (a₁ * a), ← mul_assoc (v885041 D s), cm]
    simp only [mul_assoc, ← mul_assoc (v885041 D s), w469098 w, one_mul]
  have z := fun a : w427199 n ℝ => zero_le_one.trans (w415075 a)
  have e1 := e ▸ (w977174 _ _).trans (mul_le_mul (w977174 _ _) w285968 (z _) (mul_nonneg (z _) (z _)))
  have w669257 := (z _).trans w285968
  have C0 := le_trans (mul_nonneg (z _) (by positivity)) q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((hm.subtype _).le_tsum ⟨γ * l, QuotientGroup.mk_mul_of_mem γ l1⟩ fun _ _ =>
    pow_nonneg (inv_nonneg.2 (z _)) _) (by positivity))
  rw [pow_mul, Function.comp_apply, ← mul_pow, t E K.sec _ v, t E K.sec _ v', mul_mul_mul_comm, mul_pow, mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) m
  rw [← div_eq_mul_inv, le_div_iff₀ (one_pos.trans_le (w415075 _)), mul_pow]
  exact (mul_le_mul_of_nonneg_left e1 (by positivity)).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul q q' (mul_nonneg (z _) (by positivity)) C0) w669257))
theorem v870906.w076587 (A : v724242 D μ₀ Γ) (S : w943200 E B₀ Λ c) (q : w380327 D μ₀ k χ f) (i : v601406 Λ f) (h : w488775 E B₀ (2 * c) f) :
    w232148 D μ₀ Γ k χ (fun B => ∑' q : Γ ⧸ Λ, f (v401834 q B)) ∧ ∀ B ∈ v869863 D μ₀, Summable fun q : Γ ⧸ Λ => f (v401834 q B) := by
  obtain ⟨u, hu, S⟩ := S
  have o : ∀ q : Γ ⧸ Λ, w323984 D μ₀ (w656176 ℝ q.out.1) := fun q => A.1 _ q.out.2
  replace S : ∀ a, w323984 D μ₀ a → ∀ q : Γ ⧸ Λ, (‖E (v481252 (v708981 a) B₀)‖ * ‖E (v481252 (v708981 (a * w656176 ℝ q.out.1)) B₀)‖) ^ c ≤ u q :=
    fun a v q => by simpa only [QuotientGroup.out_eq'] using S a v q.out
  obtain ⟨C, C0, h1⟩ := K.mono h (p' := c) (by omega)
  have w353001 : ∀ {B a s g} {κ r : ℝ}, v010796 B₀ B a s g → ‖w221971 (v508012 ℂ χ ⬝ᵥ s)‖ * ‖g.det⁻¹‖ ^ k ≤ κ → 0 < r → r ≤ ‖E (v481252 (v708981 a) B₀)‖ →
      ∀ q : Γ ⧸ Λ, ‖f (v401834 q B)‖ ≤ κ * (C * (u q / r ^ c)) := fun {B a s g κ r} P v w575353 w t => by
    rw [v401834, K.val P q (o t)]
    refine mul_le_mul v ((h1 _ (K.grp _ _ P.1 (o t)).1).trans (mul_le_mul_of_nonneg_left ?_ C0)) (norm_nonneg _) (le_trans (by positivity) v)
    rw [zpow_natCast, le_div_iff₀' (by positivity), ← mul_pow]
    exact le_trans (by gcongr) (S a P.1 t)
  have w592866 : ∀ κ r : ℝ, Summable fun q => κ * (C * (u q / r ^ c)) := fun κ r => ((hu.div_const _).mul_left _).mul_left _
  have wt : ∀ B ∈ v869863 D μ₀, ∀ g : w427199 _ ℂ, g.det ≠ 0 → (∑' t : Γ ⧸ Λ, f (v401834 t (w894435 B g))) * g.det ^ k = ∑' t : Γ ⧸ Λ, f (v401834 t B) :=
    fun B m g d => tsum_mul_right.symm.trans (tsum_congr fun t => by rw [v401834, w814182, q.wt _ (w478022 (o t) m) g d, v401834])
  have F : w380327 D μ₀ k χ fun B => ∑' q : Γ ⧸ Λ, f (v401834 q B) := ⟨?_, wt, fun s v B m => (tsum_congr fun t => by
    rw [v401834, w873907, ← w694766 (o t) v, ← w873907, q.index s v _ (w478022 (o t) m), v401834]).trans tsum_mul_left⟩
  · have w136914 : ∀ δ : Γ, ∀ B ∈ v869863 D μ₀, ∑' t : Γ ⧸ Λ, f (v401834 t (v481252 (v708981 (w656176 ℝ δ.1)) B)) = ∑' t : Γ ⧸ Λ, f (v401834 t B) := fun δ B m =>
      (tsum_congr fun t => by
        rw [MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, i.v401834 A m, smul_eq_mul, Subgroup.coe_mul, w283727, w024719, ← w873907, v401834]
        ).trans ((MulAction.toPerm δ).tsum_eq fun t : Γ ⧸ Λ => f (v401834 t B))
    refine ⟨⟨F.holo, fun μ B m => wt B ⟨μ, m⟩, fun γ v μ B m => by rw [← w136914 ⟨γ, v⟩ B ⟨μ, m⟩, w431701]; rfl,
      fun s v μ B m => F.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun B m => ?_⟩
    · obtain ⟨a₁, a1, t⟩ := K.v159054 ⟨μ, m⟩
      obtain ⟨κ, w269957, t⟩ := t k χ
      obtain ⟨C', C1, h2⟩ := h
      obtain ⟨Z, -, z⟩ := K.mono (f := E) (p := 1) (p' := 0) ⟨1, zero_le_one, fun _ _ => by simp⟩ zero_le_one
      refine ⟨κ * ∑' t, C' * (2 ^ c * u t), fun b v => (t _ F b v).trans_le (mul_le_mul_of_nonneg_left ?_ w269957.le)⟩
      have v := (K.grp _ _ a1 v).1
      generalize a₁ * b = a at v
      have v' := fun γ : Γ => (K.grp _ _ v (A.1 _ γ.2)).1
      have w128421 : BddAbove (range fun γ : Γ => ‖E (v481252 (v708981 (a * w656176 ℝ γ.1)) B₀)‖) := ⟨Z, forall_mem_range.2 fun γ => by simpa using z _ (v' γ)⟩
      obtain ⟨δ, hδ⟩ := exists_lt_of_lt_ciSup (half_lt_self ((K.f670928 K.fr (v' 1)).trans_le (le_ciSup w128421 1)))
      rw [← w136914 δ _ (w478022 v K.fr)]
      refine tsum_of_norm_bounded ((hu.mul_left _).mul_left _).hasSum fun t => ?_
      have := le_ciSup w128421 (δ * t.out)
      rw [Subgroup.coe_mul, w283727, ← mul_assoc] at this
      rw [v401834, w873907 (v708981 a), ← w024719, w873907, ← w024719]
      refine (h2 _ (K.grp _ _ (v' δ) (o t)).1).trans (mul_le_mul_of_nonneg_left (le_trans ?_
        (mul_le_mul_of_nonneg_left (S _ (v' δ) t) (by positivity))) C1)
      rw [_root_.zpow_mul, zpow_natCast, ← mul_pow, zpow_two, ← mul_assoc]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) c
    · obtain ⟨a, s, g, P⟩ := K.v585129 m
      exact (w592866 _ _).of_norm_bounded (w353001 P le_rfl (K.f670928 K.fr P.1) le_rfl)
  obtain ⟨Ω, fb, w, d, op, w975834, mp, l, l'⟩ := K.loc
  have w464246 : ∀ x ∈ Ω, AnalyticAt ℂ (fun y => ∑' t : Γ ⧸ Λ, f (v401834 t (fb y))) x := fun x m => by
    obtain ⟨R, r⟩ := l' x m
    have b : ∀ χ k, ∃ κ : ℝ, 0 < κ ∧ ∀ (s : w295602 n ℂ) (δ : ℂ), ‖s‖ ≤ R → ‖δ‖ ≤ R → ‖w221971 (v508012 ℂ χ ⬝ᵥ s)‖ * ‖δ‖ ^ k ≤ κ := fun χ k =>
      (w931134 (φ := fun p : w295602 n ℂ × ℂ => ‖w221971 (v508012 ℂ χ ⬝ᵥ p.1)‖ * ‖p.2‖ ^ k) (by unfold w221971 dotProduct; fun_prop) R).imp fun κ v =>
        ⟨v.1, fun s δ a b => v.2 (s, δ) (max_le a b)⟩
    obtain ⟨κ, -, w747348⟩ := b χ k
    obtain ⟨w568087, w269957, w583709⟩ := b χ₀ k₀
    have e0 := norm_pos_iff.2 (K.ne _ (mp m))
    have ev := ((K.sec.holo.continuousOn.comp (fun y _ => (w975834 y).continuousAt.continuousWithinAt) mp).continuousAt
      (op.mem_nhds m)).norm.eventually_const_lt (half_lt_self e0)
    refine w174642.w247140.w575620 (fun t => ((q.holo.comp (fun y _ => ((w439844 _ _).comp (w975834 y)).analyticWithinAt) fun y v =>
      w478022 (o t) (mp v)).differentiableOn.mono fun y v => v.1)) (inter_mem (op.mem_nhds m) (r.and ev)) (w592866 κ (‖E (fb x)‖ / 2 / w568087))
      fun t y ⟨_, ⟨a, s, g, P, p1, p2⟩, v⟩ => w353001 P (w747348 _ _ p1 p2) (by positivity) ?_ t
    have := K.val P K.sec K.v122109
    rw [w178345, w129485, mul_one] at this
    exact (div_le_iff₀' w269957).2 (v.le.trans (this.trans_le (mul_le_mul_of_nonneg_right (w583709 _ _ p1 p2) (norm_nonneg _))))
  refine AnalyticOn.congr (f := fun B => (∑' t : Γ ⧸ Λ, f (v401834 t (fb (w B)))) / (d B).det ^ k) (fun B m => ?_) fun B m => ?_
  · obtain ⟨l1, w079641, w166225, w285968, -⟩ := l B m
    exact (((w464246 _ w166225).comp l1).div (w079641.pow k) (pow_ne_zero _ w285968)).analyticWithinAt
  · obtain ⟨-, -, w166225, w285968, w924829⟩ := l B m
    exact eq_div_of_mul_eq (pow_ne_zero _ w285968) (by rw [← wt _ (mp w166225) _ w285968, ← w924829])
theorem v870906.w488423 (A : v724242 D μ₀ Γ) (S : w943200 E B₀ Λ c) (h : f ∈ w938601 E B₀ Λ (2 * c) k χ) :
    ∃ F ∈ v141761 D μ₀ Γ k χ, ∀ B ∈ v869863 D μ₀, HasSum (fun q : Γ ⧸ Λ => f (v401834 q B)) (F B) := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨χ', q, a, i, b⟩ := h
    exact ⟨_, Submodule.subset_span ⟨χ', (K.w076587 A S q i b).1, a⟩, fun B m => ((K.w076587 A S q i b).2 B m).hasSum⟩
  | zero => exact ⟨0, zero_mem _, fun _ _ => hasSum_zero⟩
  | add f f' _ _ h h' =>
    obtain ⟨F, u, v⟩ := h
    obtain ⟨F', u', v'⟩ := h'
    exact ⟨_, add_mem u u', fun B m => (v B m).add (v' B m)⟩
  | smul z f _ h =>
    obtain ⟨F, u, v⟩ := h
    exact ⟨_, Submodule.smul_mem _ z u, fun B m => (v B m).mul_left z⟩
theorem v870906.w596803 (h : f ∈ w938601 E B₀ Λ p k χ) (h' : f' ∈ w938601 E B₀ Λ p' k' χ') : f * f' ∈ w938601 E B₀ Λ (p + p') (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a, i, C, C0, b⟩, f', ⟨ψ', q', a', i', C', C1, b'⟩, rfl⟩
  refine ⟨_, q.mul q', fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v],
    fun γ v B m => congrArg₂ (· * ·) (i γ v B m) (i' γ v B m), C * C', by positivity, fun t v => ?_⟩
  rw [zpow_add₀ (K.f670928 K.fr v).ne', mul_mul_mul_comm]
  exact (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) (by positivity))
theorem v870906.w262274 (h : f ∈ w938601 E B₀ Λ p k χ) (u : p' ≤ p) : f ∈ w938601 E B₀ Λ p' k χ :=
  Submodule.span_mono (by rintro _ ⟨ψ, q, a, i, b⟩; exact ⟨ψ, q, a, i, K.mono b u⟩) h
theorem v870906.v423653 : 1 ∈ w938601 E B₀ Λ 0 0 0 :=
  Submodule.subset_span ⟨0, .c 1, fun _ _ => rfl, fun _ _ _ _ => rfl, 1, zero_le_one, fun _ _ => by simp⟩
theorem v870906.w574907 (h : f ∈ w938601 E B₀ Λ p k χ) (j : ℕ) : f ^ j ∈ w938601 E B₀ Λ (j * p) (j * k) (j • χ) := by
  induction j with
  | zero => simpa using K.v423653
  | succ j ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul, succ_nsmul] using K.w596803 ih h
theorem v870906.w652773 (h : w558391 B₀ k χ f) (u : χ ∈ AddSubmonoid.closure 𝒳) (v : w822690 D χ χ') :
    ∀ᶠ m : ℕ in atTop, f ∈ w938601 E B₀ (w156585 D Γ 𝒳) (-m) k χ' := (K.w236842 h).mono fun _ w => Submodule.subset_span ⟨χ, h.1, v, h.1.v308409 u, w⟩
theorem v870906.w269027 (u : χ₀ ∈ 𝒳) (h : f ∈ w938601 E B₀ (w156585 D Γ 𝒳) p k χ) {m : ℕ} (v : 2 * c ≤ p + m) (j : ℕ) :
    (f * E ^ m) ^ (j + 1) ∈ w938601 E B₀ (w156585 D Γ 𝒳) (2 * c) ((j + 1) * (k + m * k₀)) ((j + 1) • (χ + m • χ₀)) :=
  K.w262274 (K.w574907 (K.w596803 h (K.w574907 (p := 1) (Submodule.subset_span ⟨χ₀, K.sec, fun _ _ => rfl, K.sec.v308409 (AddSubmonoid.subset_closure u),
    1, zero_le_one, fun _ _ => by simp⟩) m)) _) (by push_cast; nlinarith)
theorem v870906.w210189 (h : f ∈ w938601 E B₀ Λ p k χ) (m : B ∈ v869863 D μ₀) : v601406 Λ f ∧ w488775 E B p f := by
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨ψ, q, -, i, C, C0, b⟩ := h
    obtain ⟨a, a1, t⟩ := K.v159054 m
    obtain ⟨κ, w269957, t1⟩ := t k ψ
    obtain ⟨κ', w525533, t2⟩ := t k₀ χ₀
    refine ⟨i, κ * C / κ' ^ p, by positivity, fun z v => ?_⟩
    rw [t1 f q z v, t2 E K.sec z v, mul_zpow, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (b _ (K.grp _ _ a1 v).1) w269957.le
  | zero => exact ⟨fun _ _ _ _ => rfl, 0, le_rfl, fun _ _ => by simp⟩
  | add f f' _ _ h h' =>
    obtain ⟨i, C, C0, b⟩ := h
    obtain ⟨i', C', C1, b'⟩ := h'
    exact ⟨fun γ v B m => congrArg₂ (· + ·) (i γ v B m) (i' γ v B m), C + C', by positivity, fun z v =>
      (norm_add_le _ _).trans ((add_le_add (b z v) (b' z v)).trans_eq (add_mul _ _ _).symm)⟩
  | smul z f _ h =>
    obtain ⟨i, C, C0, b⟩ := h
    exact ⟨fun γ v B m => congrArg (z * ·) (i γ v B m), ‖z‖ * C, by positivity, fun t v =>
      (norm_mul _ _).trans_le ((mul_le_mul_of_nonneg_left (b t v) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)⟩
variable (A : v724242 D μ₀ Γ)
include A
omit K in
theorem w987057 (y : w012146 D μ₀ μ B) (q : Γ ⧸ Λ) : ∃ μ', w012146 D μ₀ μ' (v401834 q B) ∧ μ = w656176 ℂ q.out.1 *ᵥ μ' ∧ μ' = w656176 ℂ q.out.1⁻¹ *ᵥ μ := by
  obtain ⟨μ', e, v⟩ := w399734 (a := w656176 ℝ q.out.1) (A.1 _ q.out.2) y
  rw [w431701] at e
  exact ⟨μ', v, e, by rw [e, mulVec_mulVec, (w619373 _).2, one_mulVec]⟩
theorem v870906.v417229 {W} (h : w810138.F.v556251 (v202846 D μ₀) (w414667 D μ₀) W) (e : w228282.v954721 (Eqv D Γ) W = W) :
    w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) W := by
  refine v805736.w446365.w844588.2 ⟨(v805736.w446365.w844588.1 h).1, fun μ u z => ?_⟩
  obtain ⟨F, ⟨k, σ, f, p, q⟩, w583709, w462446⟩ := (v805736.w446365.w844588.1 h).2 μ u z
  obtain ⟨B, y⟩ := K.ex μ u
  replace w583709 := mt (q μ B y).2 w583709
  obtain ⟨χ₁, o⟩ := Finset.nonempty_of_sum_ne_zero w583709
  obtain ⟨c, S⟩ := K.w942729 A (σ.finite_toSet.insert χ₀)
  obtain ⟨μ₁, y₁⟩ := K.fr
  obtain ⟨m, g⟩ := ((σ.eventually_all).2 fun χ v => K.w652773 (Γ := Γ) (𝒳 := insert χ₀ σ) ⟨w326814 (p χ v).1, (p χ v).1.w609506 μ₁ B₀ y₁⟩
    (AddSubmonoid.subset_closure (.inr v)) ((p χ v).2 χ₁ o)).exists
  have G := K.w269027 (c := c) (m := 2 * c + m) (mem_insert _ _) (sum_mem g) (by omega)
  choose Φ a1 a2 using fun j => K.w488423 A (S _ K.fr) (G j)
  obtain ⟨j, ne⟩ : ∃ j, Φ j B ≠ 0 := by_contra fun c => by
    have := w277985 (z' := fun i : Empty => i.elim) (by simpa only [zero_add, pow_one] using (a2 0 B ⟨μ, y⟩).summable.norm) .of_finite
      (fun j => (a2 j B ⟨μ, y⟩).tsum_eq.trans ((not_not.1 fun v => c ⟨j, v⟩).trans tsum_empty.symm)) (1 : Γ) fun i => i.elim
    have i := (K.w210189 (G 0) K.fr).1.v401834 A ⟨μ, y⟩ 1
    rw [zero_add, pow_one, this, Subgroup.coe_one, w533388, w178345, w129485, Pi.mul_apply, Finset.sum_apply] at i
    exact mul_ne_zero w583709 (pow_ne_zero _ (K.ne B ⟨μ, y⟩)) i.symm
  obtain ⟨Ψ, c1, c2⟩ := K.w382262 (a1 j)
  refine ⟨Ψ, c1, mt (c2 μ B y).1 ne, fun μ' u' => ?_⟩
  obtain ⟨B', y'⟩ := K.ex μ' ((v805736.w446365.w844588.1 h).1 u')
  refine (c2 μ' B' y').2 ((a2 j B' ⟨μ', y'⟩).tsum_eq.symm.trans ((tsum_congr fun t => ?_).trans tsum_zero))
  obtain ⟨μ'', v, -, w⟩ := w987057 A y' t
  rw [Pi.pow_apply, Pi.mul_apply, Finset.sum_apply, (q _ _ v).1 (w462446 _ (e.le ⟨μ', u', _, inv_mem t.out.2, 0, zero_mem _, by
    rw [w611040, add_zero, mul_one]; exact w⟩)), zero_mul, zero_pow j.succ_ne_zero]
theorem v870906.v407508 : ∃ 𝒳 : Set (w295602 n ℚ), 𝒳.Finite ∧ χ₀ ∈ 𝒳 ∧ ∀ μ μ' B B', w012146 D μ₀ μ B → w012146 D μ₀ μ' B' → ¬ Eqv D Γ μ' μ →
    ∃ p χ h R, h ∈ w938601 E B₀ (w156585 D Γ 𝒳) p 0 χ ∧ R ∈ w938601 E B₀ (w156585 D Γ 𝒳) p 0 χ ∧ h B ≠ 0 ∧ h B' = 0 ∧ w534867 R := by
  obtain ⟨M, M0, w502884⟩ := K.w502884 A
  obtain ⟨l, hl⟩ := D.u.subtype.exists_leftInverse_of_injective D.u.ker_subtype
  obtain ⟨π, w553975, w358770⟩ : ∃ π : w427199 n ℚ, (∀ x, π *ᵥ x ∈ D.u) ∧ ∀ x ∈ D.u, π *ᵥ x = x := ⟨LinearMap.toMatrix' (D.u.subtype ∘ₗ l), fun x => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact (l x).2, fun x v => by
    rw [← toLin'_apply, toLin'_toMatrix']; exact congrArg Subtype.val (LinearMap.congr_fun hl ⟨x, v⟩)⟩
  refine ⟨insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j), (finite_range _).insert _, mem_insert _ _, fun μ μ' B B' y y' ne => ?_⟩
  by_cases e : ∀ s ∈ G D ℂ 2, μ ≠ v885041 D s *ᵥ μ'
  · obtain ⟨f, f1, f2⟩ := K.sep μ μ' B B' y y' e
    obtain ⟨m, g⟩ := (K.w652773 (Γ := Γ) f1 (zero_mem _) fun _ _ => rfl).exists
    have o := K.w262274 (K.v423653 (Λ := w156585 D Γ (insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j)))) (p' := -m) (by omega)
    exact ⟨_, _, f - f B' • 1, 1, sub_mem g (Submodule.smul_mem _ _ o), o, by simpa [sub_eq_zero] using f2, by simp, fun _ _ => one_ne_zero⟩
  push Not at e
  obtain ⟨s, u, rfl⟩ := e
  obtain ⟨i, hi⟩ : ∃ i, w221971 (v508012 ℂ (fun j => ((M : ℚ)⁻¹ • (1 - π)) i j) ⬝ᵥ s) ≠ 1 := by_contra fun c => by
    push Not at c
    choose z hz using fun i => exp_eq_one_iff.1 (c i)
    have u' : w246276 ℂ π *ᵥ s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ)) := w395428.2 fun φ => w783970 φ π s ▸ w553975 _
    have e : v337716 ((M : ℝ) • w729349 (w684624 z)) + w246276 ℂ π *ᵥ s = s := funext fun i => by
      have := mul_left_cancel₀ two_pi_I_ne_zero ((hz i).trans (mul_comm _ _))
      have w064955 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
      simp [v337716, w729349, w684624, ← this, v508012, dotProduct, mulVec, w246276, one_apply, apply_ite (Rat.cast : ℚ → ℂ), mul_assoc, ← Finset.mul_sum,
        sub_mul, w064955]
    have m : v337716 ((M : ℝ) • w729349 (w684624 z)) ∈ G D ℂ 2 := eq_sub_of_add_eq e ▸ sub_mem u (w262235 u')
    obtain ⟨γ, g1, g2⟩ := w502884 z (((G D ℝ 2).smul_mem_iff (Nat.cast_ne_zero.2 M0.ne')).1 (funext fun i => ofReal_injective (by
      have := congrFun (w306240.1 m) i
      rw [← w157042 ofRealHom, show ofRealHom.mapMatrix _ *ᵥ _ = _ from (w801708 _ _).symm] at this
      exact this.trans (by simp [v337716]))))
    exact ne ⟨γ, g1, _, u', by rw [show γ.1.map _ = _ from (w431701 γ).symm, g2, w837064, ← v885041, w222806 m (w262235 u'), e]⟩
  obtain ⟨m, f, f', f1, f2, n1, w570428⟩ := K.ind fun j => ((M : ℚ)⁻¹ • (1 - π)) i j
  have c0 := AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_insert χ₀ (range fun i j => ((M : ℚ)⁻¹ • (1 - π)) i j))) m
  obtain ⟨p, g1, g2⟩ := ((K.w652773 (Γ := Γ) (χ' := m • χ₀) f1 (add_mem (AddSubmonoid.subset_closure (.inr ⟨i, rfl⟩)) c0) fun x v => by
    rw [add_dotProduct, add_eq_right]
    show (((M : ℚ)⁻¹ • (1 - π)) *ᵥ x) i = 0
    rw [smul_mulVec, sub_mulVec, one_mulVec, w358770 x v, sub_self, smul_zero]; rfl).and (K.w652773 f2 c0 fun _ _ => rfl)).exists
  have z := w281198 (w183159 u) (w356968 u) y'.1 y
  obtain ⟨g, d, rfl⟩ := K.two _ _ _ z y'
  have w247127 := (f1.1.wt _ ⟨_, z⟩ g d).trans (f1.1.index s u B ⟨_, y⟩)
  have w187560 := (f2.1.wt _ ⟨_, z⟩ g d).trans (f2.1.index s u B ⟨_, y⟩)
  rw [pow_zero, mul_one] at w247127 w187560
  refine ⟨_, _, f' _ • f - f _ • f', f', sub_mem (Submodule.smul_mem _ _ g1) (Submodule.smul_mem _ _ g2), g2, fun c => hi ?_,
    sub_eq_zero.2 (mul_comm _ _), w570428⟩
  rw [w247127, w187560, w072040, add_dotProduct, w232222] at c
  refine mul_right_cancel₀ (mul_ne_zero (w335586 (v508012 ℂ (m • χ₀) ⬝ᵥ s)) (mul_ne_zero (n1 B ⟨_, y⟩) (w570428 B ⟨_, y⟩))) ?_
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at c
  linear_combination -c
theorem v870906.top (m : B ∈ v869863 D μ₀) (S : w943200 E B Λ c) : (∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (v401834 q B)‖}.Finite) ∧
    ∃ q₀ : Γ ⧸ Λ, ∀ q : Γ ⧸ Λ, ‖E (v401834 q B)‖ ≤ ‖E (v401834 q₀ B)‖ := by
  obtain ⟨u, hu, S⟩ := S
  have e := K.f670928 m K.v122109
  have f : ∀ r : ℝ, 0 < r → {q : Γ ⧸ Λ | r ≤ ‖E (v401834 q B)‖}.Finite := fun r w575353 =>
    (w231237 hu (r := (‖E (v481252 (v708981 1) B)‖ * r) ^ c) (by positivity)).subset fun q v => by
      have := S 1 K.v122109 q.out
      rw [one_mul, QuotientGroup.out_eq'] at this
      exact le_trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left v e.le) c) this
  obtain ⟨q, w087246, w105579⟩ := exists_max_image _ (fun q : Γ ⧸ Λ => ‖E (v401834 q B)‖) (f ‖E (v401834 ((1 : Γ) : Γ ⧸ Λ) B)‖ (K.f670928 m (A.1 _ (Subtype.prop _))))
    ⟨(1 : Γ), le_refl ‖E (v401834 _ B)‖⟩
  exact ⟨f, q, fun t => (le_total _ _).elim (w105579 t) fun v => v.trans w087246⟩
omit K in
theorem w698205 (y : w012146 D μ₀ μ B) (y' : w012146 D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) (q q' : Γ ⧸ Λ) :
    ∃ ν ν', w012146 D μ₀ ν (v401834 q B) ∧ w012146 D μ₀ ν' (v401834 q' B') ∧ ¬ Eqv D Γ ν' ν := by
  obtain ⟨ν, v, e, -⟩ := w987057 A y q
  obtain ⟨ν', v', -, e'⟩ := w987057 A y' q'
  refine ⟨ν, ν', v, v', fun ⟨γ, g, s, u, w⟩ => ne ⟨_, mul_mem (mul_mem q.out.2 g) (inv_mem q'.out.2), s, u, ?_⟩⟩
  have := w694766 (a := w656176 ℝ q'.out.1⁻¹) (A.1 _ (inv_mem q'.out.2)) (w262235 u)
  rw [w431701, v885041] at this
  show μ = (w656176 ℂ (q.out.1 * γ * q'.out.1⁻¹) * _) *ᵥ μ'
  rw [w283727, w283727, mul_assoc, this, e, w, e']
  simp only [mulVec_mulVec, mul_assoc]
omit A in
theorem v870906.v227210 {ι : Type} {T : Set ι} (t : T.Finite) {β : ι → w196953 D μ₀} (h : ∀ i, ∃ p χ h R, h ∈ w938601 E B₀ Λ p 0 χ ∧ R ∈ w938601 E B₀ Λ p 0 χ ∧
    h B ≠ 0 ∧ h (β i) = 0 ∧ w534867 R) : ∃ p χ h R, h ∈ w938601 E B₀ Λ p 0 χ ∧ R ∈ w938601 E B₀ Λ p 0 χ ∧ h B ≠ 0 ∧ (∀ i ∈ T, h (β i) = 0) ∧ w534867 R := by
  induction T, t using Set.Finite.induction_on with
  | empty => exact ⟨0, 0, 1, 1, K.v423653, K.v423653, one_ne_zero, fun _ v => v.elim, fun _ _ => one_ne_zero⟩
  | @insert i T _ _ ih =>
    obtain ⟨p, χ, f, R, h1, r1, h2, h3, r2⟩ := ih
    obtain ⟨p', χ', f', R', w860464, w047157, h2', w977972, w095221⟩ := h i
    have a := And.intro (K.w596803 h1 w860464) (K.w596803 r1 w047157)
    rw [Nat.add_zero] at a
    exact ⟨_, _, _, _, a.1, a.2, mul_ne_zero h2 h2', forall_mem_insert.2 ⟨mul_eq_zero_of_right _ w977972, fun q v =>
      mul_eq_zero_of_left (h3 q v) _⟩, fun B m => mul_ne_zero (r2 B m) (w095221 B m)⟩
theorem v870906.w179125 (y : w012146 D μ₀ μ B) (y' : w012146 D μ₀ μ' B') (ne : ¬ Eqv D Γ μ' μ) :
    ∃ k χ, ∃ F ∈ v141761 D μ₀ Γ k χ, F B ≠ 0 ∧ F B' = 0 := by
  obtain ⟨𝒳, x1, w838305, kl⟩ := K.v407508 A
  obtain ⟨c, S⟩ := K.w942729 A x1
  obtain ⟨-, q₁, t₁⟩ := K.top A ⟨μ, y⟩ (S B ⟨μ, y⟩)
  have o : ∀ q : Γ ⧸ w156585 D Γ 𝒳, w323984 D μ₀ (w656176 ℝ q.out.1) := fun q => A.1 _ q.out.2
  have n : ∀ B ∈ v869863 D μ₀, ∀ q : Γ ⧸ w156585 D Γ 𝒳, E (v401834 q B) ≠ 0 := fun B m q => K.ne _ (w478022 (o q) m)
  obtain ⟨p, χ, h, R, h1, r1, h2, h3, r2⟩ := K.v227210 (β := fun q => v401834 q B') ((K.top A ⟨μ', y'⟩ (S B' ⟨μ', y'⟩)).1 _
    (half_pos (norm_pos_iff.2 (n _ ⟨_, y'⟩ q₁)))) fun q => let ⟨ν, ν', v, v', w⟩ := w698205 A y y' ne q₁ q; kl ν ν' _ _ v v' w
  obtain ⟨P, hP⟩ : ∃ P : ℕ, -(P : ℤ) ≤ p := ⟨p.natAbs, by omega⟩
  obtain ⟨C₁, c₁, b₁⟩ := (K.w210189 (K.w262274 r1 hP) ⟨μ, y⟩).2
  obtain ⟨C₂, c₂, b₂⟩ := (K.w210189 (K.w262274 h1 hP) ⟨μ', y'⟩).2
  obtain ⟨r, w080042, w773159⟩ := ((w667671 (x := fun t => R (v401834 t B)) (x' := R (v401834 q₁ B')) c₁ c₂ (n _ ⟨_, y⟩) (n _ ⟨_, y'⟩) t₁ (fun t => b₁ _ (o t))
    (fun t => b₂ _ (o t)) h3 (r2 _ (w478022 (o _) ⟨_, y'⟩)) h2).and (eventually_ge_atTop (2 * c))).exists
  choose Φ a1 a2 using fun j => K.w488423 A (S _ K.fr) (K.w269027 (m := P + r) w838305 r1 (by omega) j)
  choose Ψ w747348 w583709 using fun j => K.w488423 A (S _ K.fr) (K.w269027 (m := P + r) w838305 h1 (by omega) j)
  simp only [Pi.pow_apply, Pi.mul_apply] at a2 w583709
  obtain ⟨j, w⟩ := w063885 (fun j => a2 j B ⟨_, y⟩) (fun j => a2 j B' ⟨_, y'⟩) (fun j => w583709 j B ⟨_, y⟩) (fun j => w583709 j B' ⟨_, y'⟩) w080042
  exact ⟨_, _, Φ j B' • Ψ j - Ψ j B' • Φ j, sub_mem (Submodule.smul_mem _ _ (w747348 j)) (Submodule.smul_mem _ _ (a1 j)), w,
    sub_eq_zero.2 (mul_comm _ _)⟩
omit K A in
theorem w332664 (h : f ∈ v141761 D μ₀ Γ k χ) (h' : f' ∈ v141761 D μ₀ Γ k' χ') : f * f' ∈ v141761 D μ₀ Γ (k + k') (χ + χ') := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul h h'))
  rintro _ ⟨f, ⟨ψ, q, a⟩, f', ⟨ψ', q', a'⟩, rfl⟩
  have := (w326814 (w949758 q)).mul (w326814 (w949758 q'))
  refine ⟨_, ⟨this.holo, fun μ B m => this.wt B ⟨μ, m⟩, fun γ v μ B m => congrArg₂ (· * ·) (q.inv γ v μ B m) (q'.inv γ v μ B m),
    fun s v μ B m => this.index s v B ⟨μ, m⟩, fun μ B m => ?_⟩, fun x v => by rw [add_dotProduct, add_dotProduct, a x v, a' x v]⟩
  obtain ⟨C, b⟩ := q.bdd μ B m
  obtain ⟨C', b'⟩ := q'.bdd μ B m
  exact ⟨C * C', fun t v => (norm_mul _ _).trans_le (mul_le_mul (b t v) (b' t v) (norm_nonneg _) ((norm_nonneg _).trans (b t v)))⟩
theorem v870906.w398010 : (∀ W, w810138.F.v556251 (v202846 D μ₀) (w382262 D μ₀ Γ) W ↔ w810138.F.v556251 (v202846 D μ₀) (w414667 D μ₀) W ∧ w228282.v954721 (Eqv D Γ) W = W) ∧
    ∀ μ ∈ v202846 D μ₀, ∀ T ⊆ v202846 D μ₀, T.Finite → μ ∉ w228282.v954721 (Eqv D Γ) T → ∃ F ∈ w382262 D μ₀ Γ, F μ ≠ 0 ∧ ∀ t ∈ T, F t = 0 := by
  refine ⟨fun W => ⟨fun h => ⟨h.imp fun T t => ⟨fun F y => ?_, t.2⟩, K.v954721 A h⟩, fun h => K.v417229 A h.1 h.2⟩, fun μ u T t1 t2 ne => ?_⟩
  · obtain ⟨k, σ, f, p, q⟩ := t.1 y
    exact ⟨k, σ, f, fun χ o => ⟨w949758 (p χ o).1, (p χ o).2⟩, q⟩
  choose! β y using K.ex
  obtain ⟨k, χ, F, a1, a2, a3⟩ : ∃ k χ, ∃ F ∈ v141761 D μ₀ Γ k χ, F (β μ) ≠ 0 ∧ ∀ t ∈ T, F (β t) = 0 := by
    refine t2.induction_on_subset _ ⟨0, 0, 1, Submodule.subset_span ⟨0, ⟨analyticOn_const, fun μ B m => (w380327.c 1).wt B ⟨μ, m⟩,
      fun _ _ _ _ _ => rfl, fun s v μ B m => (w380327.c 1).index s v B ⟨μ, m⟩, fun _ _ _ => ⟨1, fun _ _ => norm_one.le⟩⟩, fun _ _ => rfl⟩,
      one_ne_zero, fun _ v => v.elim⟩ ?_
    rintro t S v - - ⟨k, χ, F, a1, a2, a3⟩
    obtain ⟨k', χ', F', w747348, w583709, w462446⟩ := K.w179125 A (y μ u) (y t (t1 v)) fun w => ne ⟨t, v, w⟩
    exact ⟨_, _, _, w332664 a1 w747348, mul_ne_zero a2 w583709, forall_mem_insert.2 ⟨mul_eq_zero_of_right _ w462446, fun q w => mul_eq_zero_of_left (a3 q w) _⟩⟩
  obtain ⟨Ψ, c1, c2⟩ := K.w382262 a1
  exact ⟨Ψ, c1, mt (c2 μ _ (y μ u)).1 a2, fun t v => (c2 t _ (y t (t1 v))).2 (a3 t v)⟩
end w175273.v071449
