module

public import P.M81784

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.v687446
open w903466 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} {I : Type} [Fintype I]

def w623496 (Q θ : ℝ) : Set ℝ := {t | ∃ v : ℤ, Q * t + θ = v}
theorem w333443 {Q : ℝ} (hQ : 0 < Q) (θ a b : ℝ) : (w623496 Q θ ∩ Set.Icc a b).Finite := by
  refine ((Set.finite_Icc ⌈Q * a + θ⌉ ⌊Q * b + θ⌋).image fun v : ℤ => (v - θ) / Q).subset ?_
  rintro t ⟨⟨v, w573381⟩, h₁, h₂⟩
  refine ⟨v, ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩, ?_⟩
  · rw [← w573381]; gcongr
  · rw [← w573381]; gcongr
  · simp only [← w573381]; field_simp; ring

theorem w221875 (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have one : ∀ t, Tendsto (fun δ => val (y.step (t - δ)) - val (y.step t)) (𝓝[>] 0) (𝓝 0) := fun t => by
    refine tendsto_order.2 ⟨fun a ha => eventually_mem_nhdsWithin.mono fun δ hδ => ha.trans_le
      (sub_nonneg.2 (w919496.w472769 (y.anti (sub_le_self t (le_of_lt hδ))))), fun ε hε => ?_⟩
    have w700060 := w694147.w213685 (a := fun b : Set.Iio t => y.step b)
      (Antitone.directed_ge fun _ _ h => y.anti h)
    rw [iInf_subtype'', ← y.left] at w700060
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := w700060.exists_between (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 b.2)] with δ hδ
    linarith [w919496.w472769 (y.anti (show b.1 ≤ t - δ by linarith [hδ.2]))]
  have := (tendsto_finsetSum G fun t _ => one t).eventually_le_const (by simpa using hη)
  obtain ⟨δ, h, h'⟩ := (this.and (Ioc_mem_nhdsGT one_pos)).exists
  exact ⟨δ, h'.1, h'.2, h⟩

theorem w478601.w543144 (F : w478601 M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => rw [F.w918511 (by simp), w694147.val_bot, Finset.sum_empty]
  | insert t G ht ih =>
    rw [Finset.sum_insert ht]
    refine le_trans (le_of_eq ?_) ((F.w699583 _ _).trans (add_le_add le_rfl ih))
    congr 2
    ext k
    simp

def w289150.v746011 {e : w904492.v174840 M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : w289150 e α α' ϱ Γ I) (Γ₀ : Set ℝ) (δ : ℝ) :
    Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem w171239 (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ} (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ (e : w904492.v174840 M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : w289150 e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.v746011 Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, w472162, h⟩ := w221875 (α.v311397 ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => le_trans ?_ h⟩
  refine le_trans (w919496.w472769 (w478601.w689939 ?_)) ((C.w543144 h₀.toFinset
    fun t => {k | t - δ ≤ C.a k} ∩ {k | t ≤ C.a k}ᶜ).trans (Finset.sum_le_sum fun t ht => ?_))
  · rintro k ⟨t, ht, h₁, h₂⟩
    have := C.w222501 k
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [this.1], by linarith [this.2]⟩, h₁, h₂.not_ge⟩
  · rw [C.w274614 (A := {k | t - δ ≤ C.a k}) (B := {k | t ≤ C.a k}) fun k hk => (sub_le_self t hδ.le).trans hk,
      C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
    exact sub_le_sub_right (w919496.w472769 (C.le _)) _

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : w560912.w880964 α α')
theorem w654653 (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j
theorem w760289 (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (w231339 p h j θ ϱ).z.step u = (α.v311397 ϱ).step ((u - θ) / p ^ j) := by
  have hp := w654653 p j
  have hp' : (p : ℝ≥0) ^ j ≠ 0 := by exact_mod_cast hp.ne'
  rw [w685737, w381057, w560912.w722726, w560912.w664324, w560912.w664324, w560912.w328518, w560912.w927538 hp']
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast, NNReal.coe_pow,
    div_le_iff₀ hp]
  have key : ∀ v : ℤ, (u - θ ≤ v ↔ (u : ℝ) ≤ v) := fun v =>
    ⟨fun h => Int.cast_le.2 (Int.lt_add_one_iff.1 (by exact_mod_cast (by linarith [hθ.2] : (u : ℝ) < v + 1))),
      fun h => by linarith [hθ.1]⟩
  have e₁ := key (-(ϱ * p ^ j : ℕ))
  have e₂ := key (ϱ * p ^ j : ℕ)
  push_cast at e₁ e₂ ⊢
  simp only [neg_mul, e₁, e₂]

namespace w289150
variable {e : w904492.v174840 M} {ϱ : ℕ} {Γ : Set ℝ} (C : w289150 e α α' ϱ Γ I)
theorem w823807 (h₁ : w560912.w746031 e.z e.z' α) (h₂ : w560912.w746031 e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : w623496 (p ^ j) θ ⊆ Γ) :
    C.v208099 (w231339 p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := w654653 p j
  refine C.w738220 (fun u => ?_)
    (C.w050415 _ (w430623 h j θ ϱ e.w224517 h₁ h₂).2 (w720205 h j θ ϱ).2)
  rw [w760289 h j hθ, ← C.good _ (hΓ ⟨u, by field_simp; ring⟩)]
  simp only [Int.le_floor, div_le_iff₀' hp, sub_le_iff_le_add]
theorem w403448 {S : M.Sub Unit} (hS : w560912.w911999 e.z e.z' S) : C.w441683 C.m S := fun n =>
  w510621.1 (w166061.2 (C.w990904 n S hS))
theorem w721739 {c : w904492.v174840 M} {cs : ℤ → w904492.v174840 M} (hc : w352155 e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.v208099 (cs (C.m k)) (f (C.m k))) : C.v208099 c fun k => f (C.m k) k := fun a =>
  ⟨C.w948418 (C.w403448 (hc.w990904.1 a)) (A := fun m => {k | a ≤ f m k}) fun k => by
      rw [C.w894191, (hc.eq _ a).1, (hf k a).1],
    C.w948418 (C.w403448 (hc.w990904.2 a)) (A := fun m => {k | a ≤ -f m k}) fun k => by
      rw [C.w894191, (hc.eq _ a).2, (hf k a).2]⟩
end w289150

def v219170 (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem w414441 (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  rw [← Int.floor_intCast_add]
  congr 1
  push_cast
  rw [← add_assoc, ← mul_add, Int.floor_add_fract]
theorem w960225 {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) : 0 ≤ v219170 r θ b ∧ v219170 r θ b < r :=
  ⟨le_min (Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)) (by omega),
    (min_le_right _ _).trans_lt (by omega)⟩
theorem w584548 {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) : ⌊r * b + θ⌋ = r * ⌊b⌋ + v219170 r θ b := by
  have : ⌊r * Int.fract b + θ⌋ < r := Int.floor_lt.2 (by exact_mod_cast h)
  rw [w414441, v219170, min_eq_left (by omega)]
theorem w177152 {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + v219170 r 0 b :=
  w584548 (by rw [add_zero]; exact mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))
theorem w449528 {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : v219170 r θ b < v219170 r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : ⌊r * Int.fract b + θ⌋ < v219170 r θ b' := by unfold v219170 at h ⊢; omega
  have h₂ : v219170 r θ b' ≤ ⌊r * Int.fract b' + θ⌋ := min_le_left _ _
  refine ⟨(v219170 r θ b' - θ) / r, ?_, ?_, v219170 r θ b', by field_simp; ring⟩
  · rw [lt_div_iff₀' hr']; linarith [Int.floor_lt.1 h₁]
  · rw [div_le_iff₀' hr']; linarith [Int.le_floor.1 h₂]
theorem w150616 {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : v219170 r θ b' ≤ v219170 r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ := Int.le_floor.1 (h.trans (min_le_left _ _))
  have h₂ : r * Int.fract b' - 1 ≤ v219170 r θ b' := by
    rw [v219170, Int.cast_min]
    refine le_min (by linarith [Int.lt_floor_add_one (r * Int.fract b' + θ), hθ.1]) ?_
    push_cast
    nlinarith [Int.fract_lt_one b']
  rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hr', mul_add, mul_div_cancel₀ _ hr'.ne']
  linarith [hθ.2]

namespace w289150
variable {e : w904492.v174840 M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : w289150 e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem w087025 (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.v746011 Γ₀ δ := by
  have hN' : 0 < N := by linarith
  have := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀' hN']; nlinarith
  · rw [lt_div_iff₀' hN']; linarith
theorem w925762 (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (w425588 : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, w623496 (N * r) (θ (C.m k)) ⊆ Γ₀) (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.v746011 Γ₀ δ, ∀ l, C.m l = C.m k →
      v219170 r' (θ' (C.m l)) (N * C.a l) ≤ v219170 r' (θ' (C.m k)) (N * C.a k) →
      v219170 r (θ (C.m l)) (N * C.a l) ≤ v219170 r (θ (C.m k)) (N * C.a k) := by
  intro k hk l e h
  rw [e] at h ⊢
  refine not_lt.1 fun lt => hk ?_
  obtain ⟨s, h₁, h₂, v, w573381⟩ := w449528 hr lt
  refine C.w087025 hN (le_trans (by positivity) hδ) h₁ (by linarith [w150616 hr' (w425588 _) h])
    (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩)
  have : N ≠ 0 := by positivity
  push_cast
  rw [← w573381]; field_simp; ring
theorem w386101 (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : w623496 N 0 ⊆ Γ₀)
    (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.v746011 Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + v219170 r θ (N * C.a k) := by
  refine w584548 (not_le.1 fun h => hk ?_)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  refine C.w087025 hN (le_trans (by positivity) hδ) (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)
  · rw [div_le_iff₀ hr'] at hδ
    nlinarith [hθ.2]
  · have : N ≠ 0 := by positivity
    push_cast; field_simp; ring
theorem w679309 (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  have hp := w654653 p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.cast_le (R := ℝ).1 ((Int.floor_le _).trans ?_)⟩ <;> push_cast <;>
    nlinarith [(C.w222501 k).1, (C.w222501 k).2]
theorem w477623 (h₁ : w560912.w746031 e.z e.z' α) (h₂ : w560912.w746031 e.z e.z' α') (f i : ℕ)
    (hΓ : w623496 (p ^ (f + i)) 0 ⊆ Γ) : C.v208099 (w231339 p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + v219170 (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.w823807 h h₁ h₂ (f + i) ⟨le_rfl, one_pos⟩ hΓ using 2 with k
  rw [← w177152 (pow_pos (Fact.out : p.Prime).pos i)]
  congr 1
  push_cast; ring
end w289150
theorem w853862 (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) : ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have := ((tendsto_pow_atTop_atTop_of_one_lt hp).const_div_atTop 2).eventually_le_const hδ
  simpa using this
theorem w598410 (p f i : ℕ) : w623496 (p ^ f) 0 ⊆ w623496 (p ^ (f + i)) 0 := by
  rintro t ⟨v, w573381⟩
  refine ⟨p ^ i * v, ?_⟩
  push_cast
  rw [← w573381]; ring
end w357961.w080701.v687446
