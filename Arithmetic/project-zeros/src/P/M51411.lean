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
  refine ((Finset.Icc ⌊Q * a + θ⌋ ⌈Q * b + θ⌉).finite_toSet.image
    fun v : ℤ => ((v : ℝ) - θ) / Q).subset
    fun t ⟨⟨v, w573381⟩, ha, hb⟩ => ⟨v, ?_, by rw [div_eq_iff hQ.ne']; linarith⟩
  simp only [Finset.coe_Icc, Set.mem_Icc, Int.floor_le_iff, Int.le_ceil_iff]
  constructor <;> nlinarith

theorem w221875 (y : M.F) (G : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 ∧ ∑ t ∈ G, (val (y.step (t - δ)) - val (y.step t)) ≤ η := by
  have lim := tendsto_finsetSum G fun t _ => ((w560912.w945007 y t).comp
    (tendsto_nhdsWithin_iff.2 ⟨by
      simpa using ((continuous_sub_left t).tendsto 0).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun δ hδ =>
        show t - δ < t by linarith [Set.mem_Ioi.1 hδ]⟩)).sub_const (val (y.step t))
  simp only [sub_self, Finset.sum_const_zero] at lim
  obtain ⟨δ, ⟨h₁, h₂⟩, h₃⟩ :=
    ((eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (Iic_mem_nhds one_pos))).and
    (lim.eventually (ge_mem_nhds hη))).exists
  exact ⟨δ, h₁, h₂, h₃⟩

theorem w478601.w543144 (F : w478601 M I) {J : Type} (G : Finset J) (A : J → Set I) :
    val (F.E {k | ∃ t ∈ G, k ∈ A t}) ≤ ∑ t ∈ G, val (F.E (A t)) := by
  classical
  induction G using Finset.induction_on with
  | empty => simp [F.w410110, w694147.val_bot]
  | insert a s ha ih =>
    have e : {k | ∃ t ∈ insert a s, k ∈ A t} = A a ∪ {k | ∃ t ∈ s, k ∈ A t} := by ext k; simp
    rw [Finset.sum_insert ha, e]
    exact (F.w699583 _ _).trans (add_le_add le_rfl ih)

def w289150.v746011 {e : w904492.v174840 M} {α α' : M.F} {ϱ : ℕ} {Γ : Set ℝ} (C : w289150 e α α' ϱ Γ I)
    (Γ₀ : Set ℝ) (δ : ℝ) : Set I := {k | ∃ t ∈ Γ₀, t - δ ≤ C.a k ∧ C.a k < t}
theorem w171239 (α α' : M.F) (ϱ : ℕ) {Γ₀ : Set ℝ}
    (h₀ : (Γ₀ ∩ Set.Icc (-ϱ : ℝ) (ϱ + 1)).Finite) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (e : w904492.v174840 M) (Γ : Set ℝ) (I : Type) [Fintype I] (C : w289150 e α α' ϱ Γ I),
      Γ₀ ⊆ Γ → val (C.E (C.v746011 Γ₀ δ)) ≤ η := by
  obtain ⟨δ, hδ, hδ₁, hsum⟩ := w221875 (α.v311397 ϱ) h₀.toFinset hη
  refine ⟨δ, hδ, fun e Γ I _ C hΓ => ?_⟩
  refine le_trans (w919496.w472769 (w478601.w689939 ?_)) ((C.w543144 h₀.toFinset
    fun t => {l | t - δ ≤ C.a l} ∩ {l | t ≤ C.a l}ᶜ).trans
      (le_trans (Finset.sum_le_sum fun t ht => ?_) hsum))
  · rintro k ⟨t, ht, h₁, h₂⟩
    exact ⟨t, h₀.mem_toFinset.2 ⟨ht, by linarith [(C.w222501 k).1], by linarith [(C.w222501 k).2]⟩,
      h₁, not_le.2 h₂⟩
  rw [C.w274614 (A := {l | t - δ ≤ C.a l}) (B := {l | t ≤ C.a l}) fun l (hl : t ≤ C.a l) =>
    show t - δ ≤ C.a l by linarith, C.good t (hΓ (h₀.mem_toFinset.1 ht).1)]
  linarith [w919496.w472769 (C.le (t - δ))]

variable {p : ℕ} [Fact p.Prime] {α α' : M.F} (h : w560912.w880964 α α')
theorem w654653 (p : ℕ) [Fact p.Prime] (j : ℕ) : (0 : ℝ) < p ^ j :=
  pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j

theorem w760289 (j : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (ϱ : ℕ) (u : ℤ) :
    (w231339 p h j θ ϱ).z.step u = (α.v311397 ϱ).step ((u - θ) / p ^ j) := by
  have hp := w654653 p j
  have e : ⌈(u : ℝ) - θ⌉ = u := Int.ceil_eq_iff.2 ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have key : ∀ m : ℤ, ((u : ℝ) - θ ≤ m ↔ (u : ℝ) ≤ m) := fun m => by
    rw [← Int.ceil_le, e, Int.cast_le]
  have c₁ := key (-(ϱ * p ^ j : ℕ))
  have c₂ := key (ϱ * p ^ j : ℕ)
  push_cast at c₁ c₂
  rw [w685737, w381057, w560912.w722726, w560912.w664324, w560912.w664324, w560912.w328518,
    w560912.w927538 (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))]
  simp only [zero_add, one_mul, sub_zero, div_one, Int.ceil_intCast, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_mul, Nat.cast_mul, Nat.cast_pow, div_le_iff₀ hp, neg_mul, c₁, c₂]

namespace w289150
variable {e : w904492.v174840 M} {ϱ : ℕ} {Γ : Set ℝ} (C : w289150 e α α' ϱ Γ I)
theorem w823807 (h₁ : w560912.w746031 e.z e.z' α) (h₂ : w560912.w746031 e.z e.z' α') (j : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hΓ : w623496 (p ^ j) θ ⊆ Γ) :
    C.v208099 (w231339 p h j θ ϱ) fun k => ⌊p ^ j * C.a k + θ⌋ := by
  have hp := w654653 p j
  refine C.tow478601.w738220 (fun n => ?_) fun b A =>
    C.w050415 _ (w430623 h j θ ϱ e.w224517 h₁ h₂).2 (w720205 h j θ ϱ).2 b A
  have hs : ((n : ℝ) - θ) / p ^ j ∈ Γ := hΓ ⟨n, by field_simp; ring⟩
  rw [w760289 h j hθ ϱ n, ← C.good _ hs]
  congr 1; ext k
  simp only [Set.mem_ofPred_eq, Int.le_floor, div_le_iff₀ hp]
  constructor <;> intro <;> linarith

theorem w403448 {S : M.Sub Unit} (hS : w560912.w911999 e.z e.z' S) : C.w441683 C.m S :=
  fun n w hw => w510621.1 (w166061.2 (C.w990904 n S hS)) w hw

theorem w721739 {c : w904492.v174840 M} {cs : ℤ → w904492.v174840 M} (hc : w352155 e c cs) {f : ℤ → I → ℤ}
    (hf : ∀ k, C.v208099 (cs (C.m k)) (f (C.m k))) : C.v208099 c fun k => f (C.m k) k := fun a => by
  constructor
  · refine C.w948418 (C.w403448 (hc.w990904.1 a)) (A := fun n => {k | a ≤ f n k}) fun k => ?_
    rw [C.w894191 k, (hc.eq (C.m k) a).1, ((hf k) a).1]
  · refine C.w948418 (C.w403448 (hc.w990904.2 a)) (A := fun n => {k | a ≤ -f n k}) fun k => ?_
    rw [C.w894191 k, (hc.eq (C.m k) a).2, ((hf k) a).2]

end w289150

def v219170 (r : ℕ) (θ b : ℝ) : ℤ := min ⌊r * Int.fract b + θ⌋ (r - 1)
theorem w414441 (r : ℕ) (θ b : ℝ) : ⌊r * b + θ⌋ = r * ⌊b⌋ + ⌊r * Int.fract b + θ⌋ := by
  have e : (r : ℝ) * b + θ = ((r * ⌊b⌋ : ℤ) : ℝ) + (r * Int.fract b + θ) := by
    rw [← Int.self_sub_floor]; push_cast; ring
  rw [e, Int.floor_intCast_add]

theorem w960225 {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : 0 ≤ θ) (b : ℝ) :
    0 ≤ v219170 r θ b ∧ v219170 r θ b < r := by
  have := Int.floor_nonneg.2 (add_nonneg (mul_nonneg r.cast_nonneg (Int.fract_nonneg b)) hθ)
  unfold v219170; omega

theorem w584548 {r : ℕ} {θ b : ℝ} (h : r * Int.fract b + θ < r) :
    ⌊r * b + θ⌋ = r * ⌊b⌋ + v219170 r θ b := by
  rw [w414441, v219170,
    min_eq_left (Int.le_sub_one_of_lt (Int.floor_lt.2 (by exact_mod_cast h)))]

theorem w177152 {r : ℕ} (hr : 0 < r) (b : ℝ) : ⌊r * b + 0⌋ = r * ⌊b⌋ + v219170 r 0 b :=
  w584548 (by simpa using mul_lt_of_lt_one_right (Nat.cast_pos.2 hr) (Int.fract_lt_one b))

theorem w449528 {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (h : v219170 r θ b < v219170 r θ b') :
    ∃ s, Int.fract b < s ∧ s ≤ Int.fract b' ∧ ∃ v : ℤ, r * s + θ = v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : v219170 r θ b = ⌊(r : ℝ) * Int.fract b + θ⌋ := by
    have := min_le_right ⌊(r : ℝ) * Int.fract b' + θ⌋ (r - 1); unfold v219170 at *; omega
  have h₂ : ((v219170 r θ b + 1 : ℤ) : ℝ) ≤ r * Int.fract b' + θ :=
    (Int.cast_le.2 (h.trans_le (min_le_left _ _))).trans (Int.floor_le _)
  refine ⟨(v219170 r θ b + 1 - θ) / r, ?_, ?_, v219170 r θ b + 1, ?_⟩
  · rw [lt_div_iff₀ hr', h₁]; linarith [Int.lt_floor_add_one ((r : ℝ) * Int.fract b + θ)]
  · rw [div_le_iff₀ hr']; push_cast at h₂; linarith
  · field_simp; push_cast; ring

theorem w150616 {r : ℕ} (hr : 0 < r) {θ b b' : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (h : v219170 r θ b' ≤ v219170 r θ b) : Int.fract b' - 2 / r ≤ Int.fract b := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h₁ : (v219170 r θ b : ℝ) ≤ r * Int.fract b + θ :=
    (Int.cast_le.2 (min_le_left _ _)).trans (Int.floor_le _)
  have h₂ : (r : ℝ) * Int.fract b' + θ - 2 < v219170 r θ b' := by
    rcases min_cases ⌊(r : ℝ) * Int.fract b' + θ⌋ ((r : ℤ) - 1) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [v219170, e]
    · linarith [Int.sub_one_lt_floor ((r : ℝ) * Int.fract b' + θ)]
    · push_cast; linarith [mul_lt_mul_of_pos_left (Int.fract_lt_one b') hr', hθ.2]
  refine le_of_mul_le_mul_left ?_ hr'
  rw [mul_sub, mul_div_cancel₀ _ hr'.ne']
  linarith [(Int.cast_le (R := ℝ)).2 h]

namespace w289150
variable {e : w904492.v174840 M} {ϱ : ℕ} {Γ Γ₀ : Set ℝ} (C : w289150 e α α' ϱ Γ I) {N : ℝ} {δ : ℝ}
theorem w087025 (hN : 1 ≤ N) (hδ : 0 ≤ δ) {k : I} {s : ℝ} (h₁ : Int.fract (N * C.a k) < s)
    (h₂ : s - δ ≤ Int.fract (N * C.a k)) (h₃ : (⌊N * C.a k⌋ + s) / N ∈ Γ₀) : k ∈ C.v746011 Γ₀ δ := by
  have hN₀ : (0 : ℝ) < N := by linarith
  have e := Int.floor_add_fract (N * C.a k)
  refine ⟨_, h₃, ?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hN₀]
    nlinarith [mul_nonneg hδ (sub_nonneg.2 hN)]
  · rw [lt_div_iff₀ hN₀]; linarith

theorem w925762 (hN : 1 ≤ N) {r r' : ℕ} (hr : 0 < r) (hr' : 0 < r') {θ θ' : ℤ → ℝ}
    (w425588 : ∀ m, θ' m ∈ Set.Ico (0 : ℝ) 1) (hΓ : ∀ k, w623496 (N * r) (θ (C.m k)) ⊆ Γ₀)
    (hδ : 2 / (r' : ℝ) ≤ δ) :
    ∀ k ∉ C.v746011 Γ₀ δ, ∀ l, C.m l = C.m k →
      v219170 r' (θ' (C.m l)) (N * C.a l) ≤ v219170 r' (θ' (C.m k)) (N * C.a k) →
      v219170 r (θ (C.m l)) (N * C.a l) ≤ v219170 r (θ (C.m k)) (N * C.a k) := by
  intro k hk l hl h'
  rw [hl] at h' ⊢
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨s, hs₁, hs₂, v, w573381⟩ := w449528 hr hlt
  have hN₀ : N ≠ 0 := by linarith
  refine hk (C.w087025 hN (le_trans (by positivity) hδ) hs₁
    (by linarith [w150616 hr' (w425588 (C.m k)) h']) (hΓ k ⟨r * ⌊N * C.a k⌋ + v, ?_⟩))
  push_cast; rw [← w573381]; field_simp; ring

theorem w386101 (hN : 1 ≤ N) {r : ℕ} (hr : 0 < r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hΓ : w623496 N 0 ⊆ Γ₀) (hδ : 2 / (r : ℝ) ≤ δ) {k : I} (hk : k ∉ C.v746011 Γ₀ δ) :
    ⌊r * (N * C.a k) + θ⌋ = r * ⌊N * C.a k⌋ + v219170 r θ (N * C.a k) := by
  have hr₀ : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hN₀ : N ≠ 0 := by linarith
  refine w584548 (not_le.1 fun h' => hk (C.w087025 hN (le_trans (by positivity) hδ)
    (Int.fract_lt_one _) ?_ (hΓ ⟨⌊N * C.a k⌋ + 1, ?_⟩)))
  · nlinarith [hθ.2, mul_div_cancel₀ (2 : ℝ) hr₀.ne']
  · push_cast; field_simp; ring

theorem w679309 (f : ℕ) (k : I) : |⌊(p : ℝ) ^ f * C.a k⌋| ≤ (ϱ * p ^ f : ℕ) := by
  obtain ⟨m₁, m₂⟩ := C.w222501 k; have hp := w654653 p f
  refine abs_le.2 ⟨Int.le_floor.2 ?_, Int.floor_le_iff.2 ?_⟩ <;> push_cast <;> nlinarith

theorem w477623 (h₁ : w560912.w746031 e.z e.z' α) (h₂ : w560912.w746031 e.z e.z' α') (f i : ℕ)
    (hΓ : w623496 (p ^ (f + i)) 0 ⊆ Γ) : C.v208099 (w231339 p h (f + i) 0 ϱ) fun k =>
      (p ^ i : ℕ) * ⌊(p : ℝ) ^ f * C.a k⌋ + v219170 (p ^ i) 0 (p ^ f * C.a k) := by
  convert C.w823807 h h₁ h₂ (f + i) (Set.left_mem_Ico.2 (one_pos (α := ℝ))) hΓ using 2 with k
  rw [← w177152 (pow_pos (Fact.out : p.Prime).pos i)]; push_cast; ring_nf

end w289150
theorem w853862 (p : ℕ) [Fact p.Prime] {δ : ℝ} (hδ : 0 < δ) :
    ∃ i₀, ∀ i ≥ i₀, 2 / ((p ^ i : ℕ) : ℝ) ≤ δ := by
  obtain ⟨i₀, hi₀⟩ := exists_nat_ge (2 / δ)
  refine ⟨i₀, fun i hi => ?_⟩
  have : (i₀ : ℝ) < (p ^ i : ℕ) := by
    exact_mod_cast hi.trans_lt (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  rw [div_le_iff₀ hδ] at hi₀
  rw [div_le_iff₀ (by linarith [i₀.cast_nonneg (α := ℝ)])]; nlinarith

theorem w598410 (p f i : ℕ) : w623496 (p ^ f) 0 ⊆ w623496 (p ^ (f + i)) 0 := by
  rintro t ⟨v, w573381⟩
  exact ⟨p ^ i * v, by push_cast; rw [← w573381, pow_add]; ring⟩

end w357961.w080701.v687446
