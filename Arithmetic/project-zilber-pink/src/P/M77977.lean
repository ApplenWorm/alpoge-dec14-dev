module
public import P.M53389
public import P.M72478
public import P.M02033
public import P.M90789
public import P.M51302
public import P.M08107
public import P.M81169

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace w883580.w775997
open w357961 w357961.w080701 w903466

theorem w680659 (g : w566519) {i i' : ℕ} (h : i ≤ i') :
    g.β * Real.exp (i * g.η) ≤ g.β * Real.exp (i' * g.η) := by
  have : (i : ℝ) * g.η ≤ i' * g.η := mul_le_mul_of_nonneg_right (by exact_mod_cast h) g.w890138.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) g.w751549.le

theorem w710321 (g : w566519) {i i' : ℕ} (h : i ≠ i') :
    Disjoint (g.w158275 i) (g.w158275 i') := by
  rw [Set.disjoint_left]
  intro μ hμ hμ'
  simp only [w566519.w158275, Set.mem_Ioc] at hμ hμ'
  rcases Nat.lt_or_gt_of_ne h with hlt | hlt
  · have e := w680659 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.2, hμ'.1]
  · have e := w680659 g (Nat.succ_le_of_lt hlt)
    rw [Nat.cast_succ] at e
    linarith [hμ.1, hμ'.2]

theorem w378446 (g : w566519) (S : v088177 g) (hi s : ℝ) (P : ℕ) (w056814 : ℝ) (k : ℕ) {i : ℕ}
    (w838541 : i < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i) (m : ℕ) :
    w775606 g S hi s P w056814 k m μ =
      (((S.f i - (m + k) : ℕ) : ℝ) * w726018 g S hi s P i / w056814).toNNReal := by
  unfold w775606
  rw [Finset.sum_eq_single i]
  · simp [hμ]
  · intro i' _ w713276
    have hn : μ ∉ g.w158275 i' := fun h' => Set.disjoint_left.1 (w710321 g w713276) h' hμ
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.2 w838541) h

theorem w140978 (g : w566519) (S : v088177 g) (hi s : ℝ) (P : ℕ) (w056814 : ℝ) (k : ℕ)
    {μ : ℝ} (hμ : ∀ i < g.K, μ ∉ g.w158275 i) (m : ℕ) : w775606 g S hi s P w056814 k m μ = 0 := by
  unfold w775606
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [hμ i (Finset.mem_range.1 hi)]

theorem w010013 (g : w566519) (S : v088177 g) (hi : ℝ) {s : ℝ} (P i : ℕ) (hs : 0 ≤ s) :
    0 ≤ w726018 g S hi s P i := by
  unfold w726018
  split_ifs
  · exact le_min (mul_nonneg g.w751549.le (Real.exp_pos _).le) (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem w268120 (g : w566519) (S : v088177 g) (hi s : ℝ) (P : ℕ) {w056814 : ℝ} (hs : 0 ≤ s)
    (w106705 : 0 < w056814) (m : ℕ) (μ : ℝ) :
    w775606 g S hi s P w056814 1 m μ ≤ w775606 g S hi s P w056814 0 m μ ∧
      w775606 g S hi s P w056814 0 (m + 1) μ ≤ w775606 g S hi s P w056814 1 m μ := by
  by_cases hμ : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i, w838541, w494011⟩ := hμ
    rw [w378446 g S hi s P w056814 1 w838541 w494011 m, w378446 g S hi s P w056814 0 w838541 w494011 m,
      w378446 g S hi s P w056814 0 w838541 w494011 (m + 1)]
    have hq : 0 ≤ w726018 g S hi s P i / w056814 := div_nonneg (w010013 g S hi P i hs) w106705.le
    refine ⟨?_, ?_⟩
    · apply Real.toNNReal_le_toNNReal
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.f i - (m + 1) ≤ S.f i - (m + 0) by omega)) hq
    · simp only [add_zero, le_refl]
  · push Not at hμ
    simp only [w140978 g S hi s P w056814 _ hμ, le_refl, and_self]

theorem w453378 {K : Type} [Field K] {W : w058570 K} (c : Core W) {ι : Type}
    (s : Finset ι) (u : ι → c.W'.M.F) : c.v133105 (w381257 s u) = w381257 s fun i => c.v133105 (u i) := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => simp [c.w272226]
  | cons x l ih => simp [c.w046540, ih]

theorem w850964 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {ι : Type}
    (s : Finset ι) {u : ι → X} (h : ∀ i, u i = 0) : w381257 s u = 0 := by
  unfold w381257
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

theorem w315236 (w : w178017) (P : Nat.Primes) (n : ℕ) {τ σ : Type} [Fintype τ]
    [DecidableEq τ] [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ k, w849085 n (a k)) {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun ω k => E k ω) :
    (w381257 Finset.univ fun t => w.v439092 P n (a (e t)) (E (e t))) =
      w381257 Finset.univ fun k => w.v439092 P n (a k) (E k) := by
  by_cases hP : 7 ≤ (P : ℕ)
  · have hc : ∀ k, w.v439092 P n (a k) (E k) = (w.core P).v133105 (w255659 (w.sys P hP) n (a k) (E k)) := by
      intro k
      simp [w178017.v439092, hP]
    simp only [hc]
    rw [← w453378, ← w453378]
    congr 1
    obtain ⟨ℒ, w900957, hmem, -, -⟩ := (w.sys P hP).w500293 hE
    have hu : ∀ k, w255659 (w.sys P hP) n (a k) (E k) ∈ ℒ := fun k => hmem k _ (Cone.w616143 _ (ha k))
    rw [← Finset.map_univ_equiv e, w368836.w200271 w900957 e.toEmbedding (fun i _ => hu _)]
    rfl
  · have hc : ∀ k, w.v439092 P n (a k) (E k) = 0 := by
      intro k
      simp [w178017.v439092, hP]
    rw [w850964 _ (fun t => hc (e t)), w850964 _ hc]

theorem w779773 (w : w178017) (sc : w816080) {τ σ : Type} [Fintype τ] [DecidableEq τ]
    [Fintype σ] [DecidableEq σ] (e : τ ≃ σ) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, w849085 sc.n (a k))
    {V : σ → w131897 → ℤ} {x : w.A.M.F} (h : w.w937997 sc a V x) :
    w.w937997 sc (fun t => a (e t)) (fun t => V (e t)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, v052466.w953472.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E w904687 w655835
  have w745764 : w369767 fun ω k => E (e.symm k) ω := w369767.v182645 w904687 e.symm.injective
  have hp' : ∀ k, v780494 (fun ω => E (e.symm k) ω ≠ w398963 _ (V k) ω) ≤ sc.τ := by
    intro k
    have := w655835 (e.symm k)
    simpa only [Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e.symm k)) w745764 hp'
  have hb := w315236 w P sc.n e ha w745764
  simp only [Equiv.symm_apply_apply] at hb
  rw [hb]
  exact hd

theorem w605293 {w166199 w073512 : ℕ} [NeZero w166199] [NeZero w073512] {X : w131897 → ZMod w166199} {Y : w131897 → ZMod w073512}
    (h : w369767 (v908891 X Y)) (P : ℕ) {τ : ℝ} (h4 : 4 * (P : ℝ) * w073512 ≤ τ * w166199) :
    v780494 (fun ω => w136914 (fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod w166199)) ω ≠ w136914 X ω + (-(P : ℤ)) * w136914 Y ω) ≤
      τ / 4 := by
  obtain ⟨hX, -, hXY⟩ := w250976.1 h
  have hi : Indep X (fun ω => -(P : ℤ) * w136914 Y ω) :=
    hXY.mono (w063112.w656511 X) (w063112.w733382 Y (fun y => -(P : ℤ) * ((y.val : ℕ) : ℤ)))
  have hm : ∀ ω, |(((fun ω => -(P : ℤ) * w136914 Y ω) ω : ℤ) : ℝ)| ≤ (P : ℝ) * w073512 := by
    intro ω
    have w573381 : ((Y ω).val : ℝ) < w073512 := by exact_mod_cast ZMod.val_lt (Y ω)
    simp only [w136914]
    push_cast
    rw [abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left w573381.le (Nat.cast_nonneg _)
  have hw := w357961.w080701.w401992 hX hi hm
  have w800729 : v156606 X (fun ω => -(P : ℤ) * w136914 Y ω) = fun ω => X ω - ((P * (Y ω).val : ℕ) : ZMod w166199) := by
    funext ω
    simp only [v156606, w136914]
    push_cast
    ring
  rw [w800729] at hw
  refine hw.trans ?_
  have hq : (0 : ℝ) < w166199 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne w166199)
  rw [div_le_iff₀ hq]
  linarith

def w343640 {σ : Type} (w166199 w073512 : σ → ℕ) : σ ⊕ σ → ℕ := Sum.elim w166199 w073512

def w730396 {σ : Type} [DecidableEq σ] {w166199 w073512 : σ → ℕ} (P : ℕ) (A : Finset σ) (U : ∀ α, w131897 → ZMod (w166199 α))
    (w249891 : ∀ α, w131897 → ZMod (w073512 α)) : ∀ k : σ ⊕ σ, w131897 → ZMod (w343640 w166199 w073512 k)
  | .inl β => if β ∈ A then (fun ω => U β ω - ((P * (w249891 β ω).val : ℕ) : ZMod (w166199 β))) else U β
  | .inr β => w249891 β

def w395880 {σ : Type} [DecidableEq σ] (α : σ) :
    Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) ≃ σ ⊕ σ where
  toFun o := match o with
    | none => .inl α
    | some (.inl k) => k.1
    | some (.inr _) => .inr α
  invFun k := if h : k = .inl α then none else if h' : k = .inr α then some (.inr ()) else some (.inl ⟨k, h, h'⟩)
  left_inv o := by
    rcases o with _ | ⟨⟨k, h1, h2⟩⟩ | ⟨⟨⟩⟩ <;> simp [*]
  right_inv k := by
    by_cases h : k = .inl α
    · subst h; simp
    by_cases h' : k = .inr α
    · subst h'; simp
    simp [h, h']

end w883580.w775997
