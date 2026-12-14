module

public import P.M18135
public import P.M10509

@[expose] public section

namespace w920300.v850939

open Real MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

structure w092416 (Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ) : Prop where
  sum_left : ∀ {ι : Type} (s : Finset ι) (f : ι → G → ℝ → ℝ) (g : G → ℝ → ℝ),
    (∀ i ∈ s, w733139 (f i)) → w733139 g → Φ (∑ i ∈ s, f i) g = ∑ i ∈ s, Φ (f i) g
  sum_right : ∀ {ι : Type} (s : Finset ι) (f : G → ℝ → ℝ) (g : ι → G → ℝ → ℝ),
    w733139 f → (∀ i ∈ s, w733139 (g i)) → Φ f (∑ i ∈ s, g i) = ∑ i ∈ s, Φ f (g i)
  smul_left : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ (c • f) g = c * Φ f g
  smul_right : ∀ (c : ℝ) (f g : G → ℝ → ℝ), Φ f (c • g) = c * Φ f g

theorem w046985 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) : w092416 (w289877 sh K0 T) :=
  ⟨fun s f _ hf hg => w440874 sh K0 T s f hf hg,
    fun s _ g hf hg => w285493 sh K0 T s hf g hg,
    w872187 sh K0 T, w440045 sh K0 T⟩

theorem w879571 (T : ℝ) :
    w092416 (fun f g : G → ℝ → ℝ => w917169 T f * v296260 T g) := by
  refine ⟨fun s f g hf _ => ?_, fun s f g _ hg => ?_, fun c f g => ?_, fun c f g => ?_⟩
  · simp only [w737217 T s f hf, Finset.sum_mul]
  · simp only [w876153 T s g hg, Finset.mul_sum]
  · simp only [w429581, mul_assoc]
  · simp only [w038246]
    ring

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def w129332 (X : F → G → ℝ → ℝ) : G → ℝ → ℝ :=
  (Fintype.card F : ℝ)⁻¹ • ∑ u, X u

noncomputable def w399389 (e : ι → F) (X : ι → F → G → ℝ → ℝ) (w085426 : F × F) : G → ℝ → ℝ :=
  ∑ i, X i (w085426.1 * e i + w085426.2)

noncomputable def w701366 (Φ : F × F → ℝ) : ℝ :=
  ((Fintype.card F : ℝ)⁻¹) ^ 2 * ∑ w085426, Φ w085426

theorem w018348 {Φ : (G → ℝ → ℝ) → (G → ℝ → ℝ) → ℝ} (hΦ : w092416 Φ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, w733139 (X i u)) :
    w701366 (fun w085426 => Φ (w399389 e X w085426) (w399389 e X w085426)) =
      Φ (∑ i, w129332 (X i)) (∑ i, w129332 (X i)) - ∑ i, Φ (w129332 (X i)) (w129332 (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, Φ (X i u) (X i u) := by
  classical
  set c : ℝ := (Fintype.card F : ℝ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast Fintype.card_ne_zero
  have hY : ∀ w085426 : F × F, ∀ i, w733139 (X i (w085426.1 * e i + w085426.2)) := fun w085426 i => hX _ _
  have hm : ∀ i, w733139 (w129332 (X i)) := fun i =>
    (w504507 Finset.univ (X i) fun u _ => hX i u).smul _
  have w354342 : ∀ w085426 : F × F, Φ (w399389 e X w085426) (w399389 e X w085426) =
      ∑ i, ∑ j, Φ (X i (w085426.1 * e i + w085426.2)) (X j (w085426.1 * e j + w085426.2)) := by
    intro w085426
    unfold w399389
    rw [hΦ.sum_left _ _ _ (fun i _ => hY w085426 i) (w504507 _ _ fun j _ => hY w085426 j)]
    exact Finset.sum_congr rfl fun i _ =>
      hΦ.sum_right _ _ _ (hY w085426 i) (fun j _ => hY w085426 j)
  have hmm : ∀ i j, Φ (w129332 (X i)) (w129332 (X j)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) := by
    intro i j
    unfold w129332
    rw [hΦ.smul_left, hΦ.smul_right,
      hΦ.sum_left _ _ _ (fun u _ => hX i u) (w504507 _ _ fun v _ => hX j v),
      Finset.sum_congr rfl fun u _ =>
        hΦ.sum_right Finset.univ (X i u) (X j) (hX i u) fun v _ => hX j v]
    ring
  have hsum : Φ (∑ i, w129332 (X i)) (∑ i, w129332 (X i)) =
      ∑ i, ∑ j, Φ (w129332 (X i)) (w129332 (X j)) := by
    rw [hΦ.sum_left _ _ _ (fun i _ => hm i) (w504507 _ _ fun j _ => hm j)]
    exact Finset.sum_congr rfl fun i _ => hΦ.sum_right _ _ _ (hm i) (fun j _ => hm j)
  unfold w701366
  simp only [w354342]
  rw [w287726 e he (fun i j u v => Φ (X i u) (X j v)), hsum]
  simp only [hmm]
  conv_lhs => rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [Finset.mul_sum]
  have key : ∀ j, c⁻¹ ^ 2 * (if i = j then c * ∑ u, Φ (X i u) (X i u)
      else ∑ u, ∑ v, Φ (X i u) (X j v)) =
      c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) +
        (if i = j then c⁻¹ * ∑ u, Φ (X i u) (X i u) -
          c⁻¹ * c⁻¹ * ∑ u, ∑ v, Φ (X i u) (X j v) else 0) := by
    intro j
    split_ifs
    · field_simp
      ring
    · ring
  rw [Finset.sum_congr rfl fun j _ => key j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem w415975 {X : F → G → ℝ → ℝ} {A w : ℝ}
    (hA : ∀ u τ v, X u τ v ≠ 0 → A ≤ v ∧ v < A + w) (τ : G) (v : ℝ)
    (h : w129332 X τ v ≠ 0) : A ≤ v ∧ v < A + w := by
  have h' : ∑ u, X u τ v ≠ 0 := by
    intro h0
    apply h
    simp [w129332, Finset.sum_apply, h0]
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  exact hA u τ v hu

theorem w376045 (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) (e : ι → F)
    (he : Function.Injective e) (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, w733139 (X i u)) {w : ℝ}
    (hw : w ≤ Real.log 2)
    (hA : ∀ i, ∃ A : ℝ, ∀ u τ v, X i u τ v ≠ 0 → A ≤ v ∧ v < A + w) :
    w701366 (fun w085426 => w920300.w417772 sh K0 T (w399389 e X w085426)) =
      w920300.w417772 sh K0 T (∑ i, w129332 (X i)) := by
  simp only [w739900]
  rw [w018348 (w046985 sh K0 T) e he X hX]
  have h1 : ∀ i, w289877 sh K0 T (w129332 (X i)) (w129332 (X i)) = 0 := fun i => by
    obtain ⟨A, hA⟩ := hA i
    exact w904759 sh T hw (w415975 hA) (w415975 hA)
  have h2 : ∀ i u, w289877 sh K0 T (X i u) (X i u) = 0 := fun i u => by
    obtain ⟨A, hA⟩ := hA i
    exact w904759 sh T hw (hA u) (hA u)
  simp [h1, h2]

theorem w812770 (T : ℝ) (hT : 0 ≤ T) (e : ι → F) (he : Function.Injective e)
    (X : ι → F → G → ℝ → ℝ) (hX : ∀ i u, w733139 (X i u)) (hpos : ∀ i u τ v, 0 ≤ X i u τ v) :
    w701366 (fun w085426 => w917169 T (w399389 e X w085426) * v296260 T (w399389 e X w085426)) ≤
      w917169 T (∑ i, w129332 (X i)) * v296260 T (∑ i, w129332 (X i)) +
        ∑ i, (Fintype.card F : ℝ)⁻¹ * ∑ u, w917169 T (X i u) * v296260 T (X i u) := by
  rw [w018348 (w879571 T) e he X hX]
  have hm : ∀ i τ v, 0 ≤ w129332 (X i) τ v := fun i τ v => by
    simp only [w129332, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => hpos i u τ v)
  have hd : 0 ≤ ∑ i, w917169 T (w129332 (X i)) * v296260 T (w129332 (X i)) := by
    refine Finset.sum_nonneg fun i _ => mul_nonneg ?_ ?_
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => mul_nonneg (hm i τ v) (Real.exp_pos _).le
    · exact Finset.sum_nonneg fun τ _ => intervalIntegral.integral_nonneg hT
        fun v _ => hm i τ v
  linarith

end w920300.v850939
