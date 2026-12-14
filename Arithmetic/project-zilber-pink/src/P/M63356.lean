module

public import P.M68977
public import P.M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

theorem w722204 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Fintype.sum_eq_single ⟨n - 1, by omega⟩ fun j hj => by
    have : (j : ℕ) + 1 ≠ n := fun e => hj (Fin.ext (by simp; omega))
    simp [top, this]]
  simp [top, Nat.sub_add_cancel hn]

theorem w193624 {n : ℕ} (κ : ℝ) (t : ℝ≥0) : v296260 n κ (top n t) = t * (n * κ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [v296260]
  · simp only [v296260, mul_assoc]
    rw [w722204 hn t fun j => ((j : ℝ) + 1) * κ]
    push_cast [Nat.cast_sub hn]
    ring

theorem w683471 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : w499190 a l = 0 :=
  Finset.sum_eq_zero fun j _ => by have := j.isLt; simp only [ite_eq_right_iff]; omega

theorem w865163 {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : w499190 a l = a l + w499190 a (l + 1) := by
  simp only [w499190, ← Fintype.sum_ite_eq' l a, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem w246466 {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : w499190 (a + a') l = w499190 a l + w499190 a' l := by
  simp only [w499190, Pi.add_apply, ← Finset.sum_add_distrib, ite_add_zero]

private theorem w571449 {n : ℕ} (a : Fin n → ℝ≥0) (l : ℕ) : w499190 a (l + 1) ≤ w499190 a l :=
  Finset.sum_le_sum fun j _ => by split_ifs <;> first | omega | simp

theorem w697282 (n : ℕ) (t : ℝ≥0) (l : ℕ) : w499190 (top n t) l ≤ t := by
  refine (Finset.sum_le_sum fun j _ => (ite_le_sup _ _ _).trans_eq (max_eq_left bot_le)).trans ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact_mod_cast (by simpa using w722204 hn t 1 : ∑ j : Fin n, (top n t j : ℝ) = t).le

theorem w390248 (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j; simp only [wt, top, Pi.add_apply]; split_ifs <;> simp

theorem w194017 (n i : ℕ) : w004246 (wt n (i + 1)) (wt n i) := by
  intro l
  simp only [w390248, w246466]
  refine ⟨le_self_add, add_le_add le_rfl (w697282 n 1 l), ?_⟩
  by_cases hl : l + 1 < n
  · have e := w865163 (wt n i) ⟨l, by omega⟩
    have h1 : wt n i ⟨l, by omega⟩ = 1 := by simp only [wt, ite_eq_right_iff]; omega
    simp only [h1] at e
    rw [e, add_comm 1]
    exact add_le_add le_rfl (w697282 n 1 _)
  · rw [w683471 (top n 1) (by omega : n ≤ l + 1), add_zero]
    exact w571449 _ _

theorem w211882 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * v376252 σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, v376252, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp [mul_right_comm]

theorem w950668 (m : ℕ) :
    ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have row (m : ℕ) : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]]
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j _ => Finset.sum_range_succ _ m,
      Finset.sum_add_distrib, ih, row m, Finset.sum_range_succ, min_self]
    simp only [min_comm m, row m]
    push_cast
    ring

theorem w499516 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤
      n ^ 3 / 3 := by
  have hc (j : Fin n) : ((wt n i j : ℝ) - top n i j) = if (j : ℕ) + 1 = n then 0 else 1 := by
    unfold wt top; split_ifs <;> simp
  simp only [hc]
  rcases n with _ | m
  · simp
  have w713276 (j : Fin m) : ¬ ((j : ℕ) + 1 = m + 1) := by have := j.isLt; omega
  simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, w713276, ite_false, ite_true,
    one_mul, mul_one, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
  have key := w950668 m
  simp only [Finset.sum_range] at key
  rw [key]
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hm hm]

namespace w678855
variable {R : w913560} (W : w678855 R)
def w889322 {σ : Type} [Fintype σ] (R : w913560) (Z : σ → w453644) : Prop :=
  (∀ α, ∃ z, R.v322820 (Z α) z) ∧ R.w212643 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → w453644}

theorem w889322.w845256 {z} (h : R.v490046 Z z) : w889322 R Z :=
  ⟨fun α => ⟨z α, h.w905906 α⟩, h.w519313⟩

theorem w889322.v807956 (h : w889322 R Z) (α i) : Loc (Z α i) :=
  (h.1 α).choose_spec.1 () i

theorem w889322.comp (h : w889322 R Z) (e : τ ↪ σ) : w889322 R (Z ∘ e) :=
  ⟨fun β => h.1 (e β), h.2.comp h.v807956 e⟩

theorem w889322.w381272 [DecidableEq σ] (h : w889322 R Z) {α γ : σ} (w713276 : α ≠ γ) {β χ : v998482} (hβ : R.v860484 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.v322820 (β • Z α + χ • Z γ) z) :
    w889322 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.w381272 h.v807956 w713276 hβ h0⟩
  by_cases hδ : δ = α
  · subst hδ
    simpa using hs
  · rw [Function.update_of_ne hδ]
    exact h.1 δ

theorem w834850 (g : w675311) : g • (0 : W.X) = 0 := by
  simpa [w593988.zero_smul'] using W.w953400 g 0 0

theorem w926535 (g : w675311) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w593988.w375710, w593988.w375710, W.w446982, W.w446982,
    W.w446982]

theorem w648077 (h : w889322 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  exact hc ▸ c.w952185 a b

theorem w340089 (h : w889322 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  exact hc ▸ c.w872667 t a

theorem w419600 (h : w889322 R Z) : W.K Z 0 = 0 := by
  simpa [w593988.zero_smul'] using W.w340089 h 0 0

theorem w152492 (h : w889322 R Z) (a b) : w530770 (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  rw [← hc, c.w538123, w211882]

theorem w526279 (h : w889322 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n,
    ∑ j' : Fin R.n,
      ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  rw [← hc, c.w350101, w211882]

theorem w006044 (h : w889322 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  exact hc ▸ c.w395322

theorem w460050 (h : w889322 R Z) (e : τ ≃ σ) (a) :
    W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.w273594 Z e.toEmbedding a h.1 h.2 fun p hp => absurd ⟨e.symm p.1, by simp⟩ hp).symm

theorem w800217 {Z' : σ → w453644} (h : w889322 R Z) (h' : w889322 R Z') (a)
    (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) : W.K Z a = W.K Z' a := by
  classical
  let ι : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have w573381 (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : a p = 0 :=
    by_contra fun w713276 => hp ⟨⟨p.1, p.2, w713276⟩, rfl⟩
  rw [W.w273594 Z ι a h.1 h.2 w573381, W.w273594 Z' ι a h'.1 h'.2 w573381,
    show Z ∘ ι = Z' ∘ ι from funext fun α => e α.1 α.2]

theorem w028864 [DecidableEq σ] (h : w889322 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  let ι : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have w573381 (p : σ × Fin R.n) (hp : p.1 ∉ Set.range ι) : (if p.1 = α then y p.2 else 0) = 0 :=
    ite_eq_right_iff.2 fun hα => absurd ⟨(), hα.symm⟩ hp
  rw [W.w273594 Z ι _ h.1 h.2 w573381]
  exact congrArg (W.K _) (funext fun p => ite_eq_left_iff.2 fun hα => absurd rfl hα)

theorem w500686 {X Y : w453644} (h : w889322 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) :=
  by
  have hs : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) +
      fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨i, j⟩; fin_cases i <;> simp
  conv_lhs => rw [hs]
  rw [W.w648077 h, W.w028864 h 0 fun j => a (0, j), W.w028864 h 1 fun j => a (1, j)]
  rfl

theorem w177956 {X z} (h : R.v322820 X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [w678855.ζ, w678855.ζ, ← W.w340089 (w889322.w845256 (z := fun _ => z) h)]
  congr 1; funext p; simp [top]

theorem w739833 (h : w889322 R Z) (a) (α : σ) :
    w530770 (W.K Z a) (W.ζ 1 (Z α)) = v296260 R.n W.κ fun j => a (α, j) := by
  classical
  rw [w678855.ζ, ← W.w028864 h α (top R.n 1), W.w152492 h, Fintype.sum_eq_single α fun β hβ => by
    simp [hβ]]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn : 0 < R.n := j.pos
  rw [Fintype.sum_eq_single ⟨R.n - 1, by omega⟩ fun j' hj' => by
    have : (j' : ℕ) + 1 ≠ R.n := fun e => hj' (Fin.ext (by simp; omega))
    simp [top, this]]
  have hm : min (j : ℕ) (R.n - 1) = j := min_eq_left (by omega)
  simp [top, Nat.sub_add_cancel hn, hm, mul_assoc]

theorem w818913 {X z} (h : R.v322820 X z) (t : ℝ≥0) : w225675 (W.ζ t X) = t * √W.w020316 := by
  have h2 : w225675 (W.ζ 1 X) ^ 2 = W.w020316 := by
    rw [w593988.w803044]
    have := W.w739833 (w889322.w845256 (z := fun _ => z) h) (fun p => top R.n 1 p.2) ()
    simp only [w193624, NNReal.coe_one, one_mul] at this
    exact this
  rw [W.w177956 h, w593988.w889675, ← h2, Real.sqrt_sq dist_nonneg]

theorem w417725 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) Empty.elim (fun e => e.elim) x y (fun e => e.elim)
    (by intro e; exact e.elim)
  simp at this
  linarith

theorem w379477 : W.D 0 = 0 := by
  simpa [w593988.zero_smul'] using W.w179796 0 0

theorem w122147 {z : σ → ℕ → ℝ} (h : ∀ α, R.v322820 (Z α) (z α)) (hi : R.w212643 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, v296260 R.n W.κ (fun j => a (α, j)) * R.v115716 (z α) := by
  classical
  have hf : w889322 R Z := ⟨fun α => ⟨z α, h α⟩, hi⟩
  let b : σ → σ × Fin R.n → ℝ≥0 := fun α p => if p.1 = α then a (α, p.2) else 0
  have hs (s : Finset σ) : W.D (W.K Z (∑ α ∈ s, b α)) ≤ ∑ α ∈ s, W.D (W.K Z (b α)) := by
    refine Finset.induction_on s (by simp [W.w419600 hf, W.w379477]) ?_
    intro β s hβ ih
    rw [Finset.sum_insert hβ, Finset.sum_insert hβ, W.w648077 hf]
    exact (W.w417725 _ _).trans (add_le_add le_rfl ih)
  have ha : a = ∑ α, b α := by
    funext p; simp [b, Finset.sum_apply]
  calc W.D (W.K Z a) = W.D (W.K Z (∑ α, b α)) := by rw [← ha]
    _ ≤ _ := hs _
    _ ≤ _ := Finset.sum_le_sum fun α _ =>
      (congrArg W.D (W.w028864 hf α fun j => a (α, j))).trans_le
        (W.w273746 (Z α) (z α) (fun j => a (α, j)) (h α))

theorem v308409 {Z' : σ → w453644} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.w294322 Z Z') :
    ∃ g : w675311, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.v322820 (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a =
        W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := w913560.w334142 l l' hl
  refine ⟨g, fun f hy a => ?_⟩
  rw [W.w802798 _ g a hy]
  refine W.w098475 _ _ a (fun γ => ?_) (fun γ i => (w080701.Loc.v361912 (l' · i)).comp (f γ i))
    fun γ => w913560.w327375.comp hg (f γ)
  obtain ⟨y, hy⟩ := hy γ
  exact ⟨y, w913560.v490046.smul hy g⟩

end w678855

end w357961.w075803
