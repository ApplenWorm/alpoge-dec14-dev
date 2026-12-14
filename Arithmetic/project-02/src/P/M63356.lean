module

public import P.M68977
public import P.M61676

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

theorem w722204 {n : ℕ} (hn : 0 < n) (t : ℝ≥0) (f : ℕ → ℝ) :
    ∑ j : Fin n, (top n t j : ℝ) * f j = t * f (n - 1) := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · rw [top, ite_eq_left (by simp only; omega)]
  · intro j _ hj
    rw [top, ite_eq_right fun h => hj (Fin.ext (by simp only; omega)), NNReal.coe_zero, zero_mul]
  · simp
theorem w193624 {n : ℕ} (κ : ℝ) (t : ℝ≥0) : v296260 n κ (top n t) = t * (n * κ) := by
  cases n with
  | zero => simp [v296260]
  | succ m => simpa [v296260, mul_assoc] using w722204 m.succ_pos t fun j => (j + 1) * κ
theorem w683471 {n l : ℕ} (a : Fin n → ℝ≥0) (h : n ≤ l) : w499190 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)
theorem w865163 {n : ℕ} (a : Fin n → ℝ≥0) (l : Fin n) : w499190 a l = a l + w499190 a (l + 1) := by
  rw [w499190, w499190, ← Finset.sum_ite_eq_of_mem' Finset.univ l a (Finset.mem_univ l), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp
theorem w246466 {n : ℕ} (a a' : Fin n → ℝ≥0) (l : ℕ) : w499190 (a + a') l = w499190 a l + w499190 a' l := by
  rw [w499190, w499190, w499190, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
theorem w697282 (n : ℕ) (t : ℝ≥0) (l : ℕ) : w499190 (top n t) l ≤ t := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [w499190]
  · refine (Finset.sum_le_sum fun j _ => ite_le_sup _ _ _).trans (le_of_eq (NNReal.eq ?_))
    simpa using w722204 hn t fun _ => 1
theorem w390248 (n i : ℕ) : wt n (i + 1) = wt n i + top n 1 := by
  funext j
  simp only [wt, top, Pi.add_apply]
  split_ifs <;> simp
theorem w194017 (n i : ℕ) : w004246 (wt n (i + 1)) (wt n i) := fun l => by
  have up : ∀ l, w499190 (wt n (i + 1)) l ≤ w499190 (wt n i) l + 1 := fun l => by
    rw [w390248, w246466]
    exact add_le_add le_rfl (w697282 n 1 l)
  refine ⟨?_, up l, ?_⟩
  · rw [w390248, w246466]
    exact le_self_add
  · rcases lt_or_ge (l + 1) n with h | h
    · have := w865163 (wt n i) ⟨l, by omega⟩
      rw [wt, ite_eq_right h.ne, add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [w683471 _ h]
      exact zero_le
theorem w211882 {σ : Type} [Fintype σ] [DecidableEq σ] (n : ℕ) (κ : ℝ) (f g : σ × Fin n → ℝ) :
    ∑ p, ∑ q, f p * v376252 σ n κ p q * g q =
      ∑ α, ∑ j : Fin n, ∑ j' : Fin n, f (α, j) * g (α, j') * ((min (j : ℕ) j' + 1) * κ) := by
  simp only [Fintype.sum_prod_type, v376252, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_right_comm (f _)]
theorem w950668 (m : ℕ) : ∑ j ∈ Finset.range m, ∑ j' ∈ Finset.range m, ((min j j' : ℕ) + 1 : ℝ) =
    m * (m + 1) * (2 * m + 1) / 6 := by
  have side : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = m * (m + 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have row : ∑ j ∈ Finset.range m, ((min j m : ℕ) + 1 : ℝ) = m * (m + 1) / 2 := by
      rw [← side]
      exact Finset.sum_congr rfl fun j hj => by rw [min_eq_left (Finset.mem_range.1 hj).le]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib (g := fun j => ((min j m : ℕ) + 1 : ℝ)), ih, row,
      min_comm m, min_self]
    push_cast
    ring
theorem w499516 (n i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((wt n i j : ℝ) - top n i j) * (wt n i j' - top n i j') * (min (j : ℕ) j' + 1) ≤ n ^ 3 / 3 := by
  cases n with
  | zero => simp
  | succ m =>
    have last : (wt (m + 1) i (Fin.last m) : ℝ) - top (m + 1) i (Fin.last m) = 0 := by simp [wt, top]
    have init : ∀ j : Fin m, (wt (m + 1) i j.castSucc : ℝ) - top (m + 1) i j.castSucc = 1 := fun j => by
      simp [wt, top, j.2.ne]
    simp only [Fin.sum_univ_castSucc, last, init, Fin.val_castSucc, mul_zero, zero_mul, add_zero, one_mul,
      Finset.sum_const_zero]
    have := w950668 m
    simp only [Finset.sum_range] at this
    rw [this]
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    push_cast
    nlinarith [mul_nonneg hm hm]

namespace w678855
variable {R : w913560} (W : w678855 R)
def w889322 {σ : Type} [Fintype σ] (R : w913560) (Z : σ → w453644) : Prop := (∀ α, ∃ z, R.v322820 (Z α) z) ∧ R.w212643 Z
variable {σ τ : Type} [Fintype σ] [Fintype τ] {Z : σ → w453644}
theorem w889322.w845256 {z} (h : R.v490046 Z z) : w889322 R Z := ⟨fun α => ⟨_, h.w905906 α⟩, h.w519313⟩
theorem w889322.v807956 (h : w889322 R Z) (α i) : Loc (Z α i) := (h.1 α).elim fun _ hz => hz.1 () i
theorem w889322.comp (h : w889322 R Z) (e : τ ↪ σ) : w889322 R (Z ∘ e) := ⟨fun β => h.1 (e β), h.2.comp h.v807956 e⟩
theorem w889322.w381272 [DecidableEq σ] (h : w889322 R Z) {α γ : σ} (w713276 : α ≠ γ) {β χ : v998482} (hβ : R.v860484 β)
    (h0 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0) (hs : ∃ z, R.v322820 (β • Z α + χ • Z γ) z) :
    w889322 R (Function.update Z α (β • Z α + χ • Z γ)) := by
  refine ⟨fun δ => ?_, h.2.w381272 h.v807956 w713276 hβ h0⟩
  by_cases hδ : δ = α
  · rwa [hδ, Function.update_self]
  · rw [Function.update_of_ne hδ]
    exact h.1 δ
theorem w834850 (g : w675311) : g • (0 : W.X) = 0 := by
  rw [← w593988.zero_smul' (0 : W.X), W.w953400, w593988.zero_smul', w593988.zero_smul']
theorem w926535 (g : w675311) (x y : W.X) : dist (g • x) (g • y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w593988.w375710, w593988.w375710, W.w446982, W.w446982, W.w446982]
theorem w419600 (h : w889322 R Z) : W.K Z 0 = 0 := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  rw [← hc, c.w551830]
theorem w648077 (h : w889322 R Z) (a b) : W.K Z (a + b) = W.K Z a ⊞ W.K Z b := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  rw [← hc, c.w952185]
theorem w340089 (h : w889322 R Z) (t : ℝ≥0) (a) : W.K Z (t • a) = t • W.K Z a := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  rw [← hc, c.w872667]
theorem w152492 (h : w889322 R Z) (a b) : w530770 (W.K Z a) (W.K Z b) =
    ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n, (a (α, j) : ℝ) * b (α, j') * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  rw [← hc, c.w538123, w211882]
theorem w526279 (h : w889322 R Z) (a b) : dist (W.K Z a) (W.K Z b) ^ 2 = ∑ α, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    ((a (α, j) : ℝ) - b (α, j)) * (a (α, j') - b (α, j')) * ((min (j : ℕ) j' + 1) * W.κ) := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  rw [← hc, c.w350101, w211882]
theorem w006044 (h : w889322 R Z) : Continuous (W.K Z) := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  exact hc ▸ c.w395322
theorem w460050 (h : w889322 R Z) (e : τ ≃ σ) (a) : W.K (Z ∘ e) (fun p => a (e p.1, p.2)) = W.K Z a :=
  (W.w273594 Z e.toEmbedding a h.1 h.2 fun p hp => absurd (e.surjective p.1) hp).symm
theorem w800217 {Z' : σ → w453644} (h : w889322 R Z) (h' : w889322 R Z') (a) (e : ∀ α, (∃ j, a (α, j) ≠ 0) → Z α = Z' α) :
    W.K Z a = W.K Z' a := by
  classical
  let i : {α // ∃ j, a (α, j) ≠ 0} ↪ σ := Function.Embedding.subtype _
  have off : ∀ p, p.1 ∉ Set.range i → a p = 0 := fun p hp => by
    by_contra w713276
    exact hp ⟨⟨p.1, p.2, w713276⟩, rfl⟩
  rw [W.w273594 Z i a h.1 h.2 off, W.w273594 Z' i a h'.1 h'.2 off]
  exact congrArg (W.K · _) (funext fun α => e α α.2)
theorem w028864 [DecidableEq σ] (h : w889322 R Z) (α : σ) (y : Fin R.n → ℝ≥0) :
    W.K Z (fun p => if p.1 = α then y p.2 else 0) = W.K (fun _ : Unit => Z α) fun p => y p.2 := by
  rw [W.w273594 Z ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ h.1 h.2 fun p hp => ite_eq_right fun e => hp ⟨(), e.symm⟩]
  exact congrArg (W.K _) (funext fun p => ite_eq_left rfl)
theorem w500686 {X Y : w453644} (h : w889322 R ![X, Y]) (a : Fin 2 × Fin R.n → ℝ≥0) : W.K ![X, Y] a =
    W.K (fun _ : Unit => X) (fun p => a (0, p.2)) ⊞ W.K (fun _ : Unit => Y) fun p => a (1, p.2) := by
  have split : a = (fun p => if p.1 = 0 then a (0, p.2) else 0) + fun p => if p.1 = 1 then a (1, p.2) else 0 := by
    funext ⟨α, j⟩
    fin_cases α <;> simp
  conv_lhs => rw [split]
  rw [W.w648077 h, W.w028864 h 0 fun j => a (0, j), W.w028864 h 1 fun j => a (1, j)]
  rfl
theorem w177956 {X z} (h : R.v322820 X z) (t : ℝ≥0) : W.ζ t X = t • W.ζ 1 X := by
  rw [ζ, ζ, ← W.w340089 (w889322.w845256 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [top]
theorem w739833 (h : w889322 R Z) (a) (α : σ) : w530770 (W.K Z a) (W.ζ 1 (Z α)) = v296260 R.n W.κ fun j => a (α, j) := by
  classical
  rw [ζ, ← W.w028864 h α (top R.n 1), W.w152492 h, Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have last := w722204 j.pos 1 fun j' => ((min (j : ℕ) j' : ℕ) + 1) * W.κ
  rw [min_eq_left (by omega), NNReal.coe_one, one_mul] at last
  simp only [ite_true, mul_assoc, ← Finset.mul_sum, last]
theorem w818913 {X z} (h : R.v322820 X z) (t : ℝ≥0) : w225675 (W.ζ t X) = t * √W.w020316 := by
  have one : w225675 (W.ζ 1 X) ^ 2 = W.w020316 := by
    rw [w593988.w803044]
    exact (W.w739833 (w889322.w845256 h) _ ()).trans ((w193624 _ _).trans (one_mul _))
  rw [W.w177956 h, w593988.w889675, ← one, Real.sqrt_sq dist_nonneg]
theorem w417725 (x y : W.X) : W.D (x ⊞ y) ≤ W.D x + W.D y := by
  have := W.col (ι := Empty) (fun a => a.elim) (fun a => a.elim) x y (fun a => a.elim) fun a => a.elim
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at this
  linarith
theorem w379477 : W.D 0 = 0 := by
  rw [← w593988.zero_smul' (0 : W.X), W.w179796, NNReal.coe_zero, zero_mul]
theorem w122147 {z : σ → ℕ → ℝ} (h : ∀ α, R.v322820 (Z α) (z α)) (hi : R.w212643 Z) (a) :
    W.D (W.K Z a) ≤ ∑ α, v296260 R.n W.κ (fun j => a (α, j)) * R.v115716 (z α) := by
  classical
  have w512847 : w889322 R Z := ⟨fun α => ⟨_, h α⟩, hi⟩
  have part : ∀ s : Finset σ, W.D (W.K Z fun p => if p.1 ∈ s then a p else 0) ≤
      ∑ α ∈ s, v296260 R.n W.κ (fun j => a (α, j)) * R.v115716 (z α) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ((congrArg W.D (W.w419600 w512847)).trans W.w379477).le
    | insert α s hα ih =>
      have split : (fun p : σ × Fin R.n => if p.1 ∈ insert α s then a p else 0) =
          (fun p => if p.1 = α then a (α, p.2) else 0) + fun p => if p.1 ∈ s then a p else 0 := by
        funext ⟨β, j⟩
        by_cases hβ : β = α <;> simp [hβ, hα]
      rw [split, W.w648077 w512847, W.w028864 w512847 α fun j => a (α, j), Finset.sum_insert hα]
      exact (W.w417725 _ _).trans (add_le_add (W.w273746 _ _ (fun j => a (α, j)) (h α)) ih)
  simpa using part Finset.univ
theorem v308409 {Z' : σ → w453644} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i)) (hl : R.w294322 Z Z') :
    ∃ g : w675311, ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ),
      (∀ γ, ∃ y, R.v322820 (fun i ω => f γ i fun α => Z α i ω) y) → ∀ a,
      g • W.K (fun γ i ω => f γ i fun α => Z α i ω) a = W.K (fun γ i ω => f γ i fun α => Z' α i ω) a := by
  obtain ⟨g, hg⟩ := w913560.w334142 l l' hl
  refine ⟨g, fun f hf a => ?_⟩
  rw [W.w802798 _ g a hf]
  exact W.w098475 _ _ a (fun γ => (hf γ).imp fun _ hy => hy.smul g)
    (fun γ i => (w080701.Loc.v361912 fun α => l' α i).comp (f γ i)) fun γ => w913560.w327375.comp hg (f γ)
end w678855

end w357961.w075803
