import P.M18426
import P.M66921

open scoped NNReal BigOperators

noncomputable section

namespace w403962.w982958

open w357961 w357961.w075803 w903466

section Points

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
  {κ κ₁ : ℝ} {l : ℝ≥0} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w684230 {q : ℕ} [NeZero q] {E : σ → w131897 → ZMod q}
    (h : w369767 fun ω α => E α ω) (β : σ) : w369767 (E β) :=
  h.comp (w080701.w904530 (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β)
    fun c => ⟨fun _ => c, rfl⟩)

private theorem w716195 (hz : w216828 ζ κ κ₁ l) (E E' : σ → w131897 → ZMod (p ^ n))
    (a : σ × Fin n → ℝ≥0) (hE : w369767 fun ω α => E α ω) (w745764 : w369767 fun ω α => E' α ω)
    (s : Finset σ) :
    dist (ζ E fun x => if x.1 ∈ s then a x else 0) (ζ E' fun x => if x.1 ∈ s then a x else 0) ≤
      ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(w080701.H fun ω => E α ω - E' α ω) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty]
    let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
    rw [hz.sub E i _ hE fun _ _ => rfl, hz.sub E' i _ w745764 fun _ _ => rfl,
      Subsingleton.elim (E ∘ i) (E' ∘ i), dist_self]
  | insert β s hβ ih =>
    let i : Unit ↪ σ := ⟨fun _ => β, fun _ _ _ => rfl⟩
    have hsplit : (fun x : σ × Fin n => if x.1 ∈ insert β s then a x else 0) =
        (fun x => if x.1 = β then a x else 0) + fun x => if x.1 ∈ s then a x else 0 := by
      funext x
      by_cases h : x.1 = β <;> simp [h, hβ]
    have w240005 : ∀ F : σ → w131897 → ZMod (p ^ n), (w369767 fun ω α => F α ω) →
        ζ F (fun x => if x.1 = β then a x else 0) = ζ (F ∘ i) fun x => a (β, x.2) := fun F hF => by
      rw [hz.sub F i _ hF fun x hx => ite_eq_right_iff.2 fun h => (hx ⟨(), h.symm⟩).elim]
      congr 1
      funext x
      exact ite_eq_left rfl
    rw [hsplit, hz.add E _ _ hE, hz.add E' _ _ w745764, Finset.sum_insert hβ, w240005 E hE,
      w240005 E' w745764]
    refine (w933315 _ _ _ _).trans (add_le_add ?_ ih)
    exact hz.mod (E β) (E' β) _ (w684230 hE β) (w684230 w745764 β)

end Points

def w864203 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → w226370) (P : Nat.Primes) (E E' : σ → w131897 → ZMod ((P : ℕ) ^ n)) (p p' : ℝ)
      (a : σ × Fin n → ℝ≥0),
    P ∈ S.w473136 → w239044 ((P : ℕ) ^ n) Z E p → w239044 ((P : ℕ) ^ n) Z E' p' → p + p' ≤ 1 / 2 →
    dist (S.w515110 P E a) (S.w515110 P E' a) ≤ (∑ x, (a x : ℝ)) * S.w565653 (p + p')

theorem w610964 : w864203 := by
  intro A d n S σ _ _ Z P E E' p p' a hP hE w745764 hpp
  have hp : 0 ≤ p + p' :=
    add_nonneg (MeasureTheory.measureReal_nonneg.trans hE.2)
      (MeasureTheory.measureReal_nonneg.trans w745764.2)
  have w463900 : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.w768481 := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.w535101 P hP).2 n.cast_nonneg
  have hH (α : σ) : w080701.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.w768481) :=
    (w812150 _ Z E E' p p' hE w745764 hpp α).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left w463900 hp))
  have h := w716195 (S.w026591 P hP) E E' a hE.1 w745764.1 Finset.univ
  simp only [Finset.mem_univ, ↓reduceIte] at h
  refine h.trans ?_
  rw [w361980.w565653, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_le_sum fun α _ => ?_
  rw [NNReal.coe_sum, show ∀ x y z : ℝ, 4 * (x * y) * z = y * (4 * x * z) by
    intros; ring]
  gcongr
  exact hH α

def w102807 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (P : Nat.Primes) (E : σ → w131897 → ZMod ((P : ℕ) ^ n)) (a b : σ × Fin n → ℝ≥0),
    P ∈ S.w473136 → w369767 (fun ω α => E α ω) →
    dist (S.w515110 P E a) (S.w515110 P E b) = w530450 S a b ∧ w225675 (S.w515110 P E a) = w530450 S a 0 ∧
      w530770 (S.w515110 P E a) (S.w515110 P E b) = w028521 S (fun x => (a x : ℝ)) fun x => (b x : ℝ)

section w178761

variable {A : v746865} {d : v622112 A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w025567 (S : w361980 d n) (u v : σ × Fin n → ℝ) :
    w028521 S (fun x => u x - v x) (fun x => u x - v x) =
      w028521 S u u - w028521 S u v - w028521 S v u + w028521 S v v := by
  simp only [w028521, sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem w116035 (S : w361980 d n) (c : σ × Fin n → ℝ) :
    w028521 S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.w963999
  simp only [w028521, v376252, Fintype.sum_prod_type, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  calc _ ≤ |c (α, j) * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * c (α, k)| := le_abs_self _
    _ = |c (α, j)| * ((((min (j : ℕ) k : ℕ) : ℝ) + 1) * S.κ) * |c (α, k)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    _ ≤ |c (α, j)| * (n * S.κ) * |c (α, k)| := by
      gcongr
      exact_mod_cast (min_le_left _ _).trans_lt j.isLt
    _ = _ := by ring

end w178761

theorem w509105 : w102807 := by
  intro A d n S σ _ _ P E a b hP hU
  have hip (u v : σ × Fin n → ℝ≥0) : w530770 (S.w515110 P E u) (S.w515110 P E v) =
      w028521 S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    (S.w026591 P hP).gram E u v hU
  have w254702 (u : σ × Fin n → ℝ≥0) : w225675 (S.w515110 P E u) ^ 2 =
      w028521 S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    rw [← hip, w903466.w530770, dist_self]
    ring
  have hdist : dist (S.w515110 P E a) (S.w515110 P E b) ^ 2 =
      w028521 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x := by
    rw [w025567, ← hip, ← hip, ← hip, ← hip, w903466.w530770, w903466.w530770, w903466.w530770, w903466.w530770,
      dist_self, dist_self, dist_comm (S.w515110 P E b)]
    ring
  refine ⟨?_, ?_, hip a b⟩
  · rw [w530450, ← hdist, Real.sqrt_sq dist_nonneg]
  · simp only [w530450, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [← w254702]
    exact (Real.sqrt_sq dist_nonneg).symm

def w394557 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a b : σ × Fin n → ℝ≥0),
    w530450 S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2

theorem w582192 : w394557 := by
  intro A d n S σ _ _ a b
  have := S.w963999
  rw [w530450, Real.sq_sqrt']
  exact max_le (w116035 S _) (by positivity)

def w095378 : Prop :=
  ∀ {A : v746865} {d : v622112 A} {n : ℕ} (S : w361980 d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (a : σ × Fin n → ℝ≥0), w644071 S (fun P E => S.w515110 P E a) ∧
      w644071 S fun P E => S.w530544 P E a

theorem w857399 : w095378 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.w026591 P hP).w163620 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨_, _, hz⟩ := (S.isExact P hP).zeta
  exact hz.w163620 E a g hU

end w403962.w982958
