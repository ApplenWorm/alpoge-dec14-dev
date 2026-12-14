module

public import P.M23431
public import P.M56691

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w773256
open v746865

variable {A : v746865} {ι κ μ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']

theorem w474359 {q : ℤ} (hq : q ≠ 0) (g : Matrix κ ι ℤ) : w522081 (q • g) = w522081 g := by
  simp [w522081, hq]

theorem w000010 (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : w522081 (g.submatrix f id) = w522081 g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem w798173 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    w522081 (Matrix.fromRows g g') = w522081 g + w522081 g' := by
  simp only [w522081, Fintype.sum_sum_type]; rfl

theorem w958395 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    w522081 (Matrix.fromBlocks g 0 0 g') = w522081 g + w522081 g' := by
  simp [w522081, Finset.card_filter, Fintype.sum_sum_type]
  congr!

theorem w272587 [DecidableEq ι] : w522081 (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have h (k : ι) : (Finset.univ.filter fun i => (1 : Matrix ι ι ℤ) k i ≠ 0) = {k} := by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [w522081, h, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two]
  simp

theorem w443840 [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec :=
  fun x y e => by simpa using e

structure v477383 (A : v746865) : Type 1 where
  {ι : Type}
  {κ₁ : Type}
  {κ₂ : Type}
  [fin : Fintype ι]
  [w342715 : Fintype κ₁]
  [w217880 : Fintype κ₂]
  S : A.M.Sub ι
  word : A.v968609 S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  R : ℕ
  one_le : 1 ≤ R
  bound : ∀ k i, (g k i).natAbs ≤ R
attribute [instance] v477383.fin v477383.w342715 v477383.w217880

namespace v477383
variable (p p' : v477383 A)

theorem w442883 : A.v968609 (w373349 p.g p.S) := w807091 _ p.word
def v674623 : v463352 A := v500975 p.S p.word
def v651399 : v463352 A :=
  v500975 (w771921 (w373349 p.g p.S)) (w807091 _ p.w442883) + v500975 (flat (w373349 p.g p.S)) (w258868 _ p.w442883)
def val : ℝ := A.v918804 p.g p.S + A.v918804 (w179921 p.κ₁ p.κ₂) (w373349 p.g p.S) - w322504.w553964 p.S * Real.log p.R - w522081 p.g

def v563462 (q : ℕ) (hq : 1 ≤ q) : v477383 A where
  S := p.S
  word := p.word
  g := (q : ℤ) • p.g
  inj x y h := p.inj (by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec] at h
    exact smul_right_injective _ (by omega) h)
  R := q * p.R
  one_le := Nat.mul_pos hq p.one_le
  bound k i := by
    rw [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left q (p.bound k i)

theorem w229100 (q : ℕ) (hq : 1 ≤ q) : (p.v563462 q hq).v651399 = p.v651399 := by
  have h : w373349 ((q : ℤ) • p.g) p.S = w373349 p.g p.S := w512942 (by omega) _ _
  exact congrArg₂ _ (w987675 (congrArg _ h) _ _) (w987675 (congrArg _ h) _ _)

theorem w255585 (q : ℕ) (hq : 1 ≤ q) : (p.v563462 q hq).val = p.val := by
  have hq' : (q : ℤ) ≠ 0 := by omega
  have hR := p.one_le
  change A.v918804 ((q : ℤ) • p.g) p.S + A.v918804 (w179921 p.κ₁ p.κ₂) (w373349 ((q : ℤ) • p.g) p.S) -
    w322504.w553964 p.S * Real.log (q * p.R : ℕ) - w522081 ((q : ℤ) • p.g) = _
  rw [w146162 hq p.inj p.word, w512942 hq', w474359 hq', Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity), val]
  ring

abbrev w581994 : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem w538768 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.w581994 p').symm id).mulVec := by
  intro x y h
  have h' : (Matrix.fromBlocks p.g 0 0 p'.g).mulVec x = (Matrix.fromBlocks p.g 0 0 p'.g).mulVec y :=
    (p.w581994 p').symm.surjective.injective_comp_right h
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h'
  rw [← Sum.elim_comp_inl_inr x, ← Sum.elim_comp_inl_inr y, p.inj (congrArg (· ∘ Sum.inl) h'),
    p'.inj (congrArg (· ∘ Sum.inr) h')]

def add (h : p'.R = p.R) : v477383 A where
  S := w550236 p.S p'.S
  word := w999643 p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.w581994 p').symm id
  inj := p.w538768 p'
  R := p.R
  one_le := p.one_le
  bound := by
    rintro ((k | k) | (k | k)) (i | i)
    exacts [p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _,
      p.bound _ _, Nat.zero_le _, Nat.zero_le _, h ▸ p'.bound _ _]

theorem w994105 (h : p'.R = p.R) :
    w373349 (p.add p' h).g (p.add p' h).S = v639631 (p.w581994 p') (w550236 (w373349 p.g p.S) (w373349 p'.g p'.S)) :=
  (w469532 _ _ _).trans (congrArg _ (w554318 _ _ _ _))

theorem w669186 (h : p'.R = p.R) : (p.add p' h).v651399 = p.v651399 + p'.v651399 := by
  rw [v651399, v651399, v651399, add_add_add_comm]
  refine congrArg₂ _ (w987675 ?_ _ _) (w987675 ?_ _ _)
  · rw [w994105]; exact w564133 _ _
  · rw [w994105]; exact w608468 _ _

theorem w085126 : w179921 (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (w179921 p.κ₁ p.κ₂) 0 0 (w179921 p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.w581994 p').symm := by
  ext (i | i) ((j | j) | (j | j)) <;> simp [w179921]
  all_goals congr 1; simp

theorem v854966 (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have h₁ : A.v918804 (p.add p' h).g (p.add p' h).S = A.v918804 p.g p.S + A.v918804 p'.g p'.S := by
    rw [← w103092 _ _ p.word p'.word, ← w166677 (.refl _) (p.w581994 p'), w096767]; rfl
  have h₂ : A.v918804 (w179921 _ _) (w373349 (p.add p' h).g (p.add p' h).S) =
      A.v918804 (w179921 _ _) (w373349 p.g p.S) + A.v918804 (w179921 _ _) (w373349 p'.g p'.S) := by
    rw [w994105, ← w103092 _ _ p.w442883 p'.w442883, ← w166677 (p.w581994 p') (.refl _), ← w085126]; rfl
  have h₃ : w322504.w553964 (p.add p' h).S = w322504.w553964 p.S + w322504.w553964 p'.S := w322504.w008455 _ _
  have h₄ : w522081 (p.add p' h).g = w522081 p.g + w522081 p'.g :=
    (w000010 _ _).trans (w958395 _ _)
  have h₅ : (p.add p' h).R = p.R := rfl
  rw [val, val, val, h₁, h₂, h₃, h₄, h₅, h]
  ring

end v477383

def v522024 (a b : v463352 A) (v : ℝ) : Prop := ∃ p : v477383 A, p.v674623 = a ∧ p.v651399 = b ∧ v ≤ p.val

theorem v522024.mono {a b : v463352 A} {v v' : ℝ} (h : v522024 a b v) (w573381 : v' ≤ v) : v522024 a b v' := by
  obtain ⟨p, h₁, h₂, h₃⟩ := h
  exact ⟨p, h₁, h₂, w573381.trans h₃⟩

theorem v522024.add {a b a' b' : v463352 A} {v v' : ℝ} (h : v522024 a b v) (h' : v522024 a' b' v') : v522024 (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, h⟩ := h
  obtain ⟨p', rfl, rfl, h'⟩ := h'
  have hR : (p'.v563462 p.R p.one_le).R = (p.v563462 p'.R p'.one_le).R := mul_comm _ _
  refine ⟨(p.v563462 p'.R p'.one_le).add (p'.v563462 p.R p.one_le) hR, rfl, ?_, ?_⟩
  · rw [v477383.w669186, v477383.w229100, v477383.w229100]
  · rw [v477383.v854966, v477383.w255585, v477383.w255585]
    exact add_le_add h h'

theorem v522024.w373349 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.v968609 S) :
    v522024 (v500975 S h) (v500975 (w373349 g S) (w807091 _ h)) (A.v918804 g S - w322504.w553964 S * Real.log (v232916 g) - w522081 g) := by
  set g' : Matrix (κ ⊕ Empty) ι ℤ := Matrix.fromRows g 0 with hg'
  have hp : w179921 κ Empty * g' = g := by
    ext k i; simp [Matrix.mul_apply, w179921, hg']
  refine ⟨⟨S, h, g', fun x y e => hg ?_, max 1 (v232916 g), le_max_left _ _, ?_⟩, rfl, ?_, ?_⟩
  · rw [← hp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  · rintro (k | k) i
    · exact le_max_of_le_right (Finset.le_sup (f := fun p : κ × ι => (g p.1 p.2).natAbs) (Finset.mem_univ (k, i)))
    · exact k.elim
  · rw [v477383.v651399, w484337 (S := flat _), add_zero]
    exact w987675 ((w325085 _ g' S).symm.trans (congrArg (v746865.w373349 · S) hp)) _ _
  · have h₁ := w342979 (w179921 κ Empty) g' h
    have h₂ : Real.log (max 1 (v232916 g) : ℕ) = Real.log (v232916 g) := by
      rcases v232916 g with _ | n <;> simp
    have h₃ : w522081 g' = w522081 g := by rw [hg', w798173]; simp [w522081]
    rw [hp] at h₁
    change _ ≤ A.v918804 g' S + A.v918804 (w179921 κ Empty) (v746865.w373349 g' S) - w322504.w553964 S * Real.log (max 1 (v232916 g) : ℕ) -
      w522081 g'
    rw [h₂, h₃]
    linarith

theorem v522024.v036057 {S : A.M.Sub (ι ⊕ κ)} (h : A.v968609 S) :
    v522024 (v500975 S h) (v500975 (flat S) (w258868 _ h) + v500975 (w771921 S) (w807091 _ h))
      (A.v918804 (w179921 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  refine ⟨⟨S, h, 1, w443840, 1, le_rfl, fun k i => ?_⟩, rfl, ?_, ?_⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · rw [v477383.v651399, add_comm]
    exact congrArg₂ _ (w987675 (congrArg _ (w976531 S)) _ _) (w987675 (congrArg _ (w976531 S)) _ _)
  · have h₁ := w827549 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    change _ ≤ A.v918804 1 S + A.v918804 (w179921 ι κ) (v746865.w373349 1 S) - w322504.w553964 S * Real.log (1 : ℕ) - w522081 1
    rw [w976531, w272587, Nat.cast_one, Real.log_one]
    linarith

theorem v522024.v419109 (c : v463352 A) : ∃ w, v522024 c c w := by
  classical
  induction c using v463352.v777704 with | _ ι S h
  have h₁ := v522024.w373349 w443840 h
  exact ⟨_, w987675 (w976531 S) _ h ▸ h₁⟩

theorem v522024.v665726 : v522024 (0 : v463352 A) 0 0 := by
  have h₁ := v522024.v036057 (A := A) (ι := Empty) (κ := Empty) (S := ⊥) w870049
  simp only [w484337, add_zero] at h₁
  exact h₁.mono (by simpa using w827549 _ w870049)

theorem v522024.v246168 {a b : v463352 A} {v : ℝ} (h : v522024 a b v) (n : ℕ) : v522024 (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using v522024.v665726
  | succ n ih => simpa [succ_nsmul, add_mul] using ih.add h

end w357961.w773256
