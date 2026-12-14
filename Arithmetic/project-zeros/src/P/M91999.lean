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
  simp only [w522081, Matrix.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hq, false_or]

theorem w000010 (g : Matrix κ ι ℤ) (f : κ' ≃ κ) : w522081 (g.submatrix f id) = w522081 g :=
  Fintype.sum_equiv f _ _ fun _ => rfl

theorem w798173 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    w522081 (Matrix.fromRows g g') = w522081 g + w522081 g' := by
  simp only [w522081, Fintype.sum_sum_type]
  rfl

private theorem w601693 {p : ι ⊕ ι' → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, p (.inl i) ↔ q i) (hr : ∀ i, ¬ p (.inr i)) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inl := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

private theorem w583364 {p : ι' ⊕ ι → Prop} {q : ι → Prop} {dp : DecidablePred p} {dq : DecidablePred q}
    (hl : ∀ i, ¬ p (.inl i)) (hr : ∀ i, p (.inr i) ↔ q i) :
    (@Finset.filter _ p dp Finset.univ).card = (@Finset.filter _ q dq Finset.univ).card := by
  have e : @Finset.filter _ p dp Finset.univ = (@Finset.filter _ q dq Finset.univ).map Function.Embedding.inr := by
    ext j
    rcases j with i | i <;> simp [hl, hr]
  rw [e, Finset.card_map]

theorem w958395 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι' ℤ) :
    w522081 (Matrix.fromBlocks g 0 0 g') = w522081 g + w522081 g' := by
  simp only [w522081, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (w601693 (fun i => by exact Iff.rfl) (fun i => by simp))
  · exact congrArg (fun n : ℕ => Real.log (1 + (n : ℝ)))
      (w583364 (fun i => by simp) (fun i => by exact Iff.rfl))

theorem w272587 [DecidableEq ι] : w522081 (1 : Matrix ι ι ℤ) = Fintype.card ι * Real.log 2 := by
  have e : ∀ k : ι, ({i | (1 : Matrix ι ι ℤ) k i ≠ 0} : Finset ι) = {k} := fun k => by
    ext i; simp [Matrix.one_apply, eq_comm]
  simp only [w522081, e, Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

theorem w443840 [DecidableEq ι] : Function.Injective (1 : Matrix ι ι ℤ).mulVec := fun x y h => by
  simpa only [Matrix.one_mulVec] using h

omit [Fintype κ] [Fintype κ'] in
private theorem w775868 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) (f : κ' ≃ κ) :
    Function.Injective (g.submatrix f id).mulVec := fun x y h => hg <| funext fun k => by
  simpa [Matrix.mulVec, dotProduct] using congrFun h (f.symm k)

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
  inj x y h := p.inj <| smul_right_injective _ (show (q : ℤ) ≠ 0 by omega) <| by
    simpa only [Matrix.smul_mulVec] using h
  R := q * p.R
  one_le := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by have := p.one_le; omega))
  bound k i := by
    simpa only [Matrix.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] using
      Nat.mul_le_mul_left q (p.bound k i)

private theorem w882399 {X : A.M.Sub (p.κ₁ ⊕ p.κ₂)} (e : w373349 p.g p.S = X) (h : A.v968609 X) :
    p.v651399 = v500975 (w771921 X) (w807091 _ h) + v500975 (flat X) (w258868 _ h) := by
  subst e; rfl

theorem w229100 (q : ℕ) (hq : 1 ≤ q) : (p.v563462 q hq).v651399 = p.v651399 :=
  ((p.v563462 q hq).w882399 (w512942 (show (q : ℤ) ≠ 0 by omega) p.g p.S) p.w442883).trans rfl

theorem w255585 (q : ℕ) (hq : 1 ≤ q) : (p.v563462 q hq).val = p.val := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hR : (p.R : ℝ) ≠ 0 := by exact_mod_cast (show p.R ≠ 0 by have := p.one_le; omega)
  show A.v918804 ((q : ℤ) • p.g) p.S + A.v918804 (w179921 p.κ₁ p.κ₂) (w373349 ((q : ℤ) • p.g) p.S) -
      w322504.w553964 p.S * Real.log ((q * p.R : ℕ) : ℝ) - w522081 ((q : ℤ) • p.g) = p.val
  rw [w146162 hq p.inj p.word, w512942 (show (q : ℤ) ≠ 0 by omega), w474359 (show (q : ℤ) ≠ 0 by omega),
    Nat.cast_mul, Real.log_mul hq' hR, val]
  ring

abbrev w581994 : (p.κ₁ ⊕ p.κ₂) ⊕ p'.κ₁ ⊕ p'.κ₂ ≃ (p.κ₁ ⊕ p'.κ₁) ⊕ p.κ₂ ⊕ p'.κ₂ := .sumSumSumComm _ _ _ _

theorem w538768 : Function.Injective ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.w581994 p').symm id).mulVec := by
  intro x y h
  have h₁ := w775868 (g := Matrix.fromBlocks p.g 0 0 p'.g) (fun x y h => ?_) (p.w581994 p').symm h
  · exact h₁
  rw [Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec] at h
  simp only [Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at h
  have l : x ∘ Sum.inl = y ∘ Sum.inl := p.inj (funext fun k => congrFun h (Sum.inl k))
  have r : x ∘ Sum.inr = y ∘ Sum.inr := p'.inj (funext fun k => congrFun h (Sum.inr k))
  funext j
  cases j with
  | inl i => exact congrFun l i
  | inr i => exact congrFun r i

def add (h : p'.R = p.R) : v477383 A where
  S := w550236 p.S p'.S
  word := w999643 p.word p'.word
  g := (Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.w581994 p').symm id
  inj := p.w538768 p'
  R := p.R
  one_le := p.one_le
  bound k i := by
    simp only [Matrix.submatrix_apply, id]
    generalize (p.w581994 p').symm k = k'
    rcases k' with k' | k' <;> rcases i with i | i
    · exact p.bound k' i
    · simp
    · simp
    · exact h ▸ p'.bound k' i

theorem w994105 (h : p'.R = p.R) :
    w373349 (p.add p' h).g (p.add p' h).S = v639631 (p.w581994 p') (w550236 (w373349 p.g p.S) (w373349 p'.g p'.S)) := by
  show w373349 ((Matrix.fromBlocks p.g 0 0 p'.g).submatrix (p.w581994 p').symm id) (w550236 p.S p'.S) = _
  rw [w469532, w554318]

theorem w669186 (h : p'.R = p.R) : (p.add p' h).v651399 = p.v651399 + p'.v651399 := by
  have e₁ : w771921 (w373349 (p.add p' h).g (p.add p' h).S) = w550236 (w771921 (w373349 p.g p.S)) (w771921 (w373349 p'.g p'.S)) :=
    (congrArg w771921 (p.w994105 p' h)).trans (w564133 _ _)
  have e₂ : flat (w373349 (p.add p' h).g (p.add p' h).S) = w550236 (flat (w373349 p.g p.S)) (flat (w373349 p'.g p'.S)) :=
    (congrArg flat (p.w994105 p' h)).trans (w608468 _ _)
  calc (p.add p' h).v651399
      = v500975 (w550236 (w771921 (w373349 p.g p.S)) (w771921 (w373349 p'.g p'.S)))
          (w999643 (w807091 _ p.w442883) (w807091 _ p'.w442883)) +
        v500975 (w550236 (flat (w373349 p.g p.S)) (flat (w373349 p'.g p'.S)))
          (w999643 (w258868 _ p.w442883) (w258868 _ p'.w442883)) :=
        congrArg₂ (· + ·) (w987675 e₁ _ _) (w987675 e₂ _ _)
    _ = p.v651399 + p'.v651399 := by
        rw [w580082 (w807091 _ p.w442883) (w807091 _ p'.w442883),
          w580082 (w258868 _ p.w442883) (w258868 _ p'.w442883)]
        exact add_add_add_comm _ _ _ _

theorem w085126 : w179921 (p.κ₁ ⊕ p'.κ₁) (p.κ₂ ⊕ p'.κ₂) =
    (Matrix.fromBlocks (w179921 p.κ₁ p.κ₂) 0 0 (w179921 p'.κ₁ p'.κ₂)).submatrix (Equiv.refl _).symm (p.w581994 p').symm := by
  ext i j
  rcases i with i | i <;> rcases j with (j | j) | (j | j) <;>
    simp [w179921, Equiv.sumSumSumComm, Matrix.fromBlocks] <;> split_ifs <;> simp_all

theorem v854966 (h : p'.R = p.R) : (p.add p' h).val = p.val + p'.val := by
  have t₁ : A.v918804 (p.add p' h).g (p.add p' h).S = A.v918804 p.g p.S + A.v918804 p'.g p'.S := by
    have e := w166677 (Equiv.refl _) (p.w581994 p') (Matrix.fromBlocks p.g 0 0 p'.g) (w550236 p.S p'.S)
    rw [w096767, w103092 _ _ p.word p'.word] at e
    exact e
  have t₂ : A.v918804 (w179921 (p.add p' h).κ₁ (p.add p' h).κ₂) (w373349 (p.add p' h).g (p.add p' h).S) =
      A.v918804 (w179921 p.κ₁ p.κ₂) (w373349 p.g p.S) + A.v918804 (w179921 p'.κ₁ p'.κ₂) (w373349 p'.g p'.S) := by
    have e := w166677 (p.w581994 p') (Equiv.refl _)
      (Matrix.fromBlocks (w179921 p.κ₁ p.κ₂) 0 0 (w179921 p'.κ₁ p'.κ₂)) (w550236 (w373349 p.g p.S) (w373349 p'.g p'.S))
    rw [w103092 _ _ p.w442883 p'.w442883, ← w085126, ← w994105 p p' h] at e
    exact e
  have l : w322504.w553964 (p.add p' h).S = w322504.w553964 p.S + w322504.w553964 p'.S := w322504.w008455 p.S p'.S
  have m : w522081 (p.add p' h).g = w522081 p.g + w522081 p'.g :=
    (w000010 _ (p.w581994 p').symm).trans (w958395 _ _)
  have r : ((p.add p' h).R : ℝ) = p.R := rfl
  simp only [val, t₁, t₂, l, m, r, h]
  ring

end v477383

def v522024 (a b : v463352 A) (v : ℝ) : Prop := ∃ p : v477383 A, p.v674623 = a ∧ p.v651399 = b ∧ v ≤ p.val

theorem v522024.mono {a b : v463352 A} {v v' : ℝ} (h : v522024 a b v) (w573381 : v' ≤ v) : v522024 a b v' :=
  let ⟨p, h₁, h₂, h₃⟩ := h
  ⟨p, h₁, h₂, w573381.trans h₃⟩

theorem v522024.add {a b a' b' : v463352 A} {v v' : ℝ} (h : v522024 a b v) (h' : v522024 a' b' v') : v522024 (a + a') (b + b') (v + v') := by
  obtain ⟨p, rfl, rfl, w573381⟩ := h
  obtain ⟨p', rfl, rfl, hv'⟩ := h'
  have hR : (p'.v563462 p.R p.one_le).R = (p.v563462 p'.R p'.one_le).R := Nat.mul_comm _ _
  refine ⟨(p.v563462 p'.R p'.one_le).add (p'.v563462 p.R p.one_le) hR, ?_, ?_, ?_⟩
  · exact w580082 p.word p'.word _
  · rw [v477383.w669186, v477383.w229100, v477383.w229100]
  · rw [v477383.v854966, v477383.w255585, v477383.w255585]
    linarith

private theorem w813966 (n : ℕ) : Real.log ((max 1 n : ℕ) : ℝ) = Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [max_eq_right hn]

theorem v522024.w373349 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} (h : A.v968609 S) :
    v522024 (v500975 S h) (v500975 (v746865.w373349 g S) (w807091 _ h)) (A.v918804 g S - w322504.w553964 S * Real.log (v232916 g) - w522081 g) := by
  let f : κ ⊕ Empty ≃ κ := Equiv.sumEmpty κ Empty
  let p : v477383 A :=
    { S := S
      word := h
      g := g.submatrix f id
      inj := w775868 hg f
      R := max 1 (v232916 g)
      one_le := le_max_left _ _
      bound := fun k i => le_max_of_le_right
        (Finset.le_sup (f := fun q : κ × ι => (g q.1 q.2).natAbs) (Finset.mem_univ (f k, i))) }
  have hI : v746865.w373349 p.g p.S = v639631 f.symm (v746865.w373349 g S) := w469532 g f.symm S
  have e₁ : w771921 (v746865.w373349 p.g p.S) = v746865.w373349 g S := by
    rw [hI]
    refine w208474 fun y => ?_
    rw [w113936]
    constructor
    · rintro ⟨z, hz⟩
      exact (w805911.1 hz : _)
    · intro hy
      exact ⟨isEmptyElim, w805911.2 hy⟩
  refine ⟨p, rfl, ?_, ?_⟩
  · show v500975 (w771921 (v746865.w373349 p.g p.S)) _ + v500975 (flat (v746865.w373349 p.g p.S)) _ = _
    rw [w484337 (w258868 _ p.w442883), add_zero, w987675 e₁ _ (w807091 _ h)]
  · have t : A.v918804 p.g p.S = A.v918804 g S := by
      have e := w166677 (Equiv.refl ι) f.symm g S
      rw [w096767] at e
      exact e
    have hn : 0 ≤ A.v918804 (w179921 κ Empty) (v746865.w373349 p.g p.S) := w827549 _ p.w442883
    show _ ≤ A.v918804 p.g p.S + A.v918804 (w179921 κ Empty) (v746865.w373349 p.g p.S) - w322504.w553964 S * Real.log ((max 1 (v232916 g) : ℕ) : ℝ) -
      w522081 (g.submatrix f id)
    rw [t, w813966, w000010]
    linarith

theorem v522024.v036057 {S : A.M.Sub (ι ⊕ κ)} (h : A.v968609 S) :
    v522024 (v500975 S h) (v500975 (flat S) (w258868 _ h) + v500975 (w771921 S) (w807091 _ h))
      (A.v918804 (w179921 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2) := by
  classical
  let p : v477383 A :=
    { S := S
      word := h
      g := (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
      inj := w443840
      R := 1
      one_le := le_rfl
      bound := fun k i => by
        rw [Matrix.one_apply]
        split_ifs <;> simp }
  have e : v746865.w373349 p.g p.S = S := w976531 S
  refine ⟨p, rfl, ?_, ?_⟩
  · rw [p.w882399 e h]
    exact add_comm _ _
  · have t := w827549 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) h
    show _ ≤ A.v918804 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) S + A.v918804 (w179921 ι κ) (v746865.w373349 p.g p.S) -
      w322504.w553964 S * Real.log ((1 : ℕ) : ℝ) - w522081 (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)
    rw [e, w272587, Nat.cast_one, Real.log_one, mul_zero, sub_zero]
    linarith

theorem v522024.v419109 (c : v463352 A) : ∃ w, v522024 c c w := by
  classical
  induction c using v463352.v777704 with
  | h ι S h =>
    have o := v522024.w373349 (w443840 (ι := ι)) h
    rw [w987675 (w976531 S) _ h] at o
    exact ⟨_, o⟩

theorem v522024.v665726 : v522024 (0 : v463352 A) 0 0 := by
  have o := v522024.w373349 (g := (0 : Matrix Empty Empty ℤ)) (fun x y _ => Subsingleton.elim x y) (w870049 (A := A))
  rw [w484337 (w807091 _ w870049)] at o
  refine o.mono ?_
  have t := w827549 (0 : Matrix Empty Empty ℤ) (w870049 (A := A))
  simp only [v232916, w522081, Finset.univ_eq_empty, Finset.sup_empty, Finset.sum_empty, Nat.bot_eq_zero,
    Nat.cast_zero, Real.log_zero, mul_zero, sub_zero]
  exact t

theorem v522024.v246168 {a b : v463352 A} {v : ℝ} (h : v522024 a b v) (n : ℕ) : v522024 (n • a) (n • b) (n * v) := by
  induction n with
  | zero => simpa using (v522024.v665726 : v522024 (0 : v463352 A) 0 0)
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (ih.add h).mono (by push_cast; linarith)

end w357961.w773256
