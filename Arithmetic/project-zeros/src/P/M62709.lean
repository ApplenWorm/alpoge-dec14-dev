module

public import P.M25355

@[expose] public section

namespace w357961.v810778.v900361.v895175
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967
variable {𝓦 : w614186} {Λ : Type} {z : ℕ} [hz : Fact (2 ≤ z)]

lemma w734183 (row s) : w307730 row s ≤ 8 := by
  rcases s with (_ | _) | _ <;> cases row <;> simp [w307730]

def w394176 (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < w307730 row (st t.1)
def w673364 {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W :=
  x v (cl v (r + 4 * j))
def w008801 (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → w654877) (c : ℕ) (cl : Fin 4 → ℕ → Λ)
    (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : w654877 :=
  v777704 ok * ∏ j : Fin z, if j < c then ψ (st j) (w673364 cl j x) else 1
def w511624 (A : w383603 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z)
    (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : w654877 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (w734183 ..)))))
  else 1
def w136402 (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop :=
  (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def w369571 {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ)
    (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (w633581 row s true) (.inr (false, p)) = w (w633581 row s false) (.inl (cl (w633581 row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma w894847 : o097893 (w394176 row c st) = ∑ j : Fin z, if j < c then w307730 row (st j) else 0 := by
  rw [w388438]
  exact sum_congr rfl fun j _ => by
    split_ifs with h <;> simp [w394176, h, w831099, Fin.card_filter_val_lt, w734183]
lemma w094967 (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, Fin.card_filter_val_lt, min_eq_right hc]
lemma w833488 (hc : c ≤ z) : o097893 (w394176 row c st) ≤ 8 * c := by
  rw [w894847, ← w094967 hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [w734183 .., le_rfl]
lemma w916421 (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) :
    ∃ J : ℕ, J ≤ c ∧ o097893 (w394176 true c st) + J = 8 * c ∧
    o097893 (w394176 false c st) = 3 * c + 5 * J + 5 * o097893 fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨o097893 fun j : Fin z => j < c ∧ st j = .inl true,
    (w623061 fun j h => h.1).trans (by rw [w831099, Fin.card_filter_val_lt]; omega), ?_, ?_⟩ <;>
  rw [w894847] <;> simp only [w088442, mul_sum, ← w094967 hc 8, ← w094967 hc 3,
    ← sum_add_distrib] <;>
  exact sum_congr rfl fun j _ => by
    rcases st j with (_ | _) | _ <;> by_cases h : (j : ℕ) < c <;> simp [h, w307730]

variable (row c st) in
abbrev v424760 := Σ j : {j : Fin z // j < c}, Fin (w307730 row (st j))
def w238639 (t : v424760 row c st) : Fin z := .ofNat z (v857391 (w394176 row c st) (t.1, t.2.castLE (w734183 ..)))
lemma w547857 (hc : 8 * c ≤ z) (t : v424760 row c st) :
    w238639 t = v857391 (w394176 row c st) (t.1, t.2.castLE (w734183 ..)) ∧ w238639 t < o097893 (w394176 row c st) := by
  have h : v857391 (w394176 row c st) (t.1, t.2.castLE (w734183 ..)) < o097893 (w394176 row c st) :=
    w860225 ⟨t.1.2, t.2.2⟩
  have e := Nat.mod_eq_of_lt (h.trans_le ((w833488 (by omega)).trans hc))
  exact ⟨e, e.trans_lt h⟩
lemma w704707 (hc : 8 * c ≤ z) : (w238639 : v424760 row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ e
  obtain ⟨⟨⟩, h⟩ := Prod.mk.inj (w165958 (by exact ⟨hj, i.2⟩) (by exact ⟨hj', i'.2⟩)
    ((w547857 hc _).1.symm.trans ((congrArg Fin.val e).trans (w547857 hc _).1)))
  cases Fin.castLE_injective _ h
  rfl
lemma w970053 (hc : 8 * c ≤ z) (p : Fin z) :
    (∃ t : v424760 row c st, w238639 t = p) ↔ p < o097893 (w394176 row c st) := by
  refine ⟨fun ⟨t, e⟩ => e ▸ (w547857 hc t).2, fun h => ?_⟩
  obtain ⟨⟨j, i⟩, hs, e⟩ := w557839 h
  exact ⟨⟨⟨j, hs.1⟩, i, hs.2⟩, Fin.ext ((w547857 hc _).1.trans e)⟩

def v169393 (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : v424760 row c st → 𝓦.W) (v : Fin 4)
    (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend w238639 θ 0 u.2)
      (if u.2 < c * 4 then x (w633581 row (v = 2) false) (cl (w633581 row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma w348292 (hc : 8 * c ≤ z) : (v169393 cl x : (v424760 row c st → 𝓦.W) → _).Injective := by
  exact fun θ θ' e => funext fun t => by
    simpa [v169393, (w704707 hc).extend_apply] using congrFun (congrFun e 0) (true, w238639 t)
lemma w276447 (hc : 8 * c ≤ z) (θ : v424760 row c st → 𝓦.W) (v u)
    (h : ¬ w136402 c (o097893 (w394176 row c st)) v u) :
    v169393 cl x θ v u = 0 := by
  unfold v169393
  by_cases w573381 : v = 0 ∨ v = 2
  · rw [if_pos w573381]
    obtain ⟨_ | _, p⟩ := u
    · simp only [Bool.cond_false]
      exact if_neg fun hp => h ⟨w573381, hp⟩
    · exact Function.extend_apply' _ _ _ fun hp => h ⟨w573381, (w970053 hc p).1 hp⟩
  · exact if_neg w573381
lemma w771210 (θ : v424760 row c st → 𝓦.W) :
    w369571 row c (o097893 (w394176 row c st)) cl fun v => Sum.elim (x v) (v169393 cl x θ v) := by
  exact ⟨fun s p hp => by cases s <;> simp [v169393, w633581, hp], fun p _ => by simp [v169393]⟩
lemma w532879 (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (w259388 : ∀ v u, ¬ w136402 c (o097893 (w394176 row c st)) v u → y v u = 0)
    (w825332 : w369571 row c (o097893 (w394176 row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : v424760 row c st → 𝓦.W, v169393 cl x θ = y := by
  refine ⟨fun t => y 0 (true, w238639 t), funext fun v => funext fun u => ?_⟩
  by_cases hl : w136402 c (o097893 (w394176 row c st)) v u
  · obtain ⟨_ | _, p⟩ := u
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < c * 4⟩ := hl
      · simpa [v169393, w633581, hp] using (w825332.1 false p hp).symm
      · simpa [v169393, w633581, hp] using (w825332.1 true p hp).symm
    · obtain ⟨rfl | rfl, hp : (p : ℕ) < o097893 (w394176 row c st)⟩ := hl <;>
        obtain ⟨t, rfl⟩ := (w970053 hc p).2 hp
      · simp [v169393, (w704707 hc).extend_apply]
      · simpa [v169393, (w704707 hc).extend_apply] using w825332.2 _ hp
  · rw [w276447 hc _ v u hl, w259388 v u hl]

variable {A : w383603 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → w654877}
lemma w464785 (hc : 8 * c ≤ z) (θ : v424760 row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, w511624 A row c cl v j (st j) (fun i => v857391 (w394176 row c st) (j, i))
      (Sum.elim (x v) (v169393 cl x θ v)) =
      ∏ side, A row (st j) side
        (Sum.elim (fun p => w673364 cl j x (w633581 row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have e : ∀ q : Fin 4, (Fin.ofNat z (q + 4 * j) : ℕ) = q + 4 * j := fun q =>
    Nat.mod_eq_of_lt (by have := q.2; have := j.2; omega)
  have e' : ∀ q : Fin 4, (q : ℕ) + 4 * j < c * 4 := fun q => by have := q.2; have := j.2; omega
  have h4 : ¬((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2) ∧ ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) ∧
    (0 : Fin 4) ≠ 2 := by decide
  rw [Fin.prod_univ_four, Fintype.prod_bool]
  simp only [w511624, j.2, h4.1, h4.2.1, h4.2.2, and_true, and_false, true_or, or_true, ↓reduceIte,
      mul_one,
    decide_true, decide_false]
  rw [mul_comm]
  congr 2 <;> funext t <;> rcases t with ⟨_ | _, q⟩ | i <;>
    simp only [Sum.elim_inl, Sum.elim_inr, Bool.cond_true, Bool.cond_false, v169393, w673364, w633581, e,
        e', ↓reduceIte,
      true_or, or_true, decide_true, h4.2.2, decide_false] <;>
    exact (w704707 hc).extend_apply θ 0 ⟨j, i⟩

def w470249 (A : w383603 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → w654877 :=
  j.elim (fun _ => v777704 ok) fun j => w511624 A row c cl v j (st j) fun i => v857391 (w394176 row c st) (j, i)

lemma w085171 (h : ∀ s x, ψ s x =
      ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (w633581 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : w008801 ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, v777704 (∀ u, ¬ w136402 c (o097893 (w394176 row c st)) v u → y v u = 0) *
        ∏ j, w470249 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      v777704 (w369571 row c (o097893 (w394176 row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases w112801 : ok
  · rw [w008801, w357961.v810778.w147641 w112801, one_mul, ← prod_filter,
      prod_subtype (p := fun j : Fin z => (j : ℕ) < c) _ fun _ => by simp]
    simp only [h]
    rw [← w161527]
    refine Fintype.sum_of_injective (v169393 cl x) (w348292 hc) _ _ (fun y hy => ?_) fun θ => ?_
    · by_contra w713276
      exact hy (w532879 hc (fun v => w357961.v810778.w703454 (left_ne_zero_of_mul
        (prod_ne_zero_iff.1 (left_ne_zero_of_mul w713276) v (mem_univ v))))
        (w357961.v810778.w703454 (right_ne_zero_of_mul w713276)))
    · simp only [w357961.v810778.w147641 (w771210 θ), w357961.v810778.w147641 (w276447 hc θ _),
        mul_one, one_mul, w470249, Fintype.prod_option,
        Option.elim_none, Option.elim_some, w357961.v810778.w147641 w112801]
      simp only [← w464785 hc θ]
      rw [prod_comm]
      exact prod_congr rfl fun v _ => Fintype.prod_of_injective _ Subtype.val_injective _ _
        (fun j hj => if_neg fun hq => hj ⟨⟨j, hq.2⟩, rfl⟩) fun _ => rfl
  · simp [w008801, w470249, Fintype.prod_option, w357961.v810778.w689352 w112801]

lemma w009546 (hA : ∀ s side, 𝓦.w588642 _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (w633581 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    w236419 (U := Bool × Fin z) (52 * c + 4) (w008801 ψ c cl st ok) (w369571 row c (o097893 (w394176 row c st)) cl)
      (w136402 c (o097893 (w394176 row c st))) (w470249 A row c cl st ok) := by
  refine ⟨fun v j => ?_, (sum_le_card_nsmul _ _ (13 * c + 1) fun v _ => ?_).trans (by simp; omega),
    fun x => w085171 h hc ok⟩
  · rcases j with _ | j
    · by_cases w112801 : ok
      exacts [𝓦.w220534 _ (.inr (w357961.v810778.w147641 w112801)), 𝓦.w220534 _ (.inl (w357961.v810778.w689352 w112801))]
    · unfold w470249 w511624
      by_cases hq : (v = 0 ∨ v = 2) ∧ (j : ℕ) < c
      · simp only [Option.elim_some, if_pos hq]
        exact w614186.comp (hA _ _) _
      · simp only [Option.elim_some, if_neg hq]
        exact 𝓦.w220534 1 (.inr rfl)
  · have h1 : o097893 (w136402 (z := z) c (o097893 (w394176 row c st)) v) ≤ 12 * c := by
      rw [w388438, Fintype.sum_bool]
      refine (add_le_add (w623061 fun p h => h.2) (w623061 fun p h => h.2)).trans ?_
      have := w833488 (row := row) (st := st) (by omega : c ≤ z)
      simp only [Bool.cond_true, Bool.cond_false, w831099, Fin.card_filter_val_lt] at this ⊢
      omega
    have h2 : o097893 (fun j => w470249 A row c cl st ok v j ≠ 1) ≤ c + 1 := by
      rw [w088442, Fintype.sum_option]
      refine (add_le_add (by split_ifs <;> simp : _ ≤ 1) ((sum_le_sum fun j _ => ?_).trans
        (w094967 (by omega : c ≤ z) 1).le)).trans (by omega)
      split_ifs with h1 h2 <;> simp
      exact h1 (funext fun w => if_neg fun hq => h2 hq.2)
    omega

lemma w123234 (κ : Fin z → w559729) : ∏ j : Fin z, w698452 (fun s => ψ s (w673364 cl j x)) (j < c) (κ j) =
    w008801 ψ c cl (fun j => v775217 (κ j)) (∀ j : Fin z, w015331 (j < c) (κ j)) x := by
  simp only [w698452, w008801, prod_mul_distrib, w781523]

end
end w357961.v810778.v900361.v895175
