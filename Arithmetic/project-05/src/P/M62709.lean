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

lemma w734183 (row s) : w307730 row s ≤ 8 := by rcases s with (_ | _) | _ <;> cases row <;> simp [w307730]

def w394176 (row : Bool) (c : ℕ) (st : Fin z → Bool ⊕ Bool) (t : Fin z × Fin 8) : Prop :=
  t.1 < c ∧ t.2 < w307730 row (st t.1)
def w673364 {W : Type} (cl : Fin 4 → ℕ → Λ) (j : ℕ) (x : Fin 4 → Λ → W) (v r : Fin 4) : W := x v (cl v (r + 4 * j))
def w008801 (ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → w654877) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool)
    (ok : Prop) (x : Fin 4 → Λ → 𝓦.W) : w654877 :=
  v777704 ok * ∏ j : Fin z, if j < c then ψ (st j) (w673364 cl j x) else 1
def w511624 (A : w383603 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (v : Fin 4) (j : Fin z) (s : Bool ⊕ Bool)
    (ρ : Fin 8 → ℕ) (w : Λ ⊕ Bool × Fin z → 𝓦.W) : w654877 :=
  if (v = 0 ∨ v = 2) ∧ j < c then
    A row s (v = 2) fun t => w (t.elim
      (fun p => cond p.1 (.inl (cl v (p.2 + 4 * j))) (.inr (false, .ofNat z (p.2 + 4 * j))))
      fun i => .inr (true, .ofNat z (ρ (i.castLE (w734183 ..)))))
  else 1
def w136402 (c len : ℕ) (v : Fin 4) (u : Bool × Fin z) : Prop := (v = 0 ∨ v = 2) ∧ u.2 < cond u.1 len (c * 4)
def w369571 {W : Type} (row : Bool) (c len : ℕ) (cl : Fin 4 → ℕ → Λ) (w : Fin 4 → Λ ⊕ Bool × Fin z → W) : Prop :=
  (∀ s (p : Fin z), p < c * 4 →
    w (w633581 row s true) (.inr (false, p)) = w (w633581 row s false) (.inl (cl (w633581 row s false) p))) ∧
  ∀ p : Fin z, p < len → w 0 (.inr (true, p)) = w 2 (.inr (true, p))

variable {row : Bool} {c : ℕ} {st : Fin z → Bool ⊕ Bool}

lemma w894847 : o097893 (w394176 row c st) = ∑ j : Fin z, if j < c then w307730 row (st j) else 0 := by
  rw [w388438]
  refine sum_congr rfl fun j _ => ?_
  have := w734183 row (st j)
  split_ifs with h
  · simp [w394176, h, w831099, Fin.card_filter_val_lt, this]
  · simp [w394176, h]
lemma w094967 (hc : c ≤ z) (m : ℕ) : (∑ j : Fin z, if j < c then m else 0) = m * c := by
  rw [← sum_filter, sum_const, Fin.card_filter_val_lt, smul_eq_mul, min_eq_right hc, mul_comm]
lemma w833488 (hc : c ≤ z) : o097893 (w394176 row c st) ≤ 8 * c := by
  rw [w894847, ← w094967 hc]
  exact sum_le_sum fun j _ => by split_ifs; exacts [w734183 .., le_rfl]
lemma w916421 (hc : c ≤ z) (st : Fin z → Bool ⊕ Bool) : ∃ J : ℕ, J ≤ c ∧ o097893 (w394176 true c st) + J = 8 * c ∧
    o097893 (w394176 false c st) = 3 * c + 5 * J + 5 * o097893 fun j : Fin z => j < c ∧ (st j).isRight := by
  refine ⟨o097893 fun j : Fin z => j < c ∧ st j = .inl true,
    (w623061 fun _ h => h.1).trans (by simp [w831099, Fin.card_filter_val_lt]), ?_, ?_⟩ <;>
  · rw [w894847]
    simp only [w088442, ← w094967 hc, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j < c <;> rcases st j with (_ | _) | _ <;> simp [w307730, h]

variable (row c st) in
abbrev v424760 := Σ j : {j : Fin z // j < c}, Fin (w307730 row (st j))
def w238639 (t : v424760 row c st) : Fin z := .ofNat z (v857391 (w394176 row c st) (t.1, t.2.castLE (w734183 ..)))
lemma w547857 (hc : 8 * c ≤ z) (t : v424760 row c st) :
    w238639 t = v857391 (w394176 row c st) (t.1, t.2.castLE (w734183 ..)) ∧ w238639 t < o097893 (w394176 row c st) := by
  have h1 : _ < o097893 _ := w860225 (S := w394176 row c st) (j := (t.1, t.2.castLE (w734183 ..))) ⟨t.1.2, t.2.2⟩
  have h2 := w833488 (row := row) (c := c) (st := st) (by omega)
  simp only [w238639, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, h1⟩
lemma w704707 (hc : 8 * c ≤ z) : (w238639 : v424760 row c st → Fin z).Injective := by
  rintro ⟨⟨j, hj⟩, i⟩ ⟨⟨j', hj'⟩, i'⟩ H
  have := w165958 (S := w394176 row c st) ⟨hj, i.2⟩ ⟨hj', i'.2⟩
    ((w547857 hc _).1.symm.trans ((congrArg _ H).trans (w547857 hc _).1))
  obtain ⟨rfl, h⟩ := Prod.ext_iff.1 this
  congr 1; exact Fin.ext (congrArg Fin.val h :)
lemma w970053 (hc : 8 * c ≤ z) (p : Fin z) : (∃ t : v424760 row c st, w238639 t = p) ↔ p < o097893 (w394176 row c st) :=
  ⟨fun ⟨t, h⟩ => h ▸ (w547857 hc t).2, fun h => by
    obtain ⟨⟨j, i⟩, a, b⟩ := w557839 h
    exact ⟨⟨⟨j, a.1⟩, ⟨i, a.2⟩⟩, Fin.ext ((w547857 hc _).1.trans b)⟩⟩

def v169393 (cl : Fin 4 → ℕ → Λ) (x : Fin 4 → Λ → 𝓦.W) (θ : v424760 row c st → 𝓦.W) (v : Fin 4) (u : Bool × Fin z) : 𝓦.W :=
  if v = 0 ∨ v = 2 then
    cond u.1 (Function.extend w238639 θ 0 u.2)
      (if u.2 < c * 4 then x (w633581 row (v = 2) false) (cl (w633581 row (v = 2) false) u.2) else 0)
  else 0
variable {cl : Fin 4 → ℕ → Λ} {x : Fin 4 → Λ → 𝓦.W}
lemma w348292 (hc : 8 * c ≤ z) : (v169393 cl x : (v424760 row c st → 𝓦.W) → _).Injective := fun θ θ' H =>
  funext fun t => by simpa [v169393, (w704707 hc).extend_apply] using congrFun₂ H 0 (true, w238639 t)
lemma w276447 (hc : 8 * c ≤ z) (θ : v424760 row c st → 𝓦.W) (v u) (h : ¬ w136402 c (o097893 (w394176 row c st)) v u) :
    v169393 cl x θ v u = 0 := by
  obtain ⟨b, p⟩ := u
  by_cases a : v = 0 ∨ v = 2
  swap; · exact ite_eq_right a
  refine (ite_eq_left a).trans ?_
  cases b
  exacts [ite_eq_right fun h' => h ⟨a, h'⟩,
    Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ fun h' => h ⟨a, (w970053 hc p).1 h'⟩]
lemma w771210 (θ : v424760 row c st → 𝓦.W) :
    w369571 row c (o097893 (w394176 row c st)) cl fun v => Sum.elim (x v) (v169393 cl x θ v) :=
  ⟨by rintro (_ | _) p hp <;> exact ite_eq_left hp, fun _ _ => rfl⟩
lemma w532879 (hc : 8 * c ≤ z) {y : Fin 4 → Bool × Fin z → 𝓦.W}
    (w259388 : ∀ v u, ¬ w136402 c (o097893 (w394176 row c st)) v u → y v u = 0)
    (w825332 : w369571 row c (o097893 (w394176 row c st)) cl fun v => Sum.elim (x v) (y v)) :
    ∃ θ : v424760 row c st → 𝓦.W, v169393 cl x θ = y := by
  refine ⟨fun t => y 0 (true, w238639 t), funext₂ fun v ⟨b, p⟩ => ?_⟩
  simp only [v169393]
  by_cases w573381 : v = 0 ∨ v = 2
  swap; · rw [ite_eq_right w573381, w259388 _ _ fun h => w573381 h.1]
  rw [ite_eq_left w573381]
  cases b
  · simp only [cond]; split_ifs with hp
    · rcases w573381 with rfl | rfl
      exacts [(w825332.1 false p hp).symm, (w825332.1 true p hp).symm]
    · exact (w259388 _ _ fun h => hp h.2).symm
  · by_cases hp : ∃ t : v424760 row c st, w238639 t = p
    · obtain ⟨t, rfl⟩ := hp
      simp only [cond, (w704707 hc).extend_apply]
      rcases w573381 with rfl | rfl
      exacts [rfl, w825332.2 _ (w547857 hc t).2]
    · rw [w259388 v (true, p) fun h => hp ((w970053 hc p).2 h.2), Bool.cond_true]
      exact Function.extend_apply' _ (0 : Fin z → 𝓦.W) _ hp

variable {A : w383603 𝓦.W} {ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → 𝓦.W) → w654877}
lemma w464785 (hc : 8 * c ≤ z) (θ : v424760 row c st → 𝓦.W) (j : {j : Fin z // j < c}) :
    ∏ v, w511624 A row c cl v j (st j) (fun i => v857391 (w394176 row c st) (j, i)) (Sum.elim (x v) (v169393 cl x θ v)) =
      ∏ side, A row (st j) side (Sum.elim (fun p => w673364 cl j x (w633581 row side p.1) p.2) fun i => θ ⟨j, i⟩) := by
  have lt : ∀ r : Fin 4, (r : ℕ) + 4 * j.1 < c * 4 := fun r => by have := r.2; have := j.2; omega
  have copy : ∀ r v : Fin 4, (if (Fin.ofNat z (r + 4 * j.1) : ℕ) < c * 4 then
      x v (cl v (Fin.ofNat z (r + 4 * j.1))) else 0) = x v (cl v (r + 4 * j.1)) := fun r v => by
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt ((lt r).trans_le (by omega : c * 4 ≤ z)), lt, ite_true]
  have pass := fun i => (w704707 hc).extend_apply θ 0 ⟨j, i⟩
  simp only [w511624, Fin.prod_univ_four, Fin.reduceEq, or_false, false_or, or_self, false_and, true_and, ite_false,
    j.2, ite_true, mul_one, Fintype.prod_bool]
  rw [mul_comm]
  refine congrArg₂ _ (congrArg (A row _ true) ?_) (congrArg (A row _ false) ?_) <;> ext (⟨_ | _, r⟩ | i)
  exacts [copy .., rfl, pass i, copy .., rfl, pass i]

def w470249 (A : w383603 𝓦.W) (row : Bool) (c : ℕ) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) (v : Fin 4)
    (j : Option (Fin z)) : (Λ ⊕ Bool × Fin z → 𝓦.W) → w654877 :=
  j.elim (fun _ => v777704 ok) fun j => w511624 A row c cl v j (st j) fun i => v857391 (w394176 row c st) (j, i)

lemma w085171 (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (w633581 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (ok : Prop) : w008801 ψ c cl st ok x = ∑ y : Fin 4 → Bool × Fin z → 𝓦.W,
      (∏ v, v777704 (∀ u, ¬ w136402 c (o097893 (w394176 row c st)) v u → y v u = 0) *
        ∏ j, w470249 A row c cl st ok v j (Sum.elim (x v) (y v))) *
      v777704 (w369571 row c (o097893 (w394176 row c st)) cl fun v => Sum.elim (x v) (y v)) := by
  by_cases w112801 : ok
  swap; · simp [w008801, w470249, w112801, Fintype.prod_option]
  have w088085 : ∀ f : Fin z → w654877, (∏ j, if j.1 < c then f j else 1) = ∏ j : {j : Fin z // j < c}, f j := fun f => by
    rw [← prod_filter]; exact prod_subtype _ (by simp) _
  simp only [w008801, w147641 w112801, one_mul, w088085, h, ← w161527]
  refine Fintype.sum_of_injective (v169393 cl x) (w348292 hc) _ _ (fun y hy => ?_) fun θ => ?_
  · by_contra w713276
    exact hy (w532879 hc (fun v => w703454 (left_ne_zero_of_mul
      (prod_ne_zero_iff.1 (left_ne_zero_of_mul w713276) v (mem_univ v)))) (w703454 (right_ne_zero_of_mul w713276)))
  · simp only [w147641 (w771210 θ), w147641 (w276447 hc θ _), one_mul, mul_one, Fintype.prod_option, w470249,
      Option.elim, w147641 w112801, ← w464785 hc θ]
    rw [prod_comm (s := (univ : Finset (Fin 4))), ← w088085 fun j => ∏ v, w511624 A row c cl v j (st j)
      (fun i => v857391 (w394176 row c st) (j, i)) (Sum.elim (x v) (v169393 cl x θ v))]
    exact prod_congr rfl fun j _ => by split_ifs with hj <;> simp [w511624, hj]

lemma w009546 (hA : ∀ s side, 𝓦.w588642 _ (A row s side))
    (h : ∀ s x, ψ s x = ∑ θ, ∏ side, A row s side (Sum.elim (fun p => x (w633581 row side p.1) p.2) θ))
    (hc : 8 * c ≤ z) (cl : Fin 4 → ℕ → Λ) (st : Fin z → Bool ⊕ Bool) (ok : Prop) :
    w236419 (U := Bool × Fin z) (52 * c + 4) (w008801 ψ c cl st ok) (w369571 row c (o097893 (w394176 row c st)) cl)
      (w136402 c (o097893 (w394176 row c st))) (w470249 A row c cl st ok) := by
  have hS := w833488 (row := row) (c := c) (st := st) (by omega)
  refine ⟨?_, (sum_le_card_nsmul _ _ (12 * c + (1 + c)) fun v _ => add_le_add ?_ ?_).trans (by simp; omega),
    fun x => w085171 h hc ok⟩
  · rintro v (_ | j)
    · exact 𝓦.w220534 (v777704 _) (by rw [w077934]; split_ifs <;> simp)
    · unfold w470249 w511624; dsimp only [Option.elim]; split_ifs; exacts [w614186.comp (hA ..) _, 𝓦.w220534 _ (.inr rfl)]
  · refine (w623061 fun _ h => h.2).trans ?_
    generalize o097893 (w394176 row c st) = r at *
    rw [w388438]; simp [w831099, Fin.card_filter_val_lt]; omega
  · rw [w088442, Fintype.sum_option, ← w088442]
    refine add_le_add (by split_ifs <;> simp) ((w623061 (q := fun j : Fin z => j < c) fun j h => by_contra
      fun hj => h (funext fun w => ite_eq_right fun e => hj e.2)).trans (by simp [w831099, Fin.card_filter_val_lt]))

lemma w123234 (κ : Fin z → w559729) : ∏ j : Fin z, w698452 (fun s => ψ s (w673364 cl j x)) (j < c) (κ j) =
    w008801 ψ c cl (fun j => v775217 (κ j)) (∀ j : Fin z, w015331 (j < c) (κ j)) x := by
  simp only [w698452, w008801, prod_mul_distrib, w781523]

end
end w357961.v810778.v900361.v895175
