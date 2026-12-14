module

public import P.M76933

@[expose] public section

open Finset

namespace w357961

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E] [DecidableEq E]
  {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def w729668 (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop := ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (w729668 en v y y') := by
  unfold w729668; infer_instance

theorem w658877 (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    w488702 T (w372561 en A) x = ∑ y : ∀ e, A e, ∏ v, ∑ w, if w729668 en v w y then T v (x v) w else 0 := by
  simp only [w488702, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff]
  rw [Fintype.sum_eq_single fun e => z (en e false) e]
  · have : (∀ v, w729668 en v (z v) fun e => z (en e false) e) ↔ ∀ e, z (en e false) e = z (en e true) e := by
      refine ⟨fun h e => (h _ e true rfl).symm, ?_⟩
      rintro h _ e (_ | _) rfl
      exacts [rfl, (h e).symm]
    simp [w372561, this]
  · intro y hy
    exact ite_eq_right fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem w356815.w300280 (h : w356815 S (w372561 en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', w729668 en v y y' → a v x y = a v x y') ∧ ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if w729668 en v w y then T v x w else 0, fun v x y y' h => ?_, fun x => ?_⟩
  · refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    exact forall₃_congr fun e b he => by rw [h e b he]
  · simp only [hT, w658877, Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem w356815.w809748 [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', w729668 en v y y' → a v x y = a v x y') (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    w356815 S (w372561 en A) := by
  obtain ⟨y₀⟩ : Nonempty (∀ e, A e) := inferInstance
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  rw [h, w658877]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  beta_reduce
  have hs : w729668 en v (fun e => if ∀ b, en e b ≠ v then y₀ e else y e) y :=
    fun e b he => ite_eq_right fun h => h b he
  rw [Fintype.sum_eq_single fun e => if ∀ b, en e b ≠ v then y₀ e else y e]
  · rw [ite_eq_left hs, ite_eq_left fun e he => ite_eq_left he, ha v _ _ _ hs]
  · intro w hw
    split_ifs with h1 h2
    · refine absurd (funext fun e => ?_) hw
      split_ifs with he
      · exact h2 e he
      · push Not at he
        exact he.elim (h1 e)
    · simp
    · rfl

theorem w356815.w570537 [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ) (ha : ∀ f x y y', w729668 en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : w356815 S (w372561 en A) := by
  refine w356815.w809748 (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hy => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf
      exact ha f _ _ _ hy
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    refine congrArg _ (prod_congr rfl fun f _ => ?_)
    rw [Fintype.prod_eq_single (loc f)]
    · simp
    · exact fun v w573381 => dite_eq_right w573381.symm

theorem w444441 {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type} [∀ e, Fintype (A e)]
    [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    w356815 (w372561 (fun e' => en (r e')) A) (w372561 en B) := by
  have hι : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e => by
    refine Function.Embedding.nonempty_of_card_le (le_of_eq_of_le ?_ (h e))
    rw [Fintype.card_pi, prod_subtype (F := inferInstance) (p := fun e' => r e' = e) _ (by simp)]
  obtain ⟨ι⟩ : Nonempty (∀ e, (∀ e' : {e' // r e' = e}, A e') ↪ B e) := inferInstance
  refine w356815.sub' (fun _ z e => ι e fun e' => z e') fun z => if_congr ?_ rfl rfl
  simp only [EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact ⟨fun h e e' => by have := h e'; rwa [e'.2] at this, fun h e' => h _ ⟨e', rfl⟩⟩

theorem w281021 (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) : w356815 (w372561 en A) (w372561 en B) :=
  w444441 id fun e => by simpa [filter_eq'] using h e

abbrev w962155 (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  w356815 S (w372561 en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem w962155.v665726 [Nonempty V] : w962155 en (0 : (∀ v, X v) → ℚ) n :=
  ⟨fun _ _ _ => 0, fun _ => by simp [w488702]⟩

theorem w962155.v122109 : w962155 en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  w356815.sub' (fun _ _ _ => 0) fun _ => by simp [w372561]

theorem w962155.mono (h : w962155 en S n) (hn : ∀ e, n e ≤ n' e) : w962155 en S n' :=
  h.trans (w281021 (by simpa using hn))

protected theorem w962155.w595371 {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ} (h : w962155 en S n)
    (h' : w962155 en T n') : w962155 en (w595371 S T) fun e => n e * n' e := by
  have h1 : w356815 (w595371 (w372561 en fun e => Fin (n e)) (w372561 en fun e => Fin (n' e)))
      (w372561 en fun e => Fin (n e) × Fin (n' e)) :=
    w356815.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
      simp only [w595371, w372561, Prod.mk.injEq, forall_and, ite_and, ite_mul, one_mul, zero_mul]
  exact ((w356815.w595371 h h').trans h1).trans (w281021 (by simp))

protected theorem w962155.w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ} (h : ∀ i, w962155 en (S i) (n i)) :
    w962155 en (w127807 S) fun e => ∏ i, n i e := by
  have h1 : w356815 (w127807 fun i => w372561 en fun e => Fin (n i e)) (w372561 en fun e => ∀ i, Fin (n i e)) :=
    w356815.sub' (fun _ z e i => z i e) fun z => by
      simp only [w127807, w372561, prod_ite_zero, mem_univ, true_imp_iff, prod_const_one, funext_iff]
      exact if_congr forall_comm rfl rfl
  exact ((w356815.w127807 h).trans h1).trans (w281021 (by simp))

end w357961
