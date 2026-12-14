module

public import P.M35571
public import P.M87689

@[expose] public section

open Finset

namespace w357961

namespace w080086

variable {g : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem w427301 (c : w379801 g → ℚ) (B : w379801 g → (w651222 → Q) → ℚ) :
    v923275 (fun s => c s • B s) = (∏ s, c s) • v923275 B := by
  funext x
  simp [v923275, prod_mul_distrib, mul_sum]

theorem w747261 {ι : w379801 g → Type} [∀ s, Fintype (ι s)] (B : ∀ s, ι s → (w651222 → Q) → ℚ)
    (x : v879065 g → Q) :
    v923275 (fun s z => ∑ i, B s i z) x = ∑ i : ∀ s, ι s, v923275 (fun s => B s (i s)) x := by
  simp only [v923275, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

def w804630 (a : w379801 g → w651222 → Q → ℤ) (x : v879065 g → Q) (j : w552288 g) : ℤ :=
  ∑ t : Q, if ∀ p, v614483 p = j → t = x p then ∏ s, ∏ l, if w544040 s l = j then a s l t else 1 else 0

theorem w836161 (a : w379801 g → w651222 → Q → ℤ) (x : v879065 g → Q) :
    v923275 (fun s z => ∏ l, (a s l (z l) : ℚ)) x = ∏ j, (w804630 a x j : ℚ) := by
  simp only [w804630, Int.cast_sum, Int.cast_ite, Int.cast_prod, Int.cast_one, Int.cast_zero,
    prod_univ_sum, Fintype.piFinset_univ, prod_ite_zero, v923275]
  refine sum_congr rfl fun e _ => ?_
  congr 1
  · exact propext ⟨fun h j _ p hp => hp ▸ h p, fun h p => h _ (mem_univ _) p rfl⟩
  · simp [prod_comm (s := (univ : Finset (w552288 g)))]

theorem w313664 {a a' : w379801 g → w651222 → Q → ℤ} {x x' : v879065 g → Q} {j : w552288 g}
    (ha : ∀ s l, w544040 s l = j → a s l = a' s l) (hx : ∀ p, v614483 p = j → x p = x' p) :
    w804630 a x j = w804630 a' x' j := by
  refine sum_congr rfl fun t _ => if_congr (forall_congr' fun p => forall_congr' fun hp => by
    rw [hx p hp]) (prod_congr rfl fun s _ => prod_congr rfl fun l _ => ?_) rfl
  split_ifs with h <;> simp [ha s l, h]

noncomputable def w171821 {E : Type} (sz : w379801 g → E → ℕ) :
    (∀ w : w379801 g × E ⊕ v879065 g, Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w))
      ≃ (∀ s i, Fin (sz s i)) × (v879065 g → Q) where
  toFun y := (fun s i => y (.inl (s, i)), fun p => (Fintype.equivFin Q).symm (y (.inr p)))
  invFun y w := match w with
    | .inl w => y.1 w.1 w.2
    | .inr p => Fintype.equivFin Q (y.2 p)
  left_inv y := by
    funext w
    rcases w with w | p
    · rfl
    · exact Equiv.apply_symm_apply _ _
  right_inv y := Prod.ext rfl (funext fun _ => Equiv.symm_apply_apply _ _)

theorem w821274 {Λ E : Type} [Nonempty Q] [Fintype Λ] [DecidableEq Λ] [Fintype E]
    [DecidableEq E] (en : E → Bool → w651222) (R : w379801 g → (w651222 → Q) → ℚ) (sz : w379801 g → E → ℕ)
    (w240261 : ∀ s i, 0 < sz s i) (hR : ∀ s, w356815 (R s) (w372561 en fun i => Fin (sz s i)))
    (π : w552288 g → Λ) (hm : v879065 g → Λ) :
    w356815 (push hm (v923275 R))
      (w372561 (E := w379801 g × E ⊕ v879065 g)
        (Sum.elim (fun w b => π (w544040 w.1 (en w.2 b))) fun e b => cond b (hm e) (π (v614483 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  have : ∀ w : w379801 g × E ⊕ v879065 g,
      Nonempty (Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
    rintro (w | p)
    exacts [⟨⟨0, w240261 _ _⟩⟩, ⟨⟨0, Fintype.card_pos⟩⟩]
  choose a ha hR using fun s => (hR s).w300280
  refine w356815.w570537 (Sum.elim π hm)
    (Sum.elim (fun j _ y => w804630 (fun s l t => a s l t ((w171821 sz y).1 s))
      (w171821 sz y).2 j) fun p x y => if (w171821 sz y).2 p = x p then 1 else 0) ?_ ?_
  · rintro (j | p) x y y' hy
    · exact w313664 (fun s l hl => funext fun t => ha s l t _ _ fun i b hi =>
        hy (.inl (s, i)) b (by simp [hi, hl]))
        fun p hp => congrArg (Fintype.equivFin Q).symm (hy (.inr p) false (by simp [hp]))
    · simp only [Sum.elim_inr]
      rw [show (w171821 sz y).2 p = (w171821 sz y').2 p from
        congrArg (Fintype.equivFin Q).symm (hy (.inr p) true rfl)]
  · intro z
    rw [← (w171821 sz).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply]
    rw [show R = fun s x => ∑ y, ∏ l, (a s l (x l) y : ℚ) from funext fun s => funext (hR s),
      push, w747261]
    refine sum_congr rfl fun w660904 _ => ?_
    rw [Fintype.sum_eq_single fun p => z (hm p) p]
    · simp [w836161 (fun s l t => a s l t (w660904 s))]
    · intro w379932 hxe
      obtain ⟨p, hp⟩ := Function.ne_iff.1 hxe
      rw [prod_eq_zero (mem_univ p) (by simp [hp]), mul_zero]

end w080086

end w357961
