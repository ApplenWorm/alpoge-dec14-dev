module

public import P.M10269
public import P.M60539
public import P.M63203

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784.w054954

def w860676 (M : w961244.{0} ℚ) : w974924 (M.tov747052.Sub Unit) where
  rel := M.rel
  of_le := M.w644840
  inf := M.w961613
  sup A B := by simpa only [v747052.Sub.v117787, v747052.Sub.w814341] using M.rel_map 1 A B
  add := M.rel_add
  strict := M.strict

section w395860
variable {C R : Type} [Preorder C] [Preorder R] {r r' : w141786 C R} {ι κ w568087 : Type}
  [Fintype ι] [Fintype κ] [Fintype w568087]

theorem w704815 {M : v747052.{0} ℚ} (U : ι → M.Sub Unit) : w270753 (fun _ _ => 1) U = univ.sup U := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun i => (congrArg (v747052.Sub.map · (U i)) e).trans (v747052.Sub.v117787 _))

theorem w264848 {M : v747052.{0} ℚ} (K : κ → M.Sub Unit) : w581994 (fun _ _ => 1) K = univ.inf K := by
  have e : (fun _ _ => 1 : Matrix Unit Unit ℚ) = 1 := by ext; simp
  exact congrArg _ (funext fun k => (congrArg (v747052.Sub.v663963 · (K k)) e).trans (v747052.Sub.w814341 _))

theorem w099302 (ρ : w256928 r) (ρ' : w256928 r') (b₀ : w568087 → R) (a : ι → C) (b : κ → R) :
    ρ.w003027 ρ' b₀ Unit (ρ.high a ⊓ ρ.low b ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.low b ⊔ ρ'.low b₀) := by
  have h := w256928.w003027.basic (ρ := ρ) (ρ' := ρ') (b₀ := b₀) a b (fun (_ : Unit) _ => 1) (fun _ _ => 1)
    (1 : Matrix Unit Unit ℚ)
  rwa [w704815, w704815, w264848, w264848, v747052.Sub.v117787, v747052.Sub.v117787, v747052.Sub.w972527,
    v747052.Sub.w972527] at h

theorem w257182 (ρ : w256928 r) (ρ' : w256928 r') (b₀ : w568087 → R) (u : C) :
    ρ.w003027 ρ' b₀ Unit (ρ.U u ⊔ ρ.low b₀) (ρ'.U u ⊔ ρ'.low b₀) := by
  simpa [w256928.high, w256928.low] using w099302 ρ ρ' b₀ (fun _ : Unit => u) (Empty.elim : Empty → R)

theorem w788145 (ρ : w256928 r) (ρ' : w256928 r') (b₀ : w568087 → R) (a : ι → C) (k : R) :
    ρ.w003027 ρ' b₀ Unit (ρ.high a ⊓ ρ.K k ⊔ ρ.low b₀) (ρ'.high a ⊓ ρ'.K k ⊔ ρ'.low b₀) := by
  simpa [w256928.low] using w099302 ρ ρ' b₀ a (fun _ : Unit => k)

theorem w478191 (ρ : w256928 r) (u : C) (a : ι → C) : ρ.high (fun o : Option ι => o.elim u a) = ρ.U u ⊔ ρ.high a :=
  le_antisymm
    (Finset.sup_le fun o _ => o.rec le_sup_left fun i => le_sup_of_le_right (le_sup (f := ρ.U ∘ a) (mem_univ i)))
    (sup_le (le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ none))
      (Finset.sup_le fun i _ => le_sup (f := ρ.U ∘ fun o : Option ι => o.elim u a) (mem_univ (some i))))

theorem w043277 (ρ : w256928 r) (k : R) (b : κ → R) : ρ.low (fun o : Option κ => o.elim k b) = ρ.K k ⊓ ρ.low b :=
  le_antisymm (le_inf (inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ none))
      (Finset.le_inf fun i _ => inf_le (f := ρ.K ∘ fun o : Option κ => o.elim k b) (mem_univ (some i))))
    (Finset.le_inf fun o _ => o.rec inf_le_left fun i => inf_le_of_right_le (inf_le (mem_univ i)))

theorem w095483 (ρ : w256928 r) (u u' : C) : ρ.high ![u, u'] = ρ.U u ⊔ ρ.U u' := by
  simp [w256928.high, Finset.univ_fin2]

theorem w906531 (ρ : w256928 r) (k k' : R) : ρ.low ![k, k'] = ρ.K k ⊓ ρ.K k' := by
  simp [w256928.low, Finset.univ_fin2]

theorem w788036 (r : w141786 C R) (b : κ → R) (a : ι → C) : 0 ≤ r.v832052 b a := NNReal.coe_nonneg _

theorem w415056 (ρ : w256928 r) (b : κ → R) (a : ι → C) (i : ι) :
    r.v832052 b (fun o : Option ι => o.elim (a i) a) = r.v832052 b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.w022303 _ _).symm.trans (Eq.trans ?_ (ρ.w022303 _ _)))
  rw [w478191, sup_eq_right.2 (show ρ.U (a i) ≤ ρ.high a from le_sup (f := ρ.U ∘ a) (mem_univ i))]

theorem w664901 (ρ : w256928 r) (b : κ → R) (a : ι → C) (k : κ) :
    r.v832052 (fun o : Option κ => o.elim (b k) b) a = r.v832052 b a := by
  refine (ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)).1
    ((ρ.w022303 _ _).symm.trans (Eq.trans ?_ (ρ.w022303 _ _)))
  rw [w043277, inf_eq_right.2 (show ρ.low b ≤ ρ.K (b k) from inf_le (mem_univ k))]

variable (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ),
  r'.N b a m = 1 * r.N b a m) (ρ : w256928 r) (ρ' : w256928 r')
include hN

theorem w401905 (u₀ u₁ u : C) (k : R) (b : κ → R) (i : κ) (hi : b i ≤ k) :
    ρ'.M.rel ((ρ'.U u₀ ⊔ ρ'.low b) ⊓ (ρ'.U u₁ ⊔ ρ'.low b)) (ρ'.U u ⊔ ρ'.K k) =
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) := by
  have word : ∀ {r : w141786 C R} (ρ : w256928 r),
      ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b)) (ρ.U u ⊔ ρ.K k) =
        ρ.M.rel ((ρ.U u₀ ⊔ ρ.low b) ⊓ (ρ.U u₁ ⊔ ρ.low b))
          (ρ.U u ⊔ ρ.low b ⊔ (ρ.high ![u₀, u] ⊓ ρ.K k ⊔ ρ.low b)) := fun ρ =>
    (w860676 ρ.M).w408171
      (inf_le_left.trans (sup_le_sup_right (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 0)) _))
      (le_sup (f := ρ.U ∘ ![u₀, u]) (mem_univ 1)) ((inf_le (mem_univ i)).trans (ρ.w438100 hi))
  rw [word, word, w256928.w003027.v557380 hN ((w257182 ρ ρ' b u₀).inf (w257182 ρ ρ' b u₁))
    ((w257182 ρ ρ' b u).sup (w788145 ρ ρ' b _ k)), ENNReal.coe_one, one_mul]

theorem w624548 (k₀ k₁ k : R) (u : C) (a : ι → C) (i : ι) (hi : u ≤ a i) :
    ρ'.M.rel (ρ'.K k ⊓ ρ'.U u) (ρ'.K k₀ ⊓ ρ'.high a ⊔ ρ'.K k₁ ⊓ ρ'.high a) =
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) := by
  let b : Unit → R := fun _ => k₀
  have word : ∀ {r : w141786 C R} (ρ : w256928 r),
      ρ.M.rel (ρ.K k ⊓ ρ.U u) (ρ.K k₀ ⊓ ρ.high a ⊔ ρ.K k₁ ⊓ ρ.high a) =
        ρ.M.rel (ρ.high (fun _ : Unit => u) ⊓ ρ.K k ⊔ ρ.low b)
          ((ρ.high a ⊓ ρ.K k₀ ⊔ ρ.low b) ⊔ (ρ.high a ⊓ ρ.K k₁ ⊔ ρ.low b)) := fun ρ => by
    have e : ρ.high (fun _ : Unit => u) = ρ.U u := by simp [w256928.high]
    rw [e, ← sup_sup_distrib_right, inf_comm (ρ.U u), inf_comm (ρ.high a), inf_comm (ρ.high a)]
    exact (w860676 ρ.M).w258699 (S := ρ.high a)
      (inf_le_right.trans ((ρ.w994005 hi).trans (le_sup (f := ρ.U ∘ a) (mem_univ i))))
      (sup_le inf_le_right inf_le_right) (le_sup_of_le_left (inf_le_inf_right _ (inf_le (mem_univ ()))))
  rw [word, word, w256928.w003027.v557380 hN (w788145 ρ ρ' b _ k) ((w788145 ρ ρ' b a k₀).sup (w788145 ρ ρ' b a k₁)),
    ENNReal.coe_one, one_mul]
end w395860

def w804732 (C : Type) (c : ℝ) : Tag C →o Tag C := ⟨Tag.up c, fun _ _ h => ⟨h.1, add_le_add_left h.2 c⟩⟩

theorem w183256 {C : Type} (c : ℝ) (t : Tag C) : (t.up c).v480196 = t.v480196.up (-c) := Tag.ext rfl (neg_add _ _)

variable {C R : Type} {r : w879198 C R} (h : r.w633124) (ρ : w256928 r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem w988724 (c : ℝ) (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) :
    (r.pull (w804732 C c) (w804732 R c)).N b a m = 1 * r.N b a m := by
  refine NNReal.eq ?_
  change (r.N (Tag.up c ∘ b) (Tag.up c ∘ a) m : ℝ) = _
  rw [h.col, h.row, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, one_mul]

theorem w030880 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high (Tag.up c ∘ a)) (ρ.low b) = .ofReal (Real.exp c) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.w022303, ρ.w022303, ← ENNReal.ofReal_mul (Real.exp_pos c).le]
  exact congrArg _ (h.col _ _ _ _)

theorem w481776 (c : ℝ) (a : ι → Tag C) (b : κ → Tag R) :
    ρ.M.rel (ρ.high a) (ρ.low (Tag.up c ∘ b)) = .ofReal (Real.exp (-c)) * ρ.M.rel (ρ.high a) (ρ.low b) := by
  rw [ρ.w022303, ρ.w022303, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact congrArg _ (h.row _ _ _ _)

end w357961.v174784.w054954
