import P.M47764

noncomputable section
namespace w439130.w078010
open NumberField Matrix
open scoped Classical

namespace w200448

theorem w098786 {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def w139599 (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem w233056 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (w053625 d B *ᵥ a) 0 = d * a 0 := by
  simp [w053625, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem w124312 (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (w053625 d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [w053625, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem w236001 (w : FinitePlace F) :
    w094627 (n + 1) w = ((w094627 1 w).prod (w094627 n w)).comap (w139599 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem w733833 (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    w277190 w (w053625 d B) =
      ((w277190 w !![d]).prod (w277190 w B)).comap (w139599 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((w053625 d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, w233056, w124312]
  simp [Matrix.mulVec, dotProduct]

end w200448

theorem w126348 : w200448 := by
  intro F _ _ n w d B
  unfold w180521
  change (w094627 (n + 1) w).relIndex (w277190 w (w053625 d B)) =
    (w094627 1 w).relIndex (w277190 w !![d]) * (w094627 n w).relIndex (w277190 w B)
  rw [w200448.w236001, w200448.w733833,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (w200448.w139599 F n).symm.injective,
    w200448.w098786]

end w439130.w078010
