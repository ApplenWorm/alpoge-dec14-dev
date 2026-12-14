module

public import P.M33392

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
namespace w901829
variable {A : v746865} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

omit [Fintype ι] in
theorem w208474 {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem w536719 (e : ι ≃ κ) (x : ι → A.M.W) : w357961.v089970 A.M.W (w223589 ℚ e) x = x ∘ e.symm := by
  funext k
  classical
  simp [w357961.v089970, w223589, ← Equiv.eq_symm_apply]

theorem w655294 (x : ι ⊕ κ → A.M.W) : w357961.v089970 A.M.W (w837720 ℚ (w179921 ι κ)) x = x ∘ Sum.inl := by
  funext i
  simp [w357961.v089970, w179921]

omit [Fintype ι] in
theorem w830084 (x : κ → A.M.W) : w357961.v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j
  cases j <;> simp [w357961.v089970, w788089, Sum.inr.injEq]

theorem v860310 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem w081799 {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (w550236 S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (v639631 e S).1 ↔ x ∘ e ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [w536719]
    simpa [Function.comp_def] using hz
  · intro h
    exact ⟨x ∘ e, h, by rw [w536719]; funext k; simp⟩

theorem w799330 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← w830084]
  rfl

theorem w113936 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (w771921 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z ∘ Sum.inr, ?_⟩
    rwa [w655294, Sum.elim_comp_inl_inr]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [w655294]; rfl⟩

theorem v048871 {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  classical
  have key : ∀ s : Finset κ, x ∈ (s.inf B).1 ↔ ∀ j ∈ s, x ∈ (B j).1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact iff_of_true Submodule.mem_top (by simp)
    | insert j s _ ih =>
      rw [Finset.inf_insert, Finset.forall_mem_insert, ← ih]
      exact Submodule.mem_inf
  rw [← Finset.inf_univ_eq_iInf, key]
  simp

theorem w380618 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (w904492.w264436 U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [w904492.w264436, v048871]
  refine forall_congr' fun j => ?_
  change w357961.v089970 A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1
  classical
  funext u
  simp [w357961.v089970]

theorem w792196 {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (w427422 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := by
  simp only [w427422, v747052.Sub.v361912, Submodule.mem_iInf]
  rfl

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem w096767 : v639631 (Equiv.refl ι) S = S := w208474 fun _ => w805911

theorem w513568 (e : ι ≃ κ) (f : κ ≃ μ) : v639631 (e.trans f) S = v639631 f (v639631 e S) :=
  w208474 fun _ => by simp only [w805911]; rfl

theorem w810751 {e : ι ≃ κ} (h : v639631 e S = T) : v639631 e.symm T = S := by
  rw [← h, ← w513568, Equiv.self_trans_symm, w096767]

theorem w835936 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    v639631 (e.sumCongr f) (w550236 S T) = w550236 (v639631 e S) (v639631 f T) :=
  w208474 fun _ => by simp only [w805911, w081799]; rfl

theorem w657271 : v639631 (Equiv.sumComm ι κ) (w550236 S T) = w550236 T S :=
  w208474 fun _ => by simp only [w805911, w081799]; exact and_comm

theorem w672240 : v639631 (Equiv.sumAssoc ι κ μ) (w550236 (w550236 S T) V) = w550236 S (w550236 T V) :=
  w208474 fun _ => by simp only [w805911, w081799]; exact and_assoc

def w857302 (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem w082008 : v639631 (w857302 ι κ μ) (w550236 S (w550236 T V)) = w550236 T (w550236 S V) :=
  w208474 fun _ => by simp only [w805911, w081799]; exact and_left_comm

theorem w712731 [IsEmpty κ] : v639631 (Equiv.sumEmpty ι κ) (w550236 S T) = S := by
  refine w208474 fun x => ?_
  rw [w805911, w081799, Subsingleton.elim (_ ∘ Sum.inr) (0 : κ → A.M.W)]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem w791961 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := by
  refine w208474 fun x => ?_
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem w558624 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    w904492.w264436 (Sum.elim U U') = w550236 (w904492.w264436 U) (w904492.w264436 U') :=
  w208474 fun _ => by simp only [w081799, w380618, Sum.forall]; rfl

theorem w823166 (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : v639631 e (w904492.w264436 U) = w904492.w264436 (U ∘ e.symm) := by
  refine w208474 fun x => ?_
  simp only [w805911, w380618]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem w778425 (U : A.M.Sub Unit) : w904492.w264436 (fun _ : Unit => U) = U := by
  refine w208474 fun x => ?_
  rw [w380618, Unique.forall_iff]

theorem w738055 : w904492.w264436 (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := by
  refine w208474 fun x => ?_
  simp only [w380618, v860310, funext_iff, Pi.zero_apply, forall_const]

def w436325 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem w680397 (n : ℕ) : v639631 (w436325 ι n) (w550236 S (w427422 n S)) = w427422 (n + 1) S :=
  w208474 fun _ => by simp only [w805911, w081799, w792196, Fin.forall_fin_succ]; rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem w084757 : flat (v639631 (Equiv.sumSumSumComm ι κ μ ν) (w550236 Q (w550236 V T'))) = w550236 (flat Q) T' := by
  refine w208474 fun x => ?_
  simp only [w799330, w805911, w081799]
  refine and_congr (iff_of_eq ?_) (and_iff_right V.1.zero_mem)
  congr 1
  funext j
  cases j <;> rfl

theorem w765108 : w771921 (v639631 (Equiv.sumSumSumComm ι κ μ ν) (w550236 Q (w550236 V T'))) = w550236 (w771921 Q) V := by
  refine w208474 fun x => ?_
  simp only [w113936, w805911, w081799]
  constructor
  · rintro ⟨z, hQ, hV, -⟩
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, hV⟩
    convert hQ using 1
    funext j
    cases j <;> rfl
  · rintro ⟨⟨z, hQ⟩, hV⟩
    refine ⟨Sum.elim z 0, ?_, hV, T'.1.zero_mem⟩
    convert hQ using 1
    funext j
    cases j <;> rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem w771513 : w179921 (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (w179921 ι κ) 0 0 (w179921 μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  classical
  ext (i | i) ((j | j) | (j | j)) <;> simp [w179921, Sum.inl.injEq, Sum.inr.injEq]

theorem w056672 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    w179921 κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  classical
  ext k i
  simp [w179921, Matrix.mul_apply]

end w901829
end v746865
end w357961
