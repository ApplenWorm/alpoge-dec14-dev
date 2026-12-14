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
theorem w208474 {S T : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ T.1) : S = T := v747052.Sub.ext h

omit [Fintype κ] in
theorem w536719 (e : ι ≃ κ) (x : ι → A.M.W) : w357961.v089970 A.M.W (w223589 ℚ e) x = x ∘ e.symm := by
  classical
  funext k; simp [w830422, w223589, ← Equiv.eq_symm_apply]

theorem w655294 (x : ι ⊕ κ → A.M.W) : w357961.v089970 A.M.W (w837720 ℚ (w179921 ι κ)) x = x ∘ Sum.inl := by
  funext i; simp [w830422, w837720, w179921]

omit [Fintype ι] in
theorem w830084 (x : κ → A.M.W) : w357961.v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; rcases j with i | k <;> simp [w830422, w837720, w788089]

theorem v860310 {x : ι → A.M.W} : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem w081799 {S : A.M.Sub ι} {T : A.M.Sub κ} {x : ι ⊕ κ → A.M.W} :
    x ∈ (w550236 S T).1 ↔ x ∘ Sum.inl ∈ S.1 ∧ x ∘ Sum.inr ∈ T.1 := Iff.rfl

theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (v639631 e S).1 ↔ x ∘ e ∈ S.1 := by
  rw [v747052.Sub.v501117]
  refine ⟨?_, fun h => ⟨x ∘ e, h, by rw [w536719]; funext k; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [w536719, Function.comp_def] using hy

theorem w799330 {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} : x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [v747052.Sub.v205885, w830084]

theorem w113936 {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} : x ∈ (w771921 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [v747052.Sub.v501117]
  refine ⟨fun ⟨y, hy, h⟩ => ⟨y ∘ Sum.inr, ?_⟩, fun ⟨z, hz⟩ => ⟨_, hz, by rw [w655294 (A := A)]; exact Sum.elim_comp_inl x z⟩⟩
  rw [← h, w655294 (A := A) y, Sum.elim_comp_inl_inr]; exact hy

theorem v048871 {B : κ → A.M.Sub ι} {x : ι → A.M.W} : x ∈ (⨅ j, B j).1 ↔ ∀ j, x ∈ (B j).1 := by
  let C : A.M.Sub ι := ⟨⨅ j, (B j).1, A.M.tov747052.v884146 fun j => (B j).2⟩
  have hC : IsGLB (Set.range B) C := ⟨by rintro _ ⟨j, rfl⟩; exact (iInf_le (fun j => (B j).1) j : (⨅ j, (B j).1) ≤ (B j).1),
    fun D hD => (le_iInf fun j => hD ⟨j, rfl⟩ : D.1 ≤ ⨅ j, (B j).1)⟩
  rw [isGLB_iInf.unique hC]; exact Submodule.mem_iInf _

theorem w380618 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (w904492.w264436 U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  classical
  rw [w904492.w264436, v048871]; refine forall_congr' fun j => ?_
  change w357961.v089970 A.M.W _ x ∈ (U j).1 ↔ _
  congr! 1; funext u; simp [v089970]

theorem w792196 {n : ℕ} {S : A.M.Sub ι} {x : ι × Fin n → A.M.W} :
    x ∈ (w427422 n S).1 ↔ ∀ j, (fun i => x (i, j)) ∈ S.1 := v747052.Sub.v089462

variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ}

theorem w096767 : v639631 (Equiv.refl ι) S = S := w208474 fun x => by rw [w805911]; rfl

theorem w513568 (e : ι ≃ κ) (f : κ ≃ μ) : v639631 (e.trans f) S = v639631 f (v639631 e S) := w208474 fun x => by rw [w805911, w805911, w805911]; rfl

theorem w810751 {e : ι ≃ κ} (h : v639631 e S = T) : v639631 e.symm T = S := by
  subst h
  exact w208474 fun x => by
    rw [w805911, w805911, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

theorem w835936 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') :
    v639631 (e.sumCongr f) (w550236 S T) = w550236 (v639631 e S) (v639631 f T) := w208474 fun x => by
  rw [w805911, w081799, w081799, w805911, w805911]
  rfl

theorem w657271 : v639631 (Equiv.sumComm ι κ) (w550236 S T) = w550236 T S := w208474 fun x => by
  rw [w805911, w081799, w081799]
  exact and_comm

theorem w672240 : v639631 (Equiv.sumAssoc ι κ μ) (w550236 (w550236 S T) V) = w550236 S (w550236 T V) := w208474 fun x => by
  rw [w805911, w081799, w081799, w081799, w081799, and_assoc]
  rfl

def w857302 (ι κ μ : Type) : ι ⊕ (κ ⊕ μ) ≃ κ ⊕ (ι ⊕ μ) where
  toFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  invFun := Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

theorem w082008 : v639631 (w857302 ι κ μ) (w550236 S (w550236 T V)) = w550236 T (w550236 S V) := w208474 fun x => by
  rw [w805911, w081799, w081799, w081799, w081799]
  exact and_left_comm

theorem w712731 [IsEmpty κ] : v639631 (Equiv.sumEmpty ι κ) (w550236 S T) = S := w208474 fun x => by
  rw [w805911, w081799]
  have h0 : (x ∘ ⇑(Equiv.sumEmpty ι κ)) ∘ Sum.inr = 0 := funext fun k => isEmptyElim k
  rw [h0]
  exact and_iff_left T.1.zero_mem

omit [Fintype ι] in
theorem w791961 [IsEmpty ι] (S S' : A.M.Sub ι) : S = S' := w208474 fun x => by
  rw [Subsingleton.elim x 0]
  exact iff_of_true S.1.zero_mem S'.1.zero_mem

theorem w558624 (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) :
    w904492.w264436 (Sum.elim U U') = w550236 (w904492.w264436 U) (w904492.w264436 U') := w208474 fun x => by
  rw [w380618, w081799, w380618, w380618, Sum.forall]
  rfl

theorem w823166 (e : ι ≃ κ) (U : ι → A.M.Sub Unit) : v639631 e (w904492.w264436 U) = w904492.w264436 (U ∘ e.symm) := w208474 fun x => by
  rw [w805911, w380618, w380618]
  exact ⟨fun h k => by simpa using h (e.symm k), fun h i => by simpa using h (e i)⟩

theorem w778425 (U : A.M.Sub Unit) : w904492.w264436 (fun _ : Unit => U) = U := w208474 fun x => by
  rw [w380618]
  exact ⟨fun h => h (), fun h _ => h⟩

theorem w738055 : w904492.w264436 (fun _ : ι => (⊥ : A.M.Sub Unit)) = ⊥ := w208474 fun x => by
  rw [w380618, v860310]
  exact ⟨fun h => funext fun i => congrFun (v860310.1 (h i)) (), by rintro rfl j; exact v860310.2 rfl⟩

def w436325 (ι : Type) (n : ℕ) : ι ⊕ ι × Fin n ≃ ι × Fin (n + 1) where
  toFun := Sum.elim (fun i => (i, 0)) fun p => (p.1, p.2.succ)
  invFun p := Fin.cases (Sum.inl p.1) (fun j => Sum.inr (p.1, j)) p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases <;> rfl

theorem w680397 (n : ℕ) : v639631 (w436325 ι n) (w550236 S (w427422 n S)) = w427422 (n + 1) S := w208474 fun x => by
  rw [w805911, w081799, w792196, w792196, Fin.forall_fin_succ]
  rfl

variable {Q : A.M.Sub (ι ⊕ κ)} {T' : A.M.Sub ν}

theorem w084757 : flat (v639631 (Equiv.sumSumSumComm ι κ μ ν) (w550236 Q (w550236 V T'))) = w550236 (flat Q) T' := w208474 fun x => by
  rw [w799330, w805911, w081799, w081799, w081799, w799330]
  have h1 : (Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inl =
      Sum.elim (0 : ι → A.M.W) (x ∘ Sum.inl) := by funext j; rcases j with i | k <;> rfl
  have h2 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inl = 0 :=
    funext fun _ => rfl
  have h3 : ((Sum.elim (0 : ι ⊕ μ → A.M.W) x ∘ ⇑(Equiv.sumSumSumComm ι κ μ ν)) ∘ Sum.inr) ∘ Sum.inr =
      x ∘ Sum.inr := funext fun _ => rfl
  rw [h1, h2, h3]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, V.1.zero_mem, h.2⟩⟩

theorem w765108 : w771921 (v639631 (Equiv.sumSumSumComm ι κ μ ν) (w550236 Q (w550236 V T'))) = w550236 (w771921 Q) V := w208474 fun x => by
  rw [w113936, w081799, w113936]
  constructor
  · rintro ⟨z, hz⟩
    rw [w805911, w081799, w081799] at hz
    refine ⟨⟨z ∘ Sum.inl, ?_⟩, ?_⟩
    · convert hz.1 using 1
      funext j; rcases j with i | k <;> rfl
    · convert hz.2.1 using 1
      funext m; rfl
  · rintro ⟨⟨w, hw⟩, w573381⟩
    refine ⟨Sum.elim w 0, ?_⟩
    rw [w805911, w081799, w081799]
    refine ⟨?_, ?_, ?_⟩
    · convert hw using 1
      funext j; rcases j with i | k <;> rfl
    · exact w573381
    · convert T'.1.zero_mem using 1
      funext n; rfl

omit [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] in
theorem w771513 : w179921 (ι ⊕ μ) (κ ⊕ ν) = (Matrix.fromBlocks (w179921 ι κ) 0 0 (w179921 μ ν)).submatrix
    (Equiv.refl _).symm (Equiv.sumSumSumComm ι κ μ ν).symm := by
  ext r c
  rcases r with i | m <;> rcases c with (i' | m') | (k' | n') <;>
    simp [w179921, Matrix.fromBlocks, Matrix.submatrix, Equiv.sumSumSumComm] <;> split_ifs <;> simp_all

theorem w056672 [DecidableEq ι] (t : Matrix κ ι ℤ) :
    w179921 κ ι * Matrix.fromRows t (1 : Matrix ι ι ℤ) = t := by
  ext k i
  simp [Matrix.mul_apply, w179921, Matrix.fromRows_apply_inl]

end w901829
end v746865
end w357961
