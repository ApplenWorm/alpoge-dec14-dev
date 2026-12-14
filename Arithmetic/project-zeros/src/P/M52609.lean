module

public import P.M80369

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w402820

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w502244.w151795

section Blocks

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805]
  [DecidableEq w776805] (e : w561867 Pl w776805 σ)


variable {w : w883580.w178017}

def w945251 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, w889322 w (ZMod (Q α))) : ∀ β, w889322 w (w036615 e Q β)
  | .inl π => w889322.v361912 fun α => F (inj e π α)
  | .inr i => F (e (Sum.inr i))


theorem w101038 {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → w889322 w Γ) (X : w131897 → Γ) :
    (w974497 F).Y X = w381257 Finset.univ fun i => (F i).Y X := by
  unfold w974497 w381257
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    rfl

omit [DecidableEq σ] [DecidableEq Pl] [DecidableEq w776805] in
theorem w086091 {M : Type} [AddCommMonoid M] (f : σ → M) :
    ∑ α, f α = ∑ β : Pl ⊕ w776805, Sum.elim (fun π => ∑ α₂ : w006770, f (inj e π α₂)) (fun i => f (e (Sum.inr i))) β := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1

theorem w661253 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, w889322 w (ZMod (Q α))) (X : w131897 → Box Q)
    (hX : w369767 X) : (w889322.v361912 F).Y X = (w889322.v361912 (w945251 e F)).Y fun o => v453658 e Q (X o) := by
  have hU := (w834876 (E := fun α o => X o α)).mp hX
  obtain ⟨K, hK, hmem, -⟩ := w525773 hU.2 (x := fun α => (F α).Y fun o => X o α)
    fun α => ⟨w518011 ((F α).mean _ (hU.1 α)), (F α).fix _ (hU.1 α)⟩
  have w573381 : ∀ β, (w945251 e F β).Y (fun o => v453658 e Q (X o) β) =
      Sum.elim (fun π => w381257 Finset.univ fun α₂ : w006770 => (F (inj e π α₂)).Y fun o => X o (inj e π α₂))
        (fun i => (F (e (Sum.inr i))).Y fun o => X o (e (Sum.inr i))) β := by
    rintro (π | i) <;> rfl
  show w381257 Finset.univ (fun α => (F α).Y fun o => X o α) =
    w381257 Finset.univ fun β => (w945251 e F β).Y fun o => v453658 e Q (X o) β
  rw [funext w573381]
  refine hK.w159539 (fun α _ => hmem α) ?_ ?_
  · rintro (π | i) _
    · exact w883580.w517659 hK _ fun α₂ _ => hmem _
    · exact hmem _
  · intro z hz
    rw [w086091 e]
    refine Finset.sum_congr rfl ?_
    rintro (π | i) _
    · exact (w368836.w862793 hK hz fun α₂ _ => hmem _).symm
    · rfl

def w273520 (a : ℕ) (Q : σ → ℕ) (π : Pl) (Y : Box (e₂.w342685 a (w340002 e Q π))) : ZMod (e.w342685 a Q (e.up π)) :=
  ((Y (.inl ((), 0))).val : ZMod (e.w342685 a Q (e.up π)))

def w927601 {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) : ZMod m ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun y := (y.val : ZMod m)
  left_inv x := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  right_inv y := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]

theorem w155344 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : v527728 f) (g : Δ ≃ Δ') : v527728 (g ∘ f) := by
  intro c
  have h1 := hf (g.symm c)
  have h2 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Equiv.eq_symm_apply])
  rw [h2, ← Fintype.card_congr g, h1]

theorem w321074 (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.w342685 a Q α)] (π : Pl) :
    v527728 (w273520 e a Q π) := by
  have h : w273520 e a Q π = w927601 (w897329 e Q a π (Sum.inl ((), 0))).symm ∘ proj (Sum.inl ((), 0)) := rfl
  rw [h]
  exact w155344 (w370506 _) _

def w261431 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q)
    (J' : ∀ α, w889322 w (ZMod (e.w342685 a Q α))) (w757713 : ∀ π, w889322 w (ZMod (Q (e.lo π)))) : ∀ β, w889322 w (w753355 e a Q β)
  | .inl π => add (v663963 (w273520 e a Q π) (w321074 e a Q π) (J' (e.up π)))
      (v663963 (e₂.w919783 a) (e₂.w974005 (w305608 e ha π)) (w757713 π))
  | .inr i => J' (e (Sum.inr i))


omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] [DecidableEq w776805] in
theorem w768989 {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    (((x.val : ZMod m)).val : ZMod n) = x := by
  subst h; simp

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype w776805] [DecidableEq w776805] in
theorem w059623 {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    ((x.val : ZMod m)).val = x.val := by
  subst h; simp

theorem w904483 {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (π : Pl) (x : Box (e.w342685 a Q)) :
    w273520 e a Q π (w794158 e a Q x (.inl π)) = x (e.up π) :=
  w768989 (w897329 e Q a π (.inl ((), 0))) (x (e.up π))

theorem w961305 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (π : Pl)
    (x : Box (e.w342685 a Q)) :
    e₂.w919783 a (w794158 e a Q x (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) = w208934 e a π x := by
  have h1 : ((w794158 e a Q x (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) (e₂.up ())).val = (x (e.up π)).val :=
    w059623 (w897329 e Q a π (.inl ((), 0))) (x (e.up π))
  have h2 : ((w794158 e a Q x (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) (e₂.lo ())).val = (x (e.lo π)).val :=
    w059623 (w897329 e Q a π (.inl ((), 1))) (x (e.lo π))
  have h3 : e₂.w146183 a (w794158 e a Q x (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) () = e.w146183 a x π := by
    simp only [w561867.w146183, h1, h2]
  show ((e₂.w146183 a (w794158 e a Q x (.inl π) : Box (e₂.w342685 a (w340002 e Q π))) () : ℕ) : ZMod (Q (e.lo π))) = _
  rw [h3]
  rfl

theorem w296108 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q)
    (J' : ∀ α, w889322 w (ZMod (e.w342685 a Q α))) (w757713 : ∀ π, w889322 w (ZMod (Q (e.lo π)))) (X' : w131897 → Box (e.w342685 a Q))
    (hX' : w369767 X') : (w655110 e ha J' w757713).Y X' = (w889322.v361912 (w261431 e ha J' w757713)).Y fun o => w794158 e a Q (X' o) := by
  have hW : w369767 fun o => w794158 e a Q (X' o) := w723595 (w080701.w546029 (w376926 e a Q)) X' hX'
  have hU := (w834876 (E := fun β o => w794158 e a Q (X' o) β)).mp hW
  set x : Pl ⊕ w776805 → w.A.M.F := fun β => (w261431 e ha J' w757713 β).Y fun o => w794158 e a Q (X' o) β with hx
  obtain ⟨K, hK, hmem, -⟩ := w525773 hU.2 (x := x)
    fun β => ⟨w518011 ((w261431 e ha J' w757713 β).mean _ (hU.1 β)), (w261431 e ha J' w757713 β).fix _ (hU.1 β)⟩
  have w618899 : ∀ π, (add (v663963 (proj (e.up π)) (w370506 _) (J' (e.up π)))
      (v663963 (w208934 e a π) (w550591 e ha π) (w757713 π))).Y X' = x (.inl π) := by
    intro π
    show (J' (e.up π)).Y (fun o => X' o (e.up π)) ⊞₂ (w757713 π).Y (fun o => w208934 e a π (X' o)) =
      (J' (e.up π)).Y (fun o => w273520 e a Q π (w794158 e a Q (X' o) (.inl π))) ⊞₂
        (w757713 π).Y (fun o => e₂.w919783 a (w794158 e a Q (X' o) (.inl π) : Box (e₂.w342685 a (w340002 e Q π))))
    simp only [w904483, w961305]
  have hA : w381257 Finset.univ (fun π => x (.inl π)) ∈ K := w883580.w517659 hK _ fun π _ => hmem _
  have hB : w381257 Finset.univ (fun i => x (.inr i)) ∈ K := w883580.w517659 hK _ fun i _ => hmem _
  have h2 := w080701.w441121 ![w381257 Finset.univ (fun π => x (.inl π)), w381257 Finset.univ (fun i => x (.inr i))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  calc (w655110 e ha J' w757713).Y X'
      = w381257 Finset.univ (fun π => x (.inl π)) ⊞₂ w381257 Finset.univ (fun i => x (.inr i)) := by
        show (w974497 _).Y X' ⊞₂ (w974497 _).Y X' = _
        rw [w101038, w101038]
        congr 1
        · congr 1
          funext π
          exact w618899 π
    _ = w381257 Finset.univ x := by
        rw [← h2]
        refine hK.w159539 ?_ (fun β _ => hmem β) ?_
        · intro j _
          fin_cases j
          · exact hA
          · exact hB
        · intro z hz
          rw [Fin.sum_univ_two, Fintype.sum_sum_type]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [w368836.w862793 hK hz fun π _ => hmem _, w368836.w862793 hK hz fun i _ => hmem _]


end Blocks

end w920300.w402820
