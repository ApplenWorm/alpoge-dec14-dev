module

public import P.M08298
public import P.M03621
public import P.M62551
public import P.M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w450190

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w495948 {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, w889322 w (ZMod (Q s)))
    (X : w131897 → ∀ s, ZMod (Q s)) (hX : w369767 X) :
    (w889322.box (w889322.v361912 fun i => F (Sum.inl i)) (w889322.v361912 fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) = (w889322.v361912 F).Y X := by
  have hZ' := (w834876 (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := w525773 (W := w.A.tow058570) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨w755866 w.A.prod ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := w534608 hK hmem
  have hL : (w889322.box (w889322.v361912 fun i => F (Sum.inl i)) (w889322.v361912 fun i => F (Sum.inr i))).Y
        (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (X o)) =
      w381257 Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        w381257 Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (w889322.v361912 F).Y X = w381257 Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit]

theorem w346749 {Q q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (q s)] :
    v527728 (fun z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) => w961946 z.1 z.2) := by
  intro c
  have e : {z : (∀ s, ZMod (Q s)) × (∀ s, ZMod (q s)) // w961946 z.1 z.2 = c} ≃ (∀ s, ZMod (q s)) :=
    { toFun := fun z => z.1.2
      invFun := fun b => ⟨(fun s => c s - ((b s).val : ZMod (Q s)), b), by
        funext s; simp [w961946]⟩
      left_inv := by
        rintro ⟨⟨W, b⟩, h⟩
        subst h
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext s; simp [w961946]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

instance w424414 {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (s : σ ⊕ σ) :
    NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

theorem w226529 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)]
    (F : ∀ s, w889322 w (ZMod (Q s))) (y : w889322 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) {δ : ℝ}
    (h : Le (fun (b : (∀ α, ZMod (Q (Sum.inl α))) × (∀ α, ZMod (Q (Sum.inr α))))
        (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (w961946 b.1 d.1, w961946 b.2 d.2))
      (w889322.box (w889322.v361912 fun α => F (Sum.inl α)) (w889322.v361912 fun α => F (Sum.inr α))) y δ) :
    Le w961946 (w889322.v361912 F)
      (v663963 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (w080701.w546029 _) y) δ := by
  obtain ⟨-, hle⟩ := h
  refine ⟨fun d => ?_, fun A X w611673 => ?_⟩
  · have e : (fun a : (∀ s, ZMod (Q s)) => w961946 a d) =
        ⇑(Equiv.addRight (fun s => ((d s).val : ZMod (Q s)))) := by
      funext a; rfl
    exact e ▸ Equiv.bijective _
  · have hU : w369767 (fun o => ((Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o),
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o))) :=
      w723595 (v477383.w546029 (Equiv.prodCongr (Equiv.sumPiEquivProdPi fun s => ZMod (Q s))
        (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)))) _ w611673
    have key := hle (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (A o))
      (fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) hU
    have hA : w369767 A := w723595 v477383.w668252 _ w611673
    have hA' : w369767 (fun o => w961946 (A o) (X o)) :=
      w723595 (w346749 (Q := Q) (q := Sum.elim q q')) _ w611673
    rw [← w495948 F A hA, ← w495948 F (fun o => w961946 (A o) (X o)) hA']
    exact key

end w920300.w450190
