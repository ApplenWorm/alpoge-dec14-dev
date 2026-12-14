module

public import P.M85612

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w356819
open v879065
variable {A B A' B' ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (F : Flat) {s G R : ℝ}

theorem w317258 (t : v879065 B) (u : v879065 A) (φ : B' ≃ B) (ψ : A' ≃ A) (k : B → A → ℚ) :
    (v796793 s (t.v663963 φ) (u.v663963 ψ) fun β α => k (φ β) (ψ α)) = v796793 s t u k := by
  refine w634353 s t u φ ψ fun f => ?_
  exact Fintype.sum_equiv φ _ _ fun β => Fintype.sum_equiv ψ _ _ fun α => rfl

section mul
variable (b : κ → v879065 A) (a : ι → v879065 A) (m : Matrix κ ι ℚ) (b' : κ' → v879065 B) (a' : ι' → v879065 B)
  (m' : Matrix κ' ι' ℚ)

private theorem w781771 [Nonempty A] [Nonempty B] :
    (w482381 s b a m).ex F G * (w482381 s b' a' m').ex F G =
    Real.exp (-(s * Real.log (Fintype.card (A × B))) / G) * (v796793 s (w050333 b b') (w050333 a a')
      fun β α => w344779 (β.2 = α.2) * Matrix.kroneckerMap (· * ·) m m' β.1 α.1).ex F G := by
  rw [w657224, w657224, w930260.w079485, w930260.w079485, mul_mul_mul_comm, w094048,
    ← w321522, ← w317258 _ _ (Equiv.prodProdProdComm κ κ' A B)
      (Equiv.prodProdProdComm ι ι' A B)]
  congr 1
  refine congrArg (fun k => (v796793 s (w050333 b b') (w050333 a a') k).ex F G) ?_
  ext β α
  rw [Prod.ext_iff, w171781]
  exact mul_mul_mul_comm ..

theorem w373229 [Nonempty A] [Nonempty B] (hG : 0 < G) :
    (w482381 s b a m).ex F G * (w482381 s b' a' m').ex F G ≤
      (w482381 s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G := by
  rw [w781771, w657224, w930260.w079485]
  exact mul_le_mul_of_nonneg_left
    ((w986831 (w427137 b b') (w427137 a a') _).w373349.w222813 F hG) (Real.exp_nonneg _)

private theorem w606125 {C : Type} [Fintype C] (t : v879065 C) (k : C → (ι × ι') × A × B → ℚ)
    (hR : 0 ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) (hG : 0 < G) :
    (v796793 s t (w683382 fun p : ι × ι' => (a p.1).mul (a' p.2)) k).ex F G ≤
      (v796793 s t (w050333 a a') k).ex F G *
        Real.exp (Real.pi * R * Real.log (Fintype.card (ι × ι')) / G) := by
  have hq : ∀ l, ‖(w050333 a a').d l‖ ≤ R := by
    rintro (l | l)
    · exact w228656 hR ha l
    · exact w228656 hR ha' l
  refine ((w986831 (Loc.v419109 t) (w165282 a a') k).w373349.w222813 F hG).trans
    ((w848388 F s t _ _ _ (w050333 a a').d (q₀ := .inl none) rfl k hR hq hG).trans ?_)
  exact mul_le_mul_of_nonneg_right
    ((w986831 (Loc.v419109 t) (w721860 a a') k).w373349.w222813 F hG) (Real.exp_nonneg _)

theorem w572283 [Nonempty A] [Nonempty B] (hG : 0 < G) (hR : 0 ≤ R)
    (hb : ∀ k l, ‖(b k).d l‖ ≤ R) (ha : ∀ i l, ‖(a i).d l‖ ≤ R) (hb' : ∀ k l, ‖(b' k).d l‖ ≤ R)
    (ha' : ∀ i l, ‖(a' i).d l‖ ≤ R) :
    (w482381 s (fun k : κ × κ' => (b k.1).mul (b' k.2))
        (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G ≤
      (w482381 s b a m).ex F G * (w482381 s b' a' m').ex F G * Real.exp (Real.pi * R *
        (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  rw [w781771, w657224, w930260.w079485, mul_assoc, mul_add, add_comm, add_div, Real.exp_add,
    ← mul_assoc (w930260.ex ..)]
  refine mul_le_mul_of_nonneg_left ((w606125 F a a' _ _ hR ha ha' hG).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _))) (Real.exp_nonneg _)
  rw [w821707, w821707 F G s (w050333 b b')]
  exact w606125 F b b' _ _ hR hb hb' hG
end mul

theorem w465040 {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (b : κ → v879065 A)
    (a : ι → v879065 A) (m : Matrix κ ι ℚ) : (w482381 s b a m).ex F G ^ Fintype.card P ≤
      (w482381 s (fun g : P → κ => v879065.v361912 fun p => b (g p))
        (fun f : P → ι => v879065.v361912 fun p => a (f p))
        (Matrix.of fun g f => ∏ p, m (g p) (f p))).ex F G := by
  by_cases hA : ∀ _ : P, Nonempty A
  · rw [← card_univ, ← prod_const, w657224, w657224, w930260.w079485, w930260.w079485, prod_mul_distrib,
      w916196 s G hA, ← w084808,
      ← w317258 _ _ (Equiv.arrowProdEquivProdArrow P (fun _ => κ) fun _ => A).symm
        (Equiv.arrowProdEquivProdArrow P (fun _ => ι) fun _ => A).symm]
    refine mul_le_mul_of_nonneg_left (Eq.trans_le ?_
      ((w986831 (w885217 b) (w885217 a) _).w373349.w222813 F hG))
      (prod_nonneg fun _ _ => Real.exp_nonneg _)
    refine congrArg (fun k => (v796793 s (w432519 b P) (w432519 a P) k).ex F G) ?_
    ext β α
    rw [funext_iff, w091010]
    exact prod_mul_distrib
  obtain ⟨p, hp⟩ := not_forall.1 hA
  haveI := not_nonempty_iff.1 hp
  rw [w930260.w045268 F G (funext fun _ => Fintype.sum_empty _),
    zero_pow (Fintype.card_pos_iff.2 ⟨p⟩).ne']
  exact w930260.w068577 ..

theorem w425390 {P : Type} [Fintype P] [DecidableEq P] (hG : 0 < G) (t : v879065 A)
    (a : ι → v879065 A) :
    (w482381 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (w482381 s (fun _ : Unit => v879065.v361912 fun _ : P => t)
        (fun f : P → ι => v879065.v361912 fun p => a (f p)) fun _ _ => 1).ex F G := by
  calc _ ≤ _ := w465040 F hG _ a _
    _ = _ := by
      rw [← w093199 F _ _ _ (Equiv.refl (P → ι)) (Equiv.ofUnique Unit (P → Unit))]
      exact congrArg (fun m => (w482381 s _ _ m).ex F G) (by ext; exact prod_const_one)

end w357961.v174784.w356819
