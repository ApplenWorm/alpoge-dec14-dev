import P.M86607

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
namespace w399838.w814828
open w581521 w399838.Y
variable [w028937] {S : w632472} {i n l b : ℕ} {α β : Type} [Fintype α] [Fintype β]
instance [w488775 S (w943200 (Fintype.card α + Fintype.card β)) i] : w488775 S (w943200 (Fintype.card (α ⊕ β))) i :=
  .w822515 (T := w943200 (Fintype.card α + Fintype.card β)) fun _ h => Fintype.card_sum.trans_le h
instance [w488775 S (w943200 (Fintype.card α * Fintype.card β)) i] : w488775 S (w943200 (Fintype.card (α × β))) i :=
  .w822515 (T := w943200 (Fintype.card α * Fintype.card β)) fun _ h => (Fintype.card_prod _ _).trans_le h
instance [DecidableEq α] [w488775 S (w943200 (Fintype.card β ^ Fintype.card α)) i] : w488775 S (w943200 (Fintype.card (α → β))) i :=
  .w822515 (T := w943200 (Fintype.card β ^ Fintype.card α)) fun _ h => Fintype.card_fun.trans_le h
omit [Fintype α] [Fintype β] in
theorem w382191 {M : Matrix α β ℤ} (h : ∀ i j, (M i j).natAbs ≤ b) : w588642 (w943200 b) (w943200 M) 0 := ⟨fun _ e i j => (h i j).trans e⟩
theorem w213714 {H : w692049.w555103 n l} (σ : w476069.Std H) : w588642 (w943200 n) (w943200 H.wt) 0 := ⟨fun _ e i j => ((w476069.w161048 σ i).2 j).le.trans e⟩
theorem w150894 {j : ℕ} {α : Type 1} [v686540 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, w488775 S (w943200 a) i)
    [h : ∀ a, w488775 (S.v873474 (w943200 a)) (w943200 (c a)) j] : w213904 S (Nat.add j i) w943200 fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (w214441 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (w317782 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem w024830 {k : ℕ} {β : Type 1} {F : β → w632472} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, w524132 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : w213904 S k F P :=
  .v376620 o fun R s => (h _ (w497964 R) (S.mono s (w214441 2 R))).imp fun c h => ⟨(F c).mono h.1 ((w349825 j R).trans (w894628 Le.le le_rfl)), h.2⟩
omit [w028937] in
theorem w039003 {H : w692049.w555103 n l} (σ : w476069.Std H) (k k') : (∑ a, H.wt a k * H.wt a k').natAbs ≤ n * (n * n) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n * n) fun a _ => (Int.natAbs_mul _ _).trans_le
    (Nat.mul_le_mul ((w476069.w161048 σ a).2 k).le ((w476069.w161048 σ a).2 k').le)).trans_eq (by simp))
end w399838.w814828
