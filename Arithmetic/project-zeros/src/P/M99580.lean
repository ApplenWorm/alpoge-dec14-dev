module

public import P.M03434

@[expose] public section

open scoped ENNReal
noncomputable section
namespace w357961.w573529

variable {R : Type} [CommRing R] {M : v747052.{0} R}

structure v307400 (l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ) : Prop where
  mono : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, A ≤ B → l A ≤ l B
  w937532 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    l A = l (A ⊓ v747052.Sub.v663963 t ⊥) + l (A.map t)

namespace v307400
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : v307400 l)
  {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem v906890 : l (⊥ : M.Sub ι) = 0 := by
  simpa using h.w937532 (0 : Matrix ι ι R) (⊥ : M.Sub ι)

theorem w282066 (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, v089970 M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have e : A ⊓ v747052.Sub.v663963 t ⊥ = ⊥ := le_bot_iff.1 <| v747052.Sub.v186788.2 fun x hx => by
    simp at hx ⊢
    exact hA x hx.1 hx.2
  rw [h.w937532 t A, e, h.v906890, zero_add]

private theorem w998383 {ι' : Type} [Fintype ι'] (f : ι → ι') (X : M.Sub ι') (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ f = 0 → x = 0) (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ f = y) :
    l X = l A := by
  rw [show A = X.map (w996693 R f) from v747052.Sub.ext fun y => by rw [hA, v747052.Sub.w708436]]
  exact (h.w282066 _ X fun x hx h0 => hX x hx (by rwa [w491894] at h0)).symm

theorem w260250 (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι)
    (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A :=
  h.w998383 _ X A (fun x hx h0 => by
    ext (i | k)
    exacts [congrFun h0 i, congrFun (hX x hx h0) k]) hA

theorem w530411 (A : M.Sub ι) (B : M.Sub κ) : l (A.w530411 B) = l A + l B := by
  rw [h.w937532 (w996693 R Sum.inl), add_comm, show (A.w530411 B).map (w996693 R Sum.inl) = A from
    v747052.Sub.ext fun y => v747052.Sub.w708436.trans ⟨fun ⟨x, hx, hy⟩ => hy ▸ (v747052.Sub.w509559.1 hx).1,
      fun hy => ⟨Sum.elim y 0, v747052.Sub.w509559.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩]
  congr 1
  refine h.w998383 Sum.inr _ B (fun x hx h0 => ?_) fun y => ?_ <;>
    simp [v747052.Sub.w509559] at *
  · ext (i | k)
    exacts [congrFun hx.2 i, congrFun h0 k]
  · exact ⟨fun hy => ⟨Sum.elim 0 y, ⟨⟨A.1.zero_mem, hy⟩, rfl⟩, rfl⟩,
      fun ⟨x, hx, hy⟩ => hy ▸ hx.1.2⟩

theorem v732127 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.v663963 t) = l A + l B := by
  classical
  have hI : (A.w530411 B).map (Matrix.fromCols t 1) = A.map t ⊔ B := by
    ext y
    simp [Submodule.mem_sup, v747052.Sub.w509559, w015096]
    exact ⟨fun ⟨x, ⟨ha, hb⟩, e⟩ => ⟨_, ha, _, hb, e⟩,
      fun ⟨a, ha, b, hb, e⟩ => ⟨Sum.elim a b, ⟨ha, hb⟩, e⟩⟩
  have hK : l (A.w530411 B ⊓ v747052.Sub.v663963 (Matrix.fromCols t 1) ⊥) = l (A ⊓ B.v663963 t) := by
    refine h.w260250 _ _ (fun x hx h0 => ?_) fun y => ?_ <;>
      simp [v747052.Sub.w509559, w015096, Function.comp_def] at *
    · simpa [h0] using hx.2
    · refine ⟨fun ⟨ha, hb⟩ => ⟨Sum.elim y (-v089970 M.W t y), ⟨⟨ha, B.1.neg_mem hb⟩,
        add_neg_cancel _⟩, rfl⟩, fun ⟨x, ⟨⟨ha, hb⟩, hx⟩, e⟩ =>
          e ▸ ⟨ha, eq_neg_of_add_eq_zero_left hx ▸ B.1.neg_mem hb⟩⟩
  linarith [hI ▸ hK ▸ h.w937532 (Matrix.fromCols t 1) (A.w530411 B), h.w530411 A B]

theorem w066950 : w433160 M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  w644840 hAB := by simp [inf_eq_left.2 hAB]
  w961613 A B := by rw [inf_left_idem]
  rel_add hCB hBA := by
    rw [inf_eq_right.2 (hCB.trans hBA), inf_eq_right.2 hBA, inf_eq_right.2 hCB,
      ← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)),
      sub_add_sub_cancel]
  rel_map t A B := by
    rw [inf_eq_right.2 le_sup_right]
    congr 1
    linarith [h.v732127 t A B]

end v307400
end w357961.w573529
