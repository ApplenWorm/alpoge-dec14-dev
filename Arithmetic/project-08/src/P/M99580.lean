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
variable {l : ∀ {ι : Type} [Fintype ι], M.Sub ι → ℝ} (h : v307400 l) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem v906890 : l (⊥ : M.Sub ι) = 0 := by
  have := h.w937532 (0 : Matrix ι ι R) ⊥
  rw [bot_inf_eq, v747052.Sub.v985778] at this
  linarith

theorem w282066 (t : Matrix κ ι R) (A : M.Sub ι) (hA : ∀ x ∈ A.1, v089970 M.W t x = 0 → x = 0) :
    l (A.map t) = l A := by
  have : A ⊓ v747052.Sub.v663963 t ⊥ = ⊥ := bot_unique fun x hx => hA x hx.1 hx.2
  rw [h.w937532 t A, this, h.v906890, zero_add]

theorem w260250 (X : M.Sub (ι ⊕ κ)) (A : M.Sub ι) (hX : ∀ x ∈ X.1, x ∘ Sum.inl = 0 → x ∘ Sum.inr = 0)
    (hA : ∀ y, y ∈ A.1 ↔ ∃ x ∈ X.1, x ∘ Sum.inl = y) : l X = l A := by
  rw [← h.w282066 (w996693 R Sum.inl) X fun x hx e => ?_]
  · exact congrArg l (v747052.Sub.ext fun y => v747052.Sub.w708436.trans (hA y).symm)
  · rw [w491894] at e
    funext k
    cases k with
    | inl i => exact congrFun e i
    | inr k => exact congrFun (hX x hx e) k

theorem w530411 (A : M.Sub ι) (B : M.Sub κ) : l (A.w530411 B) = l A + l B := by
  have w441061 : ∀ x : ι ⊕ κ → M.W, x ∈ (v747052.Sub.v663963 (w996693 R Sum.inr) (⊥ : M.Sub κ)).1 ↔ x ∘ Sum.inr = 0 :=
    fun x => v747052.Sub.w336600
  rw [h.w937532 (w996693 R Sum.inr) (A.w530411 B)]
  congr 1
  · refine h.w260250 _ A (fun x hx _ => (w441061 x).1 hx.2) fun y => ⟨fun hy => ?_, ?_⟩
    · exact ⟨Sum.elim y 0, ⟨⟨hy, B.1.zero_mem⟩, (w441061 _).2 rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx.1.1
  · refine congrArg l (v747052.Sub.ext fun y => v747052.Sub.w708436.trans ⟨?_, fun hy => ?_⟩)
    · rintro ⟨x, hx, rfl⟩
      exact hx.2
    · exact ⟨Sum.elim 0 y, ⟨A.1.zero_mem, hy⟩, rfl⟩

theorem v732127 (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    l (A.map t ⊔ B) + l (A ⊓ B.v663963 t) = l A + l B := by
  classical
  have hact : ∀ x : ι ⊕ κ → M.W, v089970 M.W (Matrix.fromCols t 1) x = v089970 M.W t (x ∘ Sum.inl) + x ∘ Sum.inr :=
    fun x => by rw [w015096, v834731]; rfl
  rw [← h.w530411 A B, h.w937532 (Matrix.fromCols t 1) (A.w530411 B), add_comm]
  congr 1
  · refine (h.w260250 _ _ (fun x hx e => ?_) fun y => ⟨fun hy => ?_, ?_⟩).symm
    · have : v089970 M.W (Matrix.fromCols t 1) x = 0 := hx.2
      rwa [hact, e, map_zero, zero_add] at this
    · exact ⟨Sum.elim y (-v089970 M.W t y), ⟨⟨hy.1, B.1.neg_mem hy.2⟩, (hact _).trans (add_neg_cancel _)⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have e : v089970 M.W t (x ∘ Sum.inl) + x ∘ Sum.inr = 0 := (hact x).symm.trans hx.2
      refine ⟨hx.1.1, v747052.Sub.v205885.2 ?_⟩
      rw [eq_neg_of_add_eq_zero_left e]
      exact B.1.neg_mem hx.1.2
  · refine congrArg l (v747052.Sub.ext fun y => Submodule.mem_sup.trans ⟨?_, ?_⟩)
    · rintro ⟨_, ⟨u, hu, rfl⟩, v, w573381, rfl⟩
      exact ⟨Sum.elim u v, ⟨hu, w573381⟩, hact _⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨_, hx.1, rfl⟩, _, hx.2, (hact x).symm⟩

theorem w066950 : w433160 M fun A B => ENNReal.ofReal (l A - l (A ⊓ B)) where
  w644840 e := by simp only [inf_eq_left.2 e, sub_self, ENNReal.ofReal_zero]
  w961613 A B := by simp only [inf_left_idem]
  rel_add hCB hBA := by
    simp only [inf_eq_right.2 hCB, inf_eq_right.2 hBA, inf_eq_right.2 (hCB.trans hBA)]
    rw [← ENNReal.ofReal_add (sub_nonneg.2 (h.mono hBA)) (sub_nonneg.2 (h.mono hCB)), sub_add_sub_cancel]
  rel_map t A B := by
    simp only [inf_eq_right.2 (le_sup_right : B ≤ A.map t ⊔ B)]
    congr 1
    linarith [h.v732127 t A B]

end v307400
end w357961.w573529
