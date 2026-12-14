import P.M24672

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w474559

variable {n : ℕ} {σ B : Type}

theorem w646664 (a : Fin n → ℝ≥0) (i : Fin n) : w499190 a i = a i + w499190 a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have w573381 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [w499190, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem w683471 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : w499190 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def w301903 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  w499190 (fun j => a (top β, j)) l - w499190 (fun j => a (bot β, j)) l

def w470268 [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, w301903 top bot a x.1 x.2 • w646265 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem w370095 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : w470268 top bot a (top β, i) = w301903 top bot a β i := by
  simp only [w470268, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [w646265]
  · rintro ⟨β', j⟩ _ w713276
    simp only [w646265]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact w713276 (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem w572747 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : w470268 top bot a (bot β, i) = w301903 top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [w470268, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have w220495 : ∀ x : B × Fin n, w301903 top bot a x.1 x.2 * w646265 (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then w301903 top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [w646265]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [w220495]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ w713276
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact w713276 (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, w301903, w683471 _ (by omega), w683471 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem w779221 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : w470268 top bot a (r, i) = 0 := by
  simp only [w470268, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [w646265]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem w250139 {x y : Fin n → ℝ≥0} (hI : w004246 x y) (i : Fin n) :
    w499190 x i - w499190 y i ≤ x i ∧ x i - (w499190 x i - w499190 y i) = w499190 y i - w499190 x ((i : ℕ) + 1) ∧
    w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1) ≤ y i ∧
    y i - (w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1)) = w499190 y i - w499190 x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨w860464, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := w646664 x i
  have hy := w646664 y i
  have r1 : ((w499190 x i - w499190 y i : ℝ≥0) : ℝ) = w499190 x i - w499190 y i := NNReal.coe_sub h1
  have r2 : ((w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1) :=
    NNReal.coe_sub w860464
  have w080042 : ((w499190 y i - w499190 x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = w499190 y i - w499190 x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (w499190 x i : ℝ) = x i + w499190 x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (w499190 y i : ℝ) = y i + w499190 y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have w977972 : (w499190 x ((i : ℕ) + 1) : ℝ) ≤ w499190 y i := NNReal.coe_le_coe.mpr h3
  have w291770 : (w499190 y ((i : ℕ) + 1) : ℝ) ≤ w499190 x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr w860464
  have l1 : w499190 x i - w499190 y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have w166225 : w499190 x ((i : ℕ) + 1) - w499190 y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, w166225, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, w080042]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub w166225, r2, w080042]; linarith

theorem w020362 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, w004246 (fun i => a (top β, i)) fun i => a (bot β, i)) : w470268 top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [w370095 top bot hinj]
      exact (w250139 (hI β) i).1
    · rw [w572747 top bot hinj]
      exact (w250139 (hI β) i).2.2.1
  · push Not at h
    rw [w779221 top bot a r h]
    simp

theorem w372789 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, w004246 (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - w470268 top bot a) (top β, i) = (a - w470268 top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, w370095 top bot hinj, w572747 top bot hinj]
  exact (w250139 (hI β) i).2.1.trans (w250139 (hI β) i).2.2.2.symm

end w474559

open w474559

theorem w956245 : w474559 := by
  intro w714339 w102697 w460165 w663608 w290829 w047115 w851231 w480175 w188591 p _ _ W n ζ ξ κ hn hp2 w169809 w961347 w351038 w736285 w712313
  refine w714339 p W n ξ κ ζ w736285 (w102697 p W n ξ κ ζ w736285 ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have w313712 : ∀ x : B × Fin n, ∃ c, w253808 ξ κ Z w top bot N s a
      (w301903 top bot a x.1 x.2 • w646265 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have w713276 : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := w851231 w188591 p W n ζ ξ κ hn hp2 w169809 w961347 w351038 w736285
      (w047115 w188591 w480175 p W n ζ ξ κ hn hp2 w169809 w961347 w351038 w736285 w712313) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : w080701.w702044 p)) (Finset.univ.image fun v => ((N v : v608917 p).coeff 0 : w080701.w702044 p)))
      w713276 hU hF
    exact ⟨_, w290829 p W n ξ κ ζ w736285 Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using w313712
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, w253808 ξ κ Z w top bot N s a
      (∑ x ∈ S, w301903 top bot a x.1 x.2 • w646265 (top x.1) (bot x.1) x.2 + (a - w470268 top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, w663608 p W n ξ κ ζ w736285 Z w top bot k N s a _ hU hF hinj (w372789 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, w460165 p W n ξ κ ζ w736285 Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← w470268, add_tsub_cancel_of_le (w020362 top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end w439130.w906888.w565755.w569116
