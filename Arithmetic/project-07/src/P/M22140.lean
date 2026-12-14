module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial

namespace w915759

def w780338 (a b : ℤ) : Fin 2 → w260135 := ![C (a : ℚ) * X 0, C (b : ℚ) * X 1]

theorem w343322 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    (aeval (w780338 a b)).comp (aeval (w780338 a b)) = AlgHom.id ℚ w260135 := by
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i
  · simp only [w780338]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.zero_eta, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_zero, map_mul, AlgHom.coe_id, id_eq,
      ← mul_assoc]
    rw [← Int.cast_mul, ha, Int.cast_one, one_mul]
  · simp only [w780338]
    simp only [map_intCast, Fin.isValue, aeval_eq_bind₁, Fin.mk_one, AlgHom.coe_comp,
      Function.comp_apply, bind₁_X_right, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul,
      AlgHom.coe_id, id_eq, ← mul_assoc]
    rw [← Int.cast_mul, hb, Int.cast_one, one_mul]

def w587023 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) : w260135 ≃ₐ[ℚ] w260135 :=
  AlgEquiv.ofAlgHom (aeval (w780338 a b)) (aeval (w780338 a b))
    (w343322 a b ha hb) (w343322 a b ha hb)

theorem w768580 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) (z : ℚ × ℚ) :
    w284285 (w587023 a b ha hb) z = ((a : ℚ) * z.1, (b : ℚ) * z.2) := by
  simp [w284285, w587023, ev, w780338]

theorem w293578 {f : w260135} {S S' : Set (ℚ × ℚ)} (hS : S ⊆ S') (h : w733592 f S) :
    w733592 f S' := by
  rcases h with ⟨σ, c₀, h0, hd, hl⟩ | w223238 | ⟨hq, hb⟩
  · refine Or.inl ⟨σ, c₀, h0, hd, fun c hc => ?_⟩
    obtain ⟨t₀, ht⟩ := hl c hc
    exact ⟨t₀, fun t w654578 => hS (ht t w654578)⟩
  · exact Or.inr (Or.inl w223238)
  · refine Or.inr (Or.inr ⟨hq, fun ⟨M, b, hM, hb'⟩ => hb ⟨M, b, hM, fun z hz => hb' z (hS hz)⟩⟩)

theorem w944810 {g : w260135} (h : g.degreeOf 0 ≤ 1) : w733592 g Set.univ :=
  Or.inl ⟨AlgEquiv.refl, 0, by simp [w284285, ev], h, fun _ _ => ⟨0, fun _ _ => trivial⟩⟩

theorem w312633 (hL : v394406) {g : w260135} (h : g.totalDegree ≤ 2) : w733592 g Set.univ := by
  rcases hL g Set.univ h fun _ => ⟨0, fun _ _ _ => trivial⟩ with hl | ht | hd
  · exact Or.inl hl
  · exact Or.inr (Or.inl ht)
  · exact w944810 hd

theorem w016255 (hT : v652689) (hL : v394406) (hM : v690086) (f : w260135) (a b : ℤ) (ha : a * a = 1)
    (hb : b * b = 1) : w733592 f Set.univ ∨ w731249 f (w284285 (w587023 a b ha hb) '' w483981) := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  set σ := w587023 a b ha hb
  have h0 : w284285 σ 0 = 0 := by simp [σ, w768580]
  have w509122 : w733592 (σ f) Set.univ → w733592 f Set.univ := fun h =>
    (hT σ f Set.univ h0).2.2.2.2.2.1 (by simpa using h)
  rcases le_or_gt (σ f).totalDegree 2 with hd | hd
  · exact Or.inl (w509122 (w312633 hL hd))
  rcases hM (σ f) hd with hs | hs
  · refine Or.inr ((hT σ f w483981 h0).2.2.2.2.2.2 (fun z => ⟨(a * z.1, b * z.2), ?_⟩) hs)
    simp only [σ, w768580]
    push_cast
    rw [← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]
  · exact Or.inl (w509122 (w293578 (Set.subset_univ _) hs))

theorem w206800 (a b : ℤ) (ha : a * a = 1) (hb : b * b = 1) :
    {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} ⊆ w284285 (w587023 a b ha hb) '' w483981 := by
  have ha' : (a : ℚ) * a = 1 := by exact_mod_cast ha
  have hb' : (b : ℚ) * b = 1 := by exact_mod_cast hb
  intro z hz
  refine ⟨((a : ℚ) * z.1, (b : ℚ) * z.2), hz, ?_⟩
  rw [w768580, ← mul_assoc, ← mul_assoc, ha', hb', one_mul, one_mul]

end w915759

open w915759 in
theorem w350380 : w835462 := by
  intro hS hT hL hM f
  have key : ∀ a b : ℤ, a * a = 1 → b * b = 1 →
      w733592 f Set.univ ∨ w731249 f {z : ℚ × ℚ | 0 ≤ (a : ℚ) * z.1 ∧ 0 ≤ (b : ℚ) * z.2} :=
    fun a b ha hb =>
      (w016255 hT hL hM f a b ha hb).imp_right ((hS f).1 _ _ (w206800 a b ha hb))
  rcases key 1 1 (by norm_num) (by norm_num) with h₁ | h₁
  · exact Or.inr h₁
  rcases key 1 (-1) (by norm_num) (by norm_num) with h₂ | h₂
  · exact Or.inr h₂
  rcases key (-1) 1 (by norm_num) (by norm_num) with h₃ | h₃
  · exact Or.inr h₃
  rcases key (-1) (-1) (by norm_num) (by norm_num) with h₄ | h₄
  · exact Or.inr h₄
  have hu := (hS f).2.1 _ _ ((hS f).2.1 _ _ ((hS f).2.1 _ _ h₁ h₂) h₃) h₄
  refine Or.inl ((hS f).1 _ _ (fun z _ => ?_) hu)
  rcases le_total 0 z.1 with h | h <;> rcases le_total 0 z.2 with h' | h' <;> simp [h, h']

end w439130.v648205.w626428
