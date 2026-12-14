module
public import P.M35342
public import P.M41523
public import P.M74314

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

open Classical in
def w636813 (t f : F) : v921748 k F → F := fun P => if P.1 t ≤ 1 then 0 else f

theorem w630172 (t f : F) : (w636813 t f : v921748 k F → F) ∈ w365380 k F := by
  refine w929163 ?_
  rcases eq_or_ne t 0 with rfl | ht
  · exact Set.finite_empty.subset fun P hP => hP (by simp [w636813])
  · exact (v926655 (k := k) ht).subset fun P hP h1 => hP (by simp [w636813, h1])

omit [IsAlgClosed k] [w523590 k F] in
theorem w636559 (h t f : F) : h • (w636813 t f : v921748 k F → F) = w636813 t (h * f) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [w636813, hP]

omit [IsAlgClosed k] [w523590 k F] in
theorem w549348 (t f : F) {n : ℕ} (hn : n ≠ 0) :
    (w636813 t f : v921748 k F → F) ^ n = w636813 t (f ^ n) := by
  funext P
  by_cases hP : P.1 t ≤ 1 <;> simp [w636813, hP, hn]

theorem w800297 {t : F} (ht : w903725 k t) {f : F} {N B : k[X]}
    (hB : B.Monic) (hf : Algebra.trace k⟮t⟯ F f =
      aeval (AdjoinSimple.gen k t) N / aeval (AdjoinSimple.gen k t) B) :
    w081683 k t (w636813 t f) = -(N %ₘ B).coeff (B.natDegree - 1) := by
  classical
  let _ : w523590 k k⟮t⟯ := w610369 ht
  set ξ := AdjoinSimple.gen k t with hξ
  have top : k⟮ξ⟯ = ⊤ := (lift_inj _ _).1 (by rw [lift_adjoin_simple, lift_top]; rfl)
  obtain ⟨e, e1, e2⟩ := w522970 top
  have pole : ∀ b : v921748 k k⟮t⟯, ¬ b.1 ξ ≤ 1 ↔ b = e none := by
    intro b
    obtain ⟨o, rfl⟩ := e.surjective b
    cases o with
    | none => simp only [iff_true]; rw [← v921748.w866371, e1]; omega
    | some a =>
      have w713276 : e (some a) ≠ e none := by simp
      have h0 := congrArg (fun D : w385141 k k⟮t⟯ => D (e (some a))) (e2 0)
      simp [w042603] at h0
      simp only [w713276, iff_false, not_not]
      rw [← v921748.w866371, h0, Finsupp.single_apply]
      split_ifs <;> omega
  have w257393 : ∀ Q : v921748 k F, (w334683 t).v163401 Q = e none ↔ ¬ Q.1 t ≤ 1 := by
    intro Q
    rw [← pole, ← (w399969 (w334683 t) Q ξ)]
    rfl
  have hsum := w660123 ht f (e none)
  rw [hf, w752717 (w012463 ht) e1 N hB] at hsum
  rw [← hsum, w081683]
  refine finsum_congr fun Q => ?_
  rw [finsum_eq_if, w636813]
  by_cases h : Q.1 t ≤ 1
  · have h' : ¬ (w334683 t).v163401 Q = e none := fun e => (w257393 Q).1 e h
    simp only [h, h', ↓reduceIte]
    simpa using w544606 ht Q 0 0
  · simp only [h, (w257393 Q).2 h, ↓reduceIte]

theorem w758270 {x t : F} (hx : w903725 k x) (ht : w903725 k t) {f : F} {Q : k[X]}
    (hf : Algebra.trace k⟮t⟯ F f = aeval (AdjoinSimple.gen k t) Q) (n : ℕ) :
    w081683 k x (w636813 t (f * (t ^ (n + 1))⁻¹ * w093574 k x t)) = -Q.coeff n := by
  have e1 : (w636813 t (f * (t ^ (n + 1))⁻¹ * w093574 k x t) : v921748 k F → F) =
      w093574 k x t • (w636813 t (f * (t ^ (n + 1))⁻¹) : v921748 k F → F) := by
    rw [w636559, mul_comm (w093574 k x t)]
  rw [e1, ← w864344 hx ht]
  have hB : ((X : k[X]) ^ (n + 1)).Monic := monic_X_pow _
  have tr : Algebra.trace k⟮t⟯ F (f * (t ^ (n + 1))⁻¹) =
      aeval (AdjoinSimple.gen k t) Q / aeval (AdjoinSimple.gen k t) ((X : k[X]) ^ (n + 1)) := by
    have h1 : (t ^ (n + 1))⁻¹ = algebraMap k⟮t⟯ F ((AdjoinSimple.gen k t ^ (n + 1))⁻¹) := by
      rw [map_inv₀, map_pow, AdjoinSimple.algebraMap_gen]
    rw [h1, mul_comm, ← Algebra.smul_def, LinearMap.map_smul, hf, smul_eq_mul, aeval_X_pow,
      div_eq_inv_mul]
  rw [w800297 ht hB tr, natDegree_X_pow, Nat.add_sub_cancel]
  congr 1
  conv_rhs => rw [← modByMonic_add_div Q ((X : k[X]) ^ (n + 1))]
  rw [coeff_add, coeff_X_pow_mul']
  simp

end w439130.w250134
