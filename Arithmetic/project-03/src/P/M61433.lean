module
public import P.M03898
public import P.M21218

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K] {σ : v088177} {ξ υ : K}
  {x : σ.w420227 → k}

omit [IsAlgClosed k] [w523590 k K] in
private theorem w474797 (u v : K) (q : k[X][Y]) : aevalAeval u v q ∈ adjoin k {u, v} := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n p =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y]
    refine mul_mem ?_ (pow_mem (subset_adjoin _ _ (by simp)) n)
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial m a =>
      rw [aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (subset_adjoin _ _ (by simp)) m)

namespace v088177

omit [IsAlgClosed k] [w523590 k K] in
private theorem w556803 (c : σ.Γ) (j : Fin 3) :
    σ.w462496 ξ υ (w399135 x) (w872776 x) c j =
      aevalAeval ξ υ (w872776 x (σ.s c j)) /
        aevalAeval ξ υ (derivative (w197318 x)) ^ (4 * σ.w095456) :=
  rfl

omit [IsAlgClosed k] [w523590 k K] in
private theorem w776887 (hy : aevalAeval ξ υ (derivative (w197318 x)) ≠ 0) (c : σ.Γ) :
    σ.w940468 ξ υ (w399135 x) (w872776 x) c =
      aevalAeval ξ υ (w872776 x (σ.s c 1)) / aevalAeval ξ υ (w872776 x (σ.s c 0)) := by
  rw [w940468, w125730, w556803, w556803, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [w523590 k K] in
private theorem w780816 (hy : aevalAeval ξ υ (derivative (w197318 x)) ≠ 0) (c : σ.Γ) :
    σ.w225255 ξ υ (w399135 x) (w872776 x) c =
      aevalAeval ξ υ (w872776 x (σ.s c 2)) / aevalAeval ξ υ (w872776 x (σ.s c 0)) := by
  rw [w225255, w949413, w556803, w556803, div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

omit [IsAlgClosed k] [w523590 k K] in
private theorem Core.w793304 (h : Core x) (hc : w309741 ξ υ (w197318 x)) (c : σ.Γ) :
    aevalAeval ξ υ (w872776 x (σ.s c 0)) ≠ 0 ∧
      aevalAeval ξ υ (σ.w673880 (w399135 x) (w872776 x) c) ≠ 0 := by
  rw [← mul_ne_zero_iff, ← map_mul, Ne, hc.w316870]
  intro hdvd
  have h1 := w693289.w003902 (w024196 x σ.w827718) (h.nonzero c) (c := fun _ => 1)
    (by simpa using hdvd)
  exact one_ne_zero (congrFun h1 ())

private theorem Core.w858080 (h : Core x) (hk : w368040 k σ.w095456)
    (hc : w309741 ξ υ (w197318 x)) (hsep : w903725 k ξ)
    (hy : aevalAeval ξ υ (derivative (w197318 x)) ≠ 0) (c : σ.Γ) :
    w309741 (σ.w940468 ξ υ (w399135 x) (w872776 x) c) (σ.w225255 ξ υ (w399135 x) (w872776 x) c)
        (w399135 x c) ∧ w903725 k (σ.w940468 ξ υ (w399135 x) (w872776 x) c) := by
  set u := σ.w940468 ξ υ (w399135 x) (w872776 x) c with w428303
  set v := σ.w225255 ξ υ (w399135 x) (w872776 x) c with w895335
  obtain ⟨hd, hp⟩ := h.w793304 hc c
  have hu : u * aevalAeval ξ υ (w872776 x (σ.s c 0)) = aevalAeval ξ υ (w872776 x (σ.s c 1)) := by
    rw [w428303, w776887 hy, div_mul_cancel₀ _ hd]
  have w573381 : v * aevalAeval ξ υ (w872776 x (σ.s c 0)) = aevalAeval ξ υ (w872776 x (σ.s c 2)) := by
    rw [w895335, w780816 hy, div_mul_cancel₀ _ hd]
  obtain ⟨h0, -, -, κ, hκ, hN⟩ := h.w498112 hc.aeval_eq_zero hu w573381 hd.isUnit hp.isUnit
  obtain ⟨κ', hκ', hT⟩ := w808348 (G := w399135 x) (N := w872776 x) hc.aeval_eq_zero hu w573381
    hd.isUnit hp.isUnit
  have hW : aevalAeval ξ υ (σ.w779542 (w399135 x) (w872776 x) c) ≠ 0 := by
    intro hw
    have w336326 : κ' = 0 := by
      rw [hw, zero_mul, mul_zero] at hκ'
      exact (mul_eq_zero.1 hκ').resolve_right (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hp))
    refine hd ?_
    rw [hT _ _ _ (w315895 x c _) (h.transition c (σ.s c 0)), w336326,
      zero_pow (σ.w123263 _).ne', mul_zero]
  set δ := w093574 k ξ
  have h1 := w702420 δ hc.aeval_eq_zero (w872776 x (σ.s c 1))
  have w918091 := w702420 δ hc.aeval_eq_zero (w872776 x (σ.s c 0))
  rw [w853243 hsep, mul_one] at h1 w918091
  have hl := congrArg δ hu
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hl
  have w527015 : aevalAeval ξ υ (σ.w779542 (w399135 x) (w872776 x) c) =
      aevalAeval ξ υ (derivative (w197318 x)) * (aevalAeval ξ υ (w872776 x (σ.s c 0)) ^ 2 * δ u) := by
    simp only [w779542, w134753, map_sub, map_mul]
    rw [h1, w918091]
    linear_combination (aevalAeval ξ υ (w872776 x (σ.s c 0)) * aevalAeval ξ υ (derivative (w197318 x))) *
      hl.symm + (aevalAeval ξ υ (derivative (w197318 x)) * δ (aevalAeval ξ υ (w872776 x (σ.s c 0)))) * hu
  have hδ : δ u ≠ 0 := fun h' => hW (by rw [w527015, h', mul_zero, mul_zero])
  have w905690 : w903725 k u := (w646193 hsep).2 hδ
  have w502249 : ∀ j : Fin 3, aevalAeval ξ υ (w872776 x (σ.s σ.w827718 j)) /
      aevalAeval ξ υ (w872776 x (σ.s σ.w827718 0)) ∈ adjoin k {u, v} := by
    intro j
    rw [hN, hN, σ.w778034, σ.w778034, mul_div_mul_right _ _ (pow_ne_zero _ hκ.ne_zero)]
    exact div_mem (w474797 u v _) (w474797 u v _)
  have w579870 := (h.w793304 hc σ.w827718).1
  have hξ : ξ = aevalAeval ξ υ (w872776 x (σ.s σ.w827718 1)) /
      aevalAeval ξ υ (w872776 x (σ.s σ.w827718 0)) := by
    have := hc.w316870.2 h.w514982
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ w579870]
  have w202142 : υ = aevalAeval ξ υ (w872776 x (σ.s σ.w827718 2)) /
      aevalAeval ξ υ (w872776 x (σ.s σ.w827718 0)) := by
    have := hc.w316870.2 h.w983083
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [this, mul_div_cancel_right₀ _ w579870]
  have htop : adjoin k {u, v} = ⊤ := by
    refine top_le_iff.1 (hc.w477668 ▸ adjoin_le_iff.2
      (Set.insert_subset_iff.2 ⟨?_, Set.singleton_subset_iff.2 ?_⟩))
    · exact (congrArg (· ∈ adjoin k {u, v}) hξ).mpr (w502249 1)
    · exact (congrArg (· ∈ adjoin k {u, v}) w202142).mpr (w502249 2)
  exact ⟨w570765 w905690.1 (w024196 x c) h0 htop
    (w892094 (w024196 x c) (h.irreducible hk c)), w905690⟩

theorem Core.w915059 (h : Core x) (hk : w368040 k σ.w095456) (hc : w309741 ξ υ (w197318 x)) :
    σ.w163507 ξ υ (w399135 x) (w872776 x) := by
  have hn : (finrank k⟮ξ⟯ K : k) ≠ 0 := by
    rw [← hc.natDegree_eq, w724366]
    exact hk _ (by have := w234588 σ; omega) le_rfl
  have hsep : w903725 k ξ := w847999 hc.transcendental hc.w477668 hn
  have hy := hc.w417036.2 hsep
  have w579870 := (h.w793304 hc σ.w827718).1
  refine ⟨w024196 x, w724366 x, w614655 x, fun c => ?_,
    fun c => (h.w858080 hk hc hsep hy c).1, fun c => (h.w858080 hk hc hsep hy c).2, ?_, ?_⟩
  · rw [w556803]
    exact div_ne_zero (h.w793304 hc c).1 (pow_ne_zero _ hy)
  · have := hc.w316870.2 h.w514982
    rw [map_sub, map_mul, aevalAeval_C, aeval_X, sub_eq_zero] at this
    rw [w776887 hy, this, mul_div_cancel_right₀ _ w579870]
  · have := hc.w316870.2 h.w983083
    rw [map_sub, map_mul, aevalAeval_Y, sub_eq_zero] at this
    rw [w780816 hy, this, mul_div_cancel_right₀ _ w579870]

end v088177

end w439130.w250134
