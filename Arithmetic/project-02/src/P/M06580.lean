import P.M35447
import P.M32220

namespace w439130.w902588.w647378.w753944

open w439130.w902588

def w664705 (Ω : Type) [Field Ω] [Algebra ℂ Ω] : Submodule Ω (Derivation ℤ Ω Ω) where
  carrier := {d | w900565 d}
  add_mem' := by
    intro a b ha hb c
    rw [Derivation.add_apply, ha c, hb c, add_zero]
  zero_mem' := by
    intro c
    rfl
  smul_mem' := by
    intro r d hd c
    rw [Derivation.smul_apply, hd c, smul_zero]

private theorem w830782 (hD : w723644) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    {y : ι → Ω} (hy : IsTranscendenceBasis ℂ y) {d : Derivation ℤ Ω Ω} (hd : w900565 d)
    (h0 : ∀ i, d (y i) = 0) : d = 0 := by
  obtain ⟨e, -, he⟩ := (hD ℂ Ω).1 ι y hy 0 0
  have h1 := he d ⟨fun c => by rw [hd c]; rfl, fun i => by rw [h0 i]; rfl⟩
  have h2 := he 0 ⟨fun c => rfl, fun i => rfl⟩
  rw [h1, h2]

theorem w146800 (hD : w723644) (Ω : Type) [Field Ω] [Algebra ℂ Ω] {s : ℕ}
    (hs : Algebra.trdeg ℂ Ω = s) :
    Module.Finite Ω (w664705 Ω) ∧ Module.finrank Ω (w664705 Ω) = s := by
  have : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).mpr (algebraMap ℂ Ω).injective
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hcard : Cardinal.mk ι = s := hy.cardinalMk_eq_trdeg.trans hs
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0 (n := s))
  have := Fintype.ofFinite ι
  have hc : Fintype.card ι = s := by
    rw [Cardinal.mk_fintype] at hcard
    exact_mod_cast hcard
  let f : w664705 Ω →ₗ[Ω] (ι → Ω) :=
    { toFun := fun d i => (d : Derivation ℤ Ω Ω) (y i)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun r a => by ext i; simp }
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      exact w830782 hD hy d.2 (fun i => congrFun hd i)
    · intro v
      obtain ⟨e, ⟨he1, w441559⟩, -⟩ := (hD ℂ Ω).1 ι y hy 0 v
      exact ⟨⟨e, fun c => by rw [he1 c]; rfl⟩, funext fun i => w441559 i⟩
  let eqv := LinearEquiv.ofBijective f hbij
  refine ⟨Module.Finite.equiv eqv.symm, ?_⟩
  rw [eqv.finrank_eq, Module.finrank_fintype_fun_eq_card, hc]

private def w599111 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) (hd : w900565 d) :
    IntermediateField ℂ Ω where
  carrier := {z | d z = 0}
  mul_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => hd c
  inv_mem' := by
    intro a ha
    change d a = 0 at ha
    change d a⁻¹ = 0
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem v199254 (hD : w723644) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S : Set Ω)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ S) Ω) (d : Derivation ℤ Ω Ω)
    (hd : w900565 d) (hS : ∀ z ∈ S, d z = 0) : d = 0 := by
  set K := IntermediateField.adjoin ℂ S
  have hK : K ≤ w599111 d hd := IntermediateField.adjoin_le_iff.mpr hS
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  ext z
  have hz : IsAlgebraic K z := Algebra.IsAlgebraic.isAlgebraic z
  exact ((hD K Ω).2 z).mp hz d (fun c => hK c.2)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

omit [w030724 k F] in
private theorem w247172 : (0 : v211053 k F).v957260 = 0 := by
  simp [v211053.v957260]

omit [w030724 k F] in
private theorem w221478 (P : w877358 k F) (n : ℤ) :
    v211053.v957260 (Finsupp.single P n) = n := by
  unfold v211053.v957260
  exact Finsupp.sum_single_index rfl

theorem w822621 (hL : w325526) (X : Frame k F) :
    (Module.finrank k (X.R 2 0) : ℤ) = 3 * w236986 k F - 3 + Module.finrank k (X.R (-1) 0) := by
  have h := hL.w263489 k F X ((2 : ℤ) • X.K + 0)
  have hK := hL.w350606 k F X
  have hE : X.K - ((2 : ℤ) • X.K + 0) = (-1 : ℤ) • X.K + 0 := by abel
  rw [hE, v211053.w763942, v211053.w276862, w247172, hK] at h
  unfold Frame.R
  linarith

theorem w211043 (hL : w325526) (P : w877358 k F) {N : ℕ}
    (hN : 2 * (w236986 k F : ℤ) - 2 < N) :
    (Module.finrank k (w169090 k (Finsupp.single P (N : ℤ))) : ℤ) = N + 1 - w236986 k F := by
  have h := hL.w556807 k F (Finsupp.single P (N : ℤ)) (by rw [w221478]; exact hN)
  rw [w221478] at h
  exact h

theorem w735181 (hL : w325526) (P : w877358 k F) {N : ℕ} (hN : 2 * w236986 k F ≤ N + 1) :
    ∃ u ∈ w169090 k (Finsupp.single P ((N + 1 : ℕ) : ℤ)), ¬ P.v494659 (-N) u := by
  have hE : Finsupp.single P ((N + 1 : ℕ) : ℤ) - Finsupp.single P 1 = Finsupp.single P (N : ℤ) := by
    rw [← Finsupp.single_sub]
    congr 1
    push_cast
    ring
  have h := hL.w905596 k F (Finsupp.single P ((N + 1 : ℕ) : ℤ)) P (by rw [w221478]; exact_mod_cast hN)
  rw [hE] at h
  by_contra hno
  push Not at hno
  have hle : w169090 k (Finsupp.single P ((N + 1 : ℕ) : ℤ)) ≤ w169090 k (Finsupp.single P (N : ℤ)) := by
    intro u hu
    have hu' := (hL.w335429 k F _ u).mp hu
    rw [hL.w335429 k F]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      simpa using hno u hu
    · simpa [Finsupp.single_apply, Ne.symm hQ] using hu' Q
  have : FiniteDimensional k (w169090 k (Finsupp.single P (N : ℤ))) := hL.w581873 k F _
  have := Submodule.finrank_mono hle
  omega

end w439130.w902588.w647378.w753944
