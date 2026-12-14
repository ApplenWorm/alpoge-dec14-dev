import P.M76733

noncomputable section

namespace w439130.w902588.v819083

open Module IntermediateField w647378
open scoped Classical

private theorem w139700 {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    (D : Derivation ℤ Ω Ω) (h : ∀ c, D (algebraMap K Ω c) = 0) {x : Ω} (hx : IsAlgebraic K x) :
    D x = 0 := by
  let D' : Derivation K Ω Ω :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c y => by simp [Algebra.smul_def, h]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have e := D'.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_mul, mul_eq_zero] at e
  exact e.resolve_left
    ((minpoly.irreducible hx.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K x))

theorem w475867 : w246209 := by
  intro w537204 g hg Ω F _ _ _ _ hG Ω' F' _ _ _ _ _ i j hj X'
  have := hG.w482450
  have := hG.alg
  obtain ⟨w518082, w728969, -⟩ := w537204.ext.1 Ω F Ω' F' i.toRingHom j hj
  have : w030724 Ω' F' := w518082
  have hgg : w236986 Ω' F' = g := by rw [w728969, hG.w858492]
  have : FaithfulSMul ℂ Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hc := hy.cardinalMk_eq_trdeg
  rw [hG.dim, Cardinal.mk_eq_nat_iff] at hc
  obtain ⟨e⟩ := hc
  letI : Fintype ι := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card ι = 3 * g - 3 := by rw [Fintype.card_congr e, Fintype.card_fin]
  choose d w579870 hdy using fun l : ι =>
    ((w537204.derive ℂ Ω).1 ι y hy 0 (fun m => if m = l then 1 else 0)).exists
  letI : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have : CharZero Ω := charZero_of_injective_ringHom (algebraMap ℂ Ω).injective
  have : FaithfulSMul Ω Ω' := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨κ, z, hz⟩ := exists_isTranscendenceBasis' Ω Ω'
  choose d' w423120 w502854 using fun l : ι =>
    ((w537204.derive Ω Ω').1 κ z hz ((Algebra.linearMap Ω Ω').compDer (d l)) 0).exists
  have w863252 : ∀ l c, d' l (i c) = i (d l c) := fun l c => w423120 l c
  have w149453 : ∀ l, w900565 (d' l) := by
    intro l w
    have h1 : algebraMap ℂ Ω' w = i (algebraMap ℂ Ω w) := (i.commutes w).symm
    rw [h1, w863252 l, w579870 l w]
    simp
  have w581550 : ∀ c : ι → Ω', Flat F' (∑ l, c l • d' l) → c = 0 := by
    intro c hc
    have w495259 := w537204.w727026 Ω' F' (by omega) _ (by
      intro w
      simp [fun l => w149453 l w]) hc
    letI : Algebra (w265185 Ω F) Ω' := (i.toRingHom.comp (algebraMap (w265185 Ω F) Ω)).toAlgebra
    have : CharZero (w265185 Ω F) := charZero_of_injective_ringHom (algebraMap ℂ _).injective
    let ι₀ : Ω →ₐ[w265185 Ω F] Ω' := { i.toRingHom with commutes' := fun μ => rfl }
    have w225853 : ∀ x : Ω, (∑ l, c l • d' l) (i x) = 0 := by
      intro x
      exact w139700 (K := w265185 Ω F) _
        (fun μ => w495259 _ (w537204.w309107 Ω F Ω' F' i j hj μ.1 μ.2 1).1)
        ((Algebra.IsAlgebraic.isAlgebraic x).algHom ι₀)
    funext m
    have h1 := w225853 (y m)
    simp [w863252, hdy] at h1
    simpa using h1
  intro q hq h
  choose a ha using fun l => ((w537204.pairing Ω' F' X').1 (d' l) 0).exists
  exact (w537204.square Ω' F' X' ι d' a (by omega) (by rw [hcard, hgg]; omega)
    (fun l => (ha l).1)).1 w581550 q hq (fun l => h _ _ (ha l).1)

end w439130.w902588.v819083
