import P.M68079

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) (ℓ : Nat.Primes) {T' : v556251}
  (h : w073616 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

def w493996.w335047 (ι : Type) [Fintype ι] : E.B.M.Sub ι →o T'.Sub ι where
  toFun S := (h.e ι).symm (A.w199037 ℓ (E.st.e ι S))
  monotone' _ _ hS := (h.e ι).symm.monotone ((A.w199037 ℓ).monotone (OrderHomClass.mono (E.st.e ι) hS))

namespace w493996

@[simp] theorem w439275 (S : E.B.M.Sub ι) : h.e ι (E.w335047 ℓ h ι S) = A.w199037 ℓ (E.st.e ι S) :=
  (h.e ι).apply_symm_apply _

theorem w658227 (S : E.B.M.Sub ι) : T'.v229830 (E.w335047 ℓ h ι S) ∧ T'.v857391 (E.w335047 ℓ h ι S) = w322504.w553964 S := by
  refine ⟨(h.w894643 _).2 (by rw [w439275]; exact (A.w087250 ℓ _).1), ?_⟩
  have key := h.w546097 (E.w335047 ℓ h ι S)
  rw [w439275, (A.w087250 ℓ _).2, E.st.w553964] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem w652052 (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.w335047 ℓ h (ι ⊕ κ) (S.w530411 S') = (E.w335047 ℓ h ι S).w530411 (E.w335047 ℓ h κ S') := by
  apply (h.e (ι ⊕ κ)).injective
  rw [h.w207173, w439275, w439275, w439275, E.st.w207173, ← top_inf_eq ((E.st.e ι S).v663963 _),
    ← w790957.w361061 (R := ℚ), ← w790957.w361061 (R := ℚ), A.w373948, A.w373948,
    show A.w199037 ℓ ⊤ = _ from (A.w546284 ℓ).w557385 A.mass, inf_assoc]
  refine inf_eq_right.2 ?_
  rw [v747052.Sub.v186788]
  intro x hx
  have h1 := (v747052.Sub.w336600.1 hx.1)
  have h2 := (v747052.Sub.w336600.1 hx.2)
  rw [v747052.Sub.v998217]
  rintro ⟨j | j, m⟩
  · exact v747052.Sub.v998217.1 ((A.w087250 ℓ (E.st.e ι S)).1.2.1 h1) (j, m)
  · exact v747052.Sub.v998217.1 ((A.w087250 ℓ (E.st.e κ S')).1.2.1 h2) (j, m)

theorem w289452 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.w335047 ℓ h ι (S ⊓ S'.v663963 (w837720 𝔽 t)) = E.w335047 ℓ h ι S ⊓ (E.w335047 ℓ h κ S').v663963 t := by
  apply (h.e ι).injective
  rw [w439275, map_inf, E.st.w971072, A.w373948, map_inf, h.comap, w439275, w439275]

theorem w918109 (a : T'.w696799 (w354531 v642603))
    (ha : ∀ g ι [Fintype ι] (S : T'.Sub ι), h.e ι (a.app g S) = (A.w167406 ℓ).app g (h.e ι S)) (g : w354531 v642603) (ι : Type)
    [Fintype ι] (S : E.B.M.Sub ι) : a.app g (E.w335047 ℓ h ι S) = E.w335047 ℓ h ι ((E.B.act.hom g).app ι S) := by
  apply (h.e ι).injective
  rw [ha, w439275, w439275, A.w378212, E.act]

theorem w909020 (t : Matrix κ ι ℤ) (S : E.B.M.Sub ι) :
    (finrank ℚ 𝔽 : ℝ≥0∞) * T'.rel (E.w335047 ℓ h κ (S.map (w837720 𝔽 t))) ((E.w335047 ℓ h ι S).map t) =
      A.w546686 ℓ (w499643 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S) := by
  have key := h.rel (E.w335047 ℓ h κ (S.map (w837720 𝔽 t))) ((E.w335047 ℓ h ι S).map t)
  rw [Fintype.card_fin, w439275, h.map, w439275, E.st.w745902] at key
  exact key

end w493996
end w439130.w906888
