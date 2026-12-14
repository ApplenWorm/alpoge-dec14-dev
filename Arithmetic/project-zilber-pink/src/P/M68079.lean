import P.M31448

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

section w638756
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem w728606 {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    v110816 b (w996693 𝔽 f) = w996693 ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [v110816, w996693, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end w638756

namespace w073616
variable {T T' : v556251} {n : Type} [Fintype n] [DecidableEq n] (h : w073616 T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w894643 (S : T'.Sub ι) : T'.v229830 S ↔ T.v229830 (h.e ι S) := by
  unfold v556251.v229830
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.w857491, ← h.w857491, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem w546097 (S : T'.Sub ι) : T.v857391 (h.e ι S) = Fintype.card n * T'.v857391 S := by
  unfold v556251.v857391
  rw [← h.o ι, ← h.w857491, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem w391798 {ℓ : ℕ} (hT : T.v001542 ℓ) : T'.v001542 ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, w684512, h.w857491]
  exact hT _ ((h.mem S).1 hS) q hq

theorem w207173 (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.w530411 S') = (h.e ι S).v663963 (w996693 ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').v663963 (w996693 ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [v747052.Sub.w747032, (h.e _).map_inf, h.comap, h.comap, w805897, w805897]

theorem w709697 : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [v747052.Sub.w972527] using h.o Unit

end w073616

namespace w558936
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : w322504.{0} ℚ}
  {N : w322504.{0} 𝔽} (st : w558936 b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w207173 (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.w530411 S') = (st.e ι S).v663963 (w996693 ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').v663963 (w996693 ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [v747052.Sub.w747032, map_inf, st.comap, st.comap, w728606, w728606]

theorem w745902 (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (w837720 𝔽 t)) = (st.e ι S).map (w837720 ℚ (w499643 n t)) := by
  rw [st.map, w744062]

theorem w971072 (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.v663963 (w837720 𝔽 t)) = (st.e κ S).v663963 (w837720 ℚ (w499643 n t)) := by
  rw [st.comap, w744062]

end w558936

theorem w573156 {K : Type} [Field K] {M : w322504.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [v747052.Sub.v279948, w064716, w115685, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end w439130.w906888
