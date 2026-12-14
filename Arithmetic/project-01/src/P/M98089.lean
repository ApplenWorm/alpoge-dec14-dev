module
public import P.M19866

@[expose] public section

namespace w439130.w611278.w141474

open w439130.v587466 TensorProduct

theorem w370322 : w251801 := by
  intro hF R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ w438711 hμ s z hz E j l
  set v := w342159 B F.coord F.origin F.order s
  set p : w189907 B F.coord (F.order + 2) :=
    ⟨_, π.w382116.w772129 F.w867504 E j F.origin s.2⟩
  have w573381 : ((v : w208618 B F.coord) : K) = (s : K) / F.coord F.origin ^ F.order := rfl
  have key : π.w382116.minor π.base • w342159 B F.coord F.origin _ p =
      ∑ i, π.v010477 E j i • 𝒟.w452204 i v := by
    apply Subtype.ext
    have hw := w438711.2.2.2.2.2.2
    simp only [Algebra.smul_def, w689945.v010477, map_mul, mul_assoc]
    push_cast
    simp only [hw]
    rw [← (hF B K _ _ g F.coord π.w382116 π.injective).1 π.base E j]
    simp [w342159, p, w573381, mul_div_cancel_left₀ _ (pow_ne_zero _ (F.w867504 _))]
  rw [hμ.2 E j l (𝒟.v690442 z) ((1 : T) ⊗ₜ[B] p)]
  · simp [w811071, p, Algebra.algebraMap_eq_smul_one]
  · have hd : ∀ i, (𝒟.v690442 z : Fin g → T ⊗[B] w208618 B F.coord) i =
        (1 : T) ⊗ₜ[B] 𝒟.w452204 i v := fun i => by
      change 𝒟.field i z = _
      rw [hz, ← w438711.2.1, 𝒟.w056959, w438711.2.1]
    simp only [hd, w811641, LinearMap.baseChange_tmul, algebraMap_smul, ← tmul_smul,
      ← tmul_sum, key]

end w439130.w611278.w141474
