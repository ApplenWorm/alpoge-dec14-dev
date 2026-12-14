import P.M17685

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

namespace w073616
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : v556251} (h : w073616 T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def w085186 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (v110816 ω t))

theorem w081691 (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.w085186 ω (w837720 (𝓞 𝔽) t) X = X.map t := by
  have hc : w837720 ℤ (w499643 (Fin (finrank ℚ 𝔽)) t) = w499643 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [w085186, w744062, hc, ← h.map, OrderIso.symm_apply_apply]

theorem w828485 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.w085186 ω (t * s) X = h.w085186 ω t (h.w085186 ω s X) := by
  rw [w085186, w085186, w085186, OrderIso.apply_symm_apply, v747052.Sub.v708928, w856571]

theorem w907824 (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.w085186 ω t (X ⊔ X') = h.w085186 ω t X ⊔ h.w085186 ω t X' := by
  rw [w085186, w085186, w085186, (h.e ι).map_sup, v747052.Sub.v732127, (h.e κ).symm.map_sup]

theorem w036285 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.w085186 ω (t + t') X ≤ h.w085186 ω t X ⊔ h.w085186 ω t' X := by
  rw [w085186, w085186, w085186, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, w181519]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [w228837]
  exact add_mem (v747052.Sub.v186788.1 le_sup_left (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩))
    (v747052.Sub.v186788.1 le_sup_right (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩))

end w073616

namespace w493996
variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) (ℓ : Nat.Primes) {T' : v556251}
  (h : w073616 (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w056535 (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.w085186 ω t (E.w335047 ℓ h ι S) ≤ E.w335047 ℓ h κ (S.map (v341367 t)) := by
  change (h.e κ).symm ((h.e ι (E.w335047 ℓ h ι S)).map (v110816 ω t)) ≤
    (h.e κ).symm (A.w199037 ℓ (E.st.e κ (S.map (v341367 t))))
  rw [w439275, (h.e κ).symm.le_iff_le, E.st.map, w017457 E.b_eq]
  exact A.w536965 ℓ _ _

end w493996
end w439130.w906888
