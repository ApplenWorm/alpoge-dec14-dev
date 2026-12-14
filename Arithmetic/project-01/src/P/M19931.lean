module
public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

private theorem w221475.v952110 {p : ℕ} {B A : Type} [CommRing B] [CommRing A]
    {ρ : B →+* A} {h : B → A} (hh : w221475 p ρ 0 h) (n : ℤ) : h n = 0 := by
  let G : B →+ A := AddMonoidHom.mk' h fun a b => by simp [hh.map_add]
  have : G.comp (Int.castAddHom B) = 0 := AddMonoidHom.ext_int (by simpa [G] using hh.v117787)
  simpa [G] using DFunLike.congr_fun this n

theorem w140864 : w992747 := by
  intro hTK p _ B R σ _ _ _ _ _ f W F π δ hδ
  have hp := (Fact.out : p.Prime).ne_zero
  have w998640 : ∀ i, w221475 p π 0 (F.w293335 p π i) := fun i => w235182 π (F.part i)
  refine ⟨?_, w998640, fun j => ?_, fun i j => ?_, fun A _ _ x ε δ' w472162 b => ?_⟩
  · convert (hδ.v305283 (π W ^ p)).v121055
      (w221475.v078602 Finset.univ (fun i => δ (f i)) 0 _ fun i _ => w998640 i) using 1
    · simp
    · rfl
  · simp [w114334.w900221, w114334.w293335, F.w384447, apply_ite, zero_pow hp, mul_comm]
  · simp only [w114334.w293335, F.w384447]
    split_ifs <;> simp [zero_pow hp]
  · have hh := w472162.v121055 ((hδ.map x).v305283 ε)
    rw [map_one, mul_one, sub_self] at hh
    obtain ⟨Λ, hΛ, w939718⟩ := hTK p ℤ B A (x.comp π) _ hh fun n => hh.v952110 n
    have key := congrArg Λ (F.expand b)
    simp only [map_sum, hΛ, w939718, RingHom.comp_apply] at key
    have hsum : ∑ i, x (π (F.part i b)) ^ p * (δ' (f i) - ε * x (δ (f i))) =
        ∑ i, δ' (f i) * x (π (F.part i b)) ^ p - ε * ∑ i, x (δ (f i)) * x (π (F.part i b)) ^ p := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [w114334.w900221, w114334.w293335, map_sub, map_mul, map_pow, map_sum]
    linear_combination key + hsum

end w439130.w611278.v160468
