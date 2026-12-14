module
public import P.M50270
public import P.M67321

@[expose] public section

namespace w439130.w611278.w141474

open MvPolynomial w439130.v587466 TensorProduct

variable {B K ι T : Type} [CommRing B] [Field K] [Algebra B K] [CommRing T] [Algebra B T]

private theorem w104680 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o c a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (w950279 B y c)
        ((1 : T) ⊗ₜ[B] (⟨_, w834210 y a c⟩ : w667821 B y c)) =
      ((w270602 B T hy o c)⁻¹ * w270602 B T hy o a : (T ⊗[B] w208618 B y)ˣ) := by
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, w270602, w270602, ← map_inv,
    ← map_mul, Units.coe_map]
  change _ = (1 : T) ⊗ₜ[B] _
  congr 1
  ext
  simp [w950279, w475831, mul_comm (y o / y c), div_mul_div_cancel₀ (hy o)]

private theorem w709923 {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a : ι) :
    Algebra.TensorProduct.map (AlgHom.id T T) (w950279 B y o)
        ((1 : T) ⊗ₜ[B] (⟨_, w834210 y a o⟩ : w667821 B y o)) = w270602 B T hy o a := by
  rfl

theorem w821580 : w590873 := by
  intro hk hh hm B K ι T _ _ _ _ _ y hy o hg hc
  refine ⟨fun G hG => ?_, fun d G hG h0 c => ?_⟩
  · have h := congrArg (Algebra.TensorProduct.map (AlgHom.id T T) (w950279 B y o))
      (RingHom.mem_ker.1 ((hk B K ι T y o hy hg).ge (Ideal.mem_sup_left hG)))
    rw [comp_aeval_apply, map_zero] at h
    simpa only [w709923 hy] using h
  · have h : aeval (fun a => (1 : T) ⊗ₜ[B] (⟨_, w834210 y a c⟩ : w667821 B y c)) G = 0 := by
      refine hc c ?_
      rw [comp_aeval_apply, map_zero]
      simp only [w104680 hy o c, Units.val_mul]
      rw [w306198 hG, h0, mul_zero]
    have hG' := (hk B K ι T y c hy hg).le (RingHom.mem_ker.2 h)
    refine hh T ι _ c d G (hm B T ι (algebraMap B T) (v064536 B y) fun H hH m => ?_) hG hG'
    exact RingHom.mem_ker.2 (hg H (RingHom.mem_ker.1 hH) m)

end w439130.w611278.w141474
