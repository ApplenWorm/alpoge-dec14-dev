module
public import P.M40232
import P.M03227
import P.M64983
import P.M05564

namespace w439130.w611278.w960669.w607030
open MvPolynomial v160468

public theorem w938842 : w505243 := by
  intro p _ σ S _ _ P x ξ
  have ring := w573042 w911861
  obtain ⟨V, _, first, second, hj, hb⟩ := ring p S 1
  choose v w573381 using fun j => hb.2 (x (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)), ξ j)
  let h := eval₂Hom (Int.castRingHom V) v
  have e : ∀ a, first (h a) = x.comp (algebraMap _ P.Ring) a := fun a => RingHom.congr_fun (f := first.comp h)
    (MvPolynomial.ringHom_ext (fun r => by simp) fun j => by simpa [h] using congrArg Prod.fst (w573381 j)) a
  obtain ⟨δ, h₁, h₂⟩ := w715811 ring p (MvPolynomial σ ℤ) P.Ring S x 1 (fun a => second (h a))
    ⟨fun a b => by rw [map_add, hj.map_add, e, e], fun a b => by rw [map_mul, hj.map_mul, e, e]⟩
  exact ⟨δ, h₁, fun j => by simpa [h, h₂] using congrArg Prod.snd (w573381 j)⟩

end w439130.w611278.w960669.w607030
