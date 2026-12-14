import P.M41424
import P.M15162
import P.M56503
import P.M84789
import P.M71655

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial w387988.w430892

open w827606 w743285 w809715 in
theorem w716166 : w809715 := by
  classical
  intro w290048 cut presentation w634787 w080849 α h K _ A r c X hX
  obtain ⟨n', σ, w845741, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := w398425 w290048 presentation c
  obtain ⟨g, θ, w270241, w947525, w742439⟩ := w426947 ω G σ
  have hirr := w539528 w634787 hρ hΛ hf
  obtain ⟨w871030, _, _, o, ξ, w938824, w117854, hadj, hξ⟩ := w278811 (E := v864631) hρ hirr
  have hgen := w994200 (ω := ω) hρ hΛ w938824 w117854 hadj fun q m hq =>
    w537941 hρ hirr w938824 hξ hq
  refine ⟨g, fun d => (w080849 K r (Fin n) ρ ω G (α (g + d)) v864631).toFinset.image (v576004 f),
    fun F _ w345919 P m z hP hm hz => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion w345919).toRingHom.toAlgebra
  have : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have w780938 : (m • f (.ofMul P)).v753664 fun l => algebraMap F v864631 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F', _, y, hH, hQ, hPQ, w465117, w795580, w774704⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω G span closed hΛ
    w270241 w947525 w871030 o ξ hgen σ w845741 w742439 F v864631 (f (.ofMul P)) m z ((w660725 hf hσ P).2 hP) hm w780938
  obtain ⟨F'', _, y'', w070161, w417329, hrank, w244452⟩ := w362624 F' y
  have w606310 : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
  refine ⟨v576004 f H, Finset.mem_image.2 ⟨H, by simpa using hH, rfl⟩, (f.symm Q).toMul, F'', ‹_›, y'',
    w070161, (hf _ _).1 ?_, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [w606310]
    simpa only [w417329] using hQ
  · rw [w901920, ofMul_mul, map_add, ofMul_inv, map_neg, w606310, neg_add_eq_sub]
    exact hPQ
  · rw [← w660725 hf hσ, ofMul_mul, map_add, w606310]
    exact w465117 _ ((w901920 f H b).1 hb)
  · rw [hrank, mul_comm]
    exact Nat.mul_le_mul_right _ w795580
  · rw [w244452]
    exact w774704

end w630365
