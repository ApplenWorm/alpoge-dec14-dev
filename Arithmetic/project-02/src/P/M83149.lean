import P.M83051
import P.M32220

namespace w439130.w902588

theorem w562519 : w183242 := by
  intro hM hA hC hR hP k F E _ _ _ _ _ _ _ _ _ _ Q f hf
  have hz := (Q.v746011 F).w768506 hP
  have w333658 : (Q.v746011 F).v901826 ≠ 0 := (Q.v746011 F).w211839 hP
  obtain ⟨z, w080598⟩ : ∃ z, z = (Q.v746011 F).v901826 := ⟨_, rfl⟩
  rw [← w080598] at hz w333658
  have w475601 : ∀ a : F, a ∈ (Q.v746011 F).R → algebraMap F E a ∈ Q.R := fun a ha =>
    ValuationSubring.mem_comap.mp ha
  have w610397 : ∀ a : F, a ≠ 0 → (Q.v746011 F).v121985 a = 0 → Q.v121985 (algebraMap F E a) = 0 := by
    intro a ha h0
    have ha' : algebraMap F E a ≠ 0 := (map_ne_zero _).mpr ha
    have h1 : a ∈ (Q.v746011 F).R := (hR k F _ a).mpr (Or.inr (by omega))
    have h2 : a⁻¹ ∈ (Q.v746011 F).R :=
      (hR k F _ a⁻¹).mpr (Or.inr (by rw [(Q.v746011 F).w926864 hM ha]; omega))
    have g1 := ((hR k E Q _).mp (w475601 a h1)).resolve_left ha'
    have g2 := ((hR k E Q _).mp (w475601 _ h2)).resolve_left (by simpa using ha')
    rw [map_inv₀, Q.w926864 hM ha'] at g2
    omega
  have w332046 : 0 ≤ Q.v121985 (algebraMap F E z) := by
    have h1 : z ∈ (Q.v746011 F).R := (hR k F _ z).mpr (Or.inr (by omega))
    exact ((hR k E Q _).mp (w475601 z h1)).resolve_left ((map_ne_zero _).mpr w333658)
  have hfu : f = z ^ ((Q.v746011 F).v121985 f) * (f * z ^ (-(Q.v746011 F).v121985 f)) := by
    rw [← mul_assoc, mul_comm (z ^ _) f, mul_assoc, ← zpow_add₀ w333658, add_neg_cancel, zpow_zero, mul_one]
  have hu0 : f * z ^ (-(Q.v746011 F).v121985 f) ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ w333658)
  have w074567 : (Q.v746011 F).v121985 (f * z ^ (-(Q.v746011 F).v121985 f)) = 0 := by
    rw [hM k F _ _ _ hf (zpow_ne_zero _ w333658), (Q.v746011 F).w674486 hM w333658, hz]
    ring
  have w076856 := w610397 _ hu0 w074567
  unfold w877358.w444202
  rw [← w080598, Int.toNat_of_nonneg w332046]
  conv_lhs => rw [hfu]
  rw [map_mul, map_zpow₀, hM k E Q _ _ (zpow_ne_zero _ ((map_ne_zero _).mpr w333658)) ((map_ne_zero _).mpr hu0),
    Q.w674486 hM ((map_ne_zero _).mpr w333658), w076856]
  ring

end w439130.w902588
