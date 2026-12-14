import P.M18148
import P.M68066

set_option autoImplicit false
open MvPolynomial
namespace w675311

theorem w134812 : v119115 → w652263 → w407628 → w197087 → w216952 := by
  intro o w086941 qs w150603 s N n d a b r w277002
  obtain ⟨c, hc⟩ := w150603 s N n d a b r
  refine ⟨c ^ (a * (n + 1) + b + 1) + (c * (a * (n + 1) + b + 1) + r), fun K _ _ M F g H hr H1 hF fa hH => ?_⟩
  obtain ⟨hF', e⟩ := ((o.w149801 s N n d a b K F).1 hF).1 g
  obtain ⟨D, w109557, hD, w962180⟩ := hc K _ H hr H1 hF' hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := w801605.w225675 hα (hH α).1 H1 (hH α).2 hr
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, w801605.size H1 hD hm, fun O hO => ?_⟩
  replace fa := fa O hO
  have w457948 := ((o.sat N O _).2.2.2.2.2.2 K O.subtype).2.2.2.2 n d a b fa.2
  rw [(o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1, w001567, (o.sat N K _).2.1] at w457948
  obtain ⟨t, ht⟩ := qs N n d a b K O D (w001567 d F) g w277002 (natCast_mem O D) w457948 (w086941 s N n d a b K O F fa) (e ▸ w962180 O)
  have e0 := mul_ne_zero s.succ_ne_zero hF.pos.ne'
  have h1 := (o.w547636 s N K F).2.2.2.2.2.2.2.2.1 O.toSubring ((t : K) • g.val) fa.1.1 (fun i j => (ht i j).1) α
  rw [((o.w547636 s N K F).2.2.2.1 d hF.w248965).2.1, coeff_C_mul] at h1
  have h2 : (t : K) * m ∈ O := w801605.low O e0 t.ne_zero (natCast_mem O m) (by
    rw [em, ← mul_assoc]
    exact mul_mem h1 (w801605.int O hy))
  obtain ⟨β, hβ⟩ := fa.1.2
  have h3 := (o.w547636 s N K (w547636 g.val F)).2.2.2.2.2.2.2.2.1 O.toSubring
    (((D : K) ^ (a * (n + 1) + b + 1) * (t : K)⁻¹) • (g⁻¹).val) (fun γ => w801605.int O (hH γ).1) (fun i j => (ht i j).2) β
  rw [((o.w547636 s N K _).2.2.2.1 d hF'.w248965).2.1, (o.w547636 s N K F).2.1, g.mul_inv, (o.w547636 s N K F).1, coeff_C_mul] at h3
  have h4 := w801605.v485831 O e0 hβ h3
  have t0 := t.ne_zero
  refine fun i j => ⟨?_, ?_⟩
  · convert mul_mem (natCast_mem O m) (mul_mem h4 (ht i j).1) using 1
    push_cast
    field_simp
  · convert mul_mem h2 (ht i j).2 using 1
    generalize (g⁻¹).val i j = w
    push_cast
    field_simp

end w675311
