import P.M82316
import P.M33241
import P.M32220
import P.M18351

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w934179 : w579405 := by
  intro hC hG hK w436837 L Ω F _ _ _ _ _ _ b S V hb hV f hf g hg
  have k := hK L Ω F b S V hb hV
  have ch := w436837 L Ω F b S V hb hV f hf
  have hf' : v954533 b V.v f⁻¹ := fun w => by
    rw [← hf w]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := w436837 L Ω F b S V hb hV _ hf'
  have w085608 : f ≠ 0 := by simpa using ch.w063401 0
  have u1 : ∀ i, V.v i f = 1 := fun i => ((hG L Ω F b hb _ _).2 (ch.w290733 i)).1
  obtain ⟨n, hn⟩ := w050846 hC (inv_ne_zero w085608) (a := g) (by simpa using hg.1)
  obtain ⟨R, hR⟩ := ch.ring
  obtain ⟨R', hR'⟩ := ch'.ring
  refine ⟨n + 1, fun ν => ?_⟩
  have g1 : w220534 Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge (ch.const _ (hb.v159485 ν))) (hR.ge hg))
  have g2 : w220534 Ω ν * g * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
    rw [mul_assoc]
    exact hR'.le (R'.mul_mem (hR'.ge (ch'.const _ (hb.v159485 ν))) (hR'.ge ⟨hn, fun i => by simpa [u1] using hg.2 i⟩))
  generalize w220534 Ω ν * g = h at g1 g2
  have s1 : f ^ (n + 1) + h ∈ V.A Ω f := hR.le (R.add_mem (R.pow_mem (hR.ge ch.self) _) (hR.ge g1))
  have w510753 : ∀ β, V.w799124 (f ^ (n + 1) + h) β ↔ V.w799124 f β := fun β => by
    have h2 := ch'.reg _ g2 β
    unfold w815563.w799124 at h2 ⊢
    rw [hV.w574632 _ _ _ (g1.2 _) (by simp [u1]), hV.w297342 (by simp [u1]), hV.w675989 (u1 _)] at h2
    rw [hV.w315292 _ _ _ (by simp [u1]) (g1.2 _), hV.w297342 (u1 _).le]
    exact w746812 hC _ ((hV.w978195 (u1 _).le).1 (u1 _)) n (ch.reg h g1 β) h2
  refine ⟨fun w => ⟨fun hw => (hf w).1 ?_, ?_⟩, fun x => w746812 hC x w085608 n (g1.1 x) (g2.1 x), w510753⟩
  · have he := fun c => (hw c).1
    have h1 := ((hG L Ω F b hb w _).1 he).1 hw
    have h2 : w f ≤ 1 := not_lt.1 fun h2 => by
      have h3 : w f⁻¹ ≤ 1 := by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h2).le
      have h4 : w ((f ^ (n + 1) + h) * f⁻¹ ^ n) ≤ 1 := by
        rw [map_mul, map_pow]; exact mul_le_one' h1.1 (pow_le_one₀ zero_le h3)
      refine h2.not_ge ?_
      convert w.map_sub_le h4 (ch'.val _ g2 w he h3).1 using 2
      rw [inv_pow]
      field_simp
      ring
    exact ((hG L Ω F b hb w _).1 he).2 ⟨h2, fun l hl => ((ch.val _ s1 w he h2).2 l hl).elim h1.2⟩
  · rintro ⟨i, rfl⟩
    refine (k.w290733 i _).2 ⟨s1.2 i, fun l hl => ?_⟩
    obtain ⟨P, hP⟩ := w735181 hC ((k.w290733 i f).1 (ch.w290733 i)).2
    exact hP ((w510753 ⟨i, P⟩).1 (by unfold w815563.w799124; rw [hl]; exact P.w133803 hC.w041664 l))

end w439130.w902588.w984841
