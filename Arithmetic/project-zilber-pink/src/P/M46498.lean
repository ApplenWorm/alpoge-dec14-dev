import Mathlib
import P.M33870
import P.M96595
import P.M51919
import P.M62237
import P.M21923
import P.M60543
import P.M45720

namespace v648205

namespace w507089

namespace w836705

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem w952104 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) :
    (∏ p ∈ S, w111975 K M p (k p)) * 2 ^ (w685162 K M).card ≤ (w375808 K M S k).index := by
  classical
  set H : Option (Ideal (𝓞 K)) → Subgroup Kˣ :=
    fun i => Option.elim i (w646210 K M) (fun p => w186004 K p (k p) ⊔ w736621 K M) with hH
  set e : Ideal (𝓞 K) ↪ Option (Ideal (𝓞 K)) := ⟨some, Option.some_injective _⟩ with he
  set s : Finset (Option (Ideal (𝓞 K))) := insert none (S.map e) with hs
  have hnone : none ∉ S.map e := by simp [he]
  have hinf : (⨅ i ∈ s, H i) = w375808 K M S k := by
    ext x
    simp [hs, he, hH, w375808, Subgroup.mem_iInf, Subgroup.mem_inf]
  have hsurj : ∀ g : Option (Ideal (𝓞 K)) → Kˣ, ∃ x : Kˣ, ∀ i ∈ s, x * (g i)⁻¹ ∈ H i := by
    intro g
    obtain ⟨b, hb1, hb2⟩ := w435568 S hS k (fun p => g (some p)) (fun _ => g none)
    refine ⟨b, ?_⟩
    intro i hi
    rcases i with _ | p
    · show b * (g none)⁻¹ ∈ w646210 K M
      rw [w825554]
      intro v _
      have w573381 := hb2 v
      have hbx : embedding_of_isReal v.2 (b : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero b)
      have hgx : embedding_of_isReal v.2 ((g none : Kˣ) : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero _)
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← div_eq_mul_inv, div_pos_iff]
      rcases lt_or_gt_of_ne hgx with hg | hg
      · right
        refine ⟨?_, hg⟩
        rcases lt_or_gt_of_ne hbx with h | h
        · exact h
        · exact absurd (w573381.mp h) (not_lt.mpr hg.le)
      · left
        exact ⟨w573381.mpr hg, hg⟩
    · have hp : p ∈ S := by simpa [hs, he] using hi
      exact Subgroup.mem_sup_left (hb1 p hp)
  have hidx := w046104 s H hsurj
  rw [hinf, hs, Finset.prod_insert hnone, Finset.prod_map] at hidx
  rw [hidx]
  have h0 : (H none).index = 2 ^ (w685162 K M).card := w995754
  rw [h0, mul_comm]
  apply le_of_eq
  congr 1

end w836705

end w507089

end v648205
