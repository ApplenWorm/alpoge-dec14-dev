import P.M26430
import P.M44677
import P.M39399
import P.M84444

noncomputable section

namespace w439130.w902588

open IntermediateField Module

namespace w569157

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem w821394 (N : v752461 L t) {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    b.v791575 N = b'.v791575 N := by
  unfold w267866.v791575
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [← h w hw, he]⟩
  · rintro ⟨hs, w, hw, he⟩
    exact ⟨hs, w, hw, by rw [h w hw, he]⟩

theorem w929540 (N : v752461 L t) (c : w267866 L t) {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    w267866.w694117 N c b ↔ w267866.w694117 N c b' := by
  constructor
  · intro hc a ha
    rw [hc a ha, h a ha]
  · intro hc a ha
    rw [hc a ha, h a ha]

theorem w652236 {φ : w267866 L t → ℝ} (hφ : v114827 φ) (c : ℝ) : v114827 (c • φ) := by
  obtain ⟨⟨N, h⟩, a, ha, hp⟩ := hφ
  exact ⟨⟨N, fun b b' hs => by simp [h b b' hs]⟩, a, ha, fun b hb => by simp [hp b hb]⟩

open Classical in
theorem w846945 (hO : ∀ (N : v752461 L t) (b : w267866 L t), w181039 fun b' => ¬w267866.w694117 N b b')
    (N : v752461 L t) (c : w267866 L t) :
    v114827 fun b => if w267866.w694117 N c b then c.v791575 N else 0 := by
  classical
  refine ⟨⟨N, fun b b' hs => ?_⟩, ?_⟩
  · simp only [propext (w929540 N c hs)]
  · obtain ⟨a, ha, hp⟩ := hO N c
    exact ⟨a, ha, fun b hb => by simp [hp b hb]⟩

theorem w225216 (hA : ∀ p q : w267866 L t → Prop, w181039 p → w181039 q → w181039 fun b => p b ∧ q b)
    (hI : w831784 (v463997 (L := L) (t := t)))
    (hO : ∀ (N : v752461 L t) (b : w267866 L t), w181039 fun b' => ¬w267866.w694117 N b b')
    (N : v752461 L t) (π : w267866 L t → w877358 L N.1) (hπ : w298568 N π) (ψ : w877358 L N.1 →₀ ℝ) :
    v114827 (fun b => ψ (π b) * b.v791575 N) ∧
      v463997 (fun b => ψ (π b) * b.v791575 N) = ψ.sum (fun _ x => x) / finrank L⟮t⟯ N.1 := by
  classical
  obtain ⟨hsurj, hiff, -⟩ := hπ
  choose σ hσ using hsurj
  have w547274 : ∀ b, w267866.w694117 N (σ (π b)) b := fun b => (hiff _ _).mp (hσ (π b))
  let ι : w877358 L N.1 → w267866 L t → ℝ := fun P b => if w267866.w694117 N (σ P) b then (σ P).v791575 N else 0
  have hι : ∀ P, v114827 (ι P) := fun P => w846945 hO N (σ P)
  have heq : (fun b => ψ (π b) * b.v791575 N) = ∑ P ∈ ψ.support, ψ P • ι P := by
    funext b
    rw [Finset.sum_apply]
    by_cases hb : π b ∈ ψ.support
    · rw [Finset.sum_eq_single (π b)]
      · simp [ι, w547274 b, w821394 N (w547274 b)]
      · intro P _ hP
        have hn : ¬w267866.w694117 N (σ P) b := fun hs => hP (by rw [← (hiff _ _).mpr hs, hσ P])
        simp [ι, hn]
      · exact fun h => absurd hb h
    · rw [Finsupp.notMem_support_iff.mp hb, zero_mul]
      refine (Finset.sum_eq_zero fun P hP => ?_).symm
      have hn : ¬w267866.w694117 N (σ P) b := fun hs => hb (by rw [← (hiff _ _).mpr hs, hσ P]; exact hP)
      simp [ι, hn]
  obtain ⟨hs, hm⟩ := hI.v078602 hA ψ.support (fun P => ψ P • ι P)
    fun P _ => w652236 (hι P) (ψ P)
  refine ⟨heq ▸ hs, ?_⟩
  rw [heq, hm, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [hI.smul (ψ P) (ι P) (hι P), hI.place N (σ P), mul_one_div]

end w569157

theorem w064784 : w557501 := by
  intro c hR hU hO hM L Ω _ _ _ t hb N π hπ ψ
  exact w569157.w225216 (w728971 c w844262 hR hU L Ω t hb) (hM L Ω t hb) (hO L Ω t hb) N π hπ ψ

end w439130.w902588
