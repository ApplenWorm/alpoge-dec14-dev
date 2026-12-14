import P.M36065
import P.M49711

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w151482 : w752355 := by
  intro G K hS L Ω F _ _ _ _ _ _ t hB X b S M hM
  have hC := G.w482450
  have hV := hM.tow398337
  have hM' := K.fill L Ω F t hB X b S M hM
  have size : ∀ β c m, c ≠ 0 → M.w655218 b.1 β c m → m (M.par β) = b.1 c ∧
      (β ∈ S.v259673 → m (M.par (S.w224517 β)) = M.v (S.w224517 β).1 (M.par β) * (b.1 c)⁻¹) := by
    intro β c m hc hm
    have h1 := hm.1.w576592 hc 0
    rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at h1
    refine ⟨h1, fun hβ => ?_⟩
    obtain ⟨c0, -, -, hxy⟩ := (hM.par β).2.2 hβ
    rw [eq_mul_inv_iff_mul_eq₀ ((map_ne_zero _).mpr hc), ← h1, mul_comm, ← map_mul, hxy, hm.1.w214752,
      ← hV.ext (S.w224517 β).1, ← hxy, map_mul, (K.coord L Ω F t hB X b S M hM _).2.2.1, mul_one]
  have w305471 : ∀ β c m, c ≠ 0 → M.w698470 b.1 β c → M.w655218 b.1 β c m → ∀ a ∈ M.v129527 β,
      m (a - algebraMap Ω F (algebraMap L Ω (β.2.val (M.red β.1 a)))) < 1 := by
    intro β c m hc h hm a ha
    obtain ⟨s1, s2⟩ := size β c m hc hm
    have m1 := s1.trans_lt h.1
    have w066881 : m (M.par (S.w224517 β)) < 1 := by
      by_cases hβ : β ∈ S.v259673
      · rw [s2 hβ, mul_inv_lt_iff₀ (zero_le.trans_lt (h.2 hβ)), one_mul]
        exact h.2 hβ
      · rwa [S.w104225.mp hβ]
    obtain ⟨e, -, a', h1, a'', h2, he⟩ := (K.split L Ω F t hB X b S M hM β).2 a ha
    obtain ⟨x, hx⟩ := hM'.w571671 β
    have hx' := M.w506214.mpr hx
    have small : ∀ γ, M.Over x γ → ∀ f ∈ M.v129527 β, x.v494659 0 (M.par γ * f) ∧ b.1 (x.val (M.par γ * f)) < 1 := by
      intro γ hγ f hf
      have r := (hM.par γ).1.1 x hγ
      have f1 := b.1.map_add_le ((hM'.value β f hf).2 x hx).le (b.v179990 (β.2.val (M.red β.1 f)))
      rw [sub_add_cancel] at f1
      refine ⟨x.w058150 hC.w633397 r (hf.1 x hx), ?_⟩
      rw [x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 r (hf.1 x hx), map_mul]
      exact mul_lt_one_of_lt_of_le ((K.coord L Ω F t hB X b S M hM γ).1 x hγ).1.1 f1
    obtain ⟨p1, p2⟩ := small β hx a' h1
    obtain ⟨w087246, w105579⟩ := small _ hx' a'' h2
    have v := (hM'.value β a ha).2 x hx
    generalize algebraMap L Ω (β.2.val (M.red β.1 a)) = l at v ⊢
    have r := x.w133803 hC.w041664 e
    rw [he, x.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (hC.w252861 _ _ _ _ _ _ r p1) w087246,
      x.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 r p1,
      x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526] at v
    have w := b.1.map_sub_lt (b.1.map_sub_lt v p2) w105579
    rw [show a - algebraMap Ω F l = algebraMap Ω F (e - l) + M.par β * a' + M.par (S.w224517 β) * a'' by
      rw [he, map_sub]
      ring]
    refine m.map_add_lt (m.map_add_lt ?_ ?_) ?_
    · rw [hm.1.w214752]
      convert w using 2
      ring
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le m1 (hm.2 _ h1)
    · exact map_mul m _ _ ▸ mul_lt_one_of_lt_of_le w066881 (hm.2 _ h2)
  intro β c m hc h hm
  have sep : ∀ γ, γ ≠ β → γ ≠ S.w224517 β → ∃ a ∈ M.v129527 γ, m a < 1 ∧ γ.2.val (M.red γ.1 a) = 1 := fun γ h1 h2 => by
    obtain ⟨a, -, a2, a3, w560602⟩ := hS L Ω F t hB X b S M hM β γ ∅ h1 h2
    have := w305471 β c m hc h hm a (a2 β (by simp))
    rw [a3, map_zero, map_zero, sub_zero] at this
    exact ⟨a, a2 γ (by simp), this, w560602⟩
  refine ⟨w305471 β c m hc h hm, ?_, fun γ c' hc' h' hm' => ?_, fun hβ => ?_⟩
  · rintro i rfl
    have := hC.w807625 L (S.K i)
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := (Set.infinite_range_of_injective
      (sigma_mk_injective (β := fun i => w877358 L (S.K i)) (i := i))).exists_notMem_finset {β, S.w224517 β}
    obtain ⟨a, a1, a2, a3⟩ := sep ⟨i, P⟩ (fun h => hP (by simp [h])) fun h => hP (by simp [h])
    rw [(hV.w156057 _ _ a2.le).mpr a2, (P.v089108 hC (.inl rfl)).mpr (.inl rfl)] at a3
    exact zero_ne_one a3
  · by_contra hn
    obtain ⟨a, a1, a2, a3⟩ := sep γ (not_or.mp hn).1 (not_or.mp hn).2
    have := w305471 γ c' m hc' h' hm' a a1
    rw [a3, map_one, map_one] at this
    exact a2.ne (v619529.w737106 m this)
  · have x0 : M.par β ≠ 0 := fun h => hm.1.v915263 (by rw [h, zero_div])
    rw [(size β c m hc hm).2 hβ, w309752 ((map_ne_zero _).mpr x0) (inv_ne_zero ((map_ne_zero _).mpr hc)), w012748]
    rfl

end w439130.w902588.w281130
