import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w910355 : w685686 := by
  intro hA hM hSt w344452 hR hP w577635 hQ hT w924505 hD w817546 L Ω F _ _ _ _ _ _ t hb hg C w619423 b r q c hq
  have w250711 := hA.mean L Ω t hb
  obtain ⟨S, M, hm, w357076, hk⟩ := hSt L Ω F t hb hg C b
  obtain ⟨N₀, h0⟩ := hQ L Ω F t hb hg C b S M hm w357076 hk
  have hc : ∀ β : S.w931005, ∃ x : Ω, β ∈ S.v259673 → M.par β * M.par (S.w224517 β) = algebraMap Ω F x := fun β => by
    by_cases h : β ∈ S.v259673
    · obtain ⟨x, -, -, hx⟩ := (hm.par β).2.2 h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using hc
  obtain ⟨N', hle, hmem, -⟩ := w250711.level N₀ (univ.image c ∪ S.v259673.image x)
  have hq' : w200138 C b M N' := fun γ h1 h2 => h0 γ h1 fun a ha => h2 a (hle ha)
  obtain ⟨e, u, ζ, γ, ht⟩ := (hT L Ω t hb C.N N' b).1
  obtain ⟨G, w418967, hlen⟩ := w924505 L Ω F t hb hg C b S M hm w357076 hk γ ht.w727026
  obtain ⟨⟨lam, D, hch⟩, w926297⟩ := hD L Ω F t hb hg C b S M hm w357076 hk N' e u ζ γ G hq' ht w418967 hlen fun β hβ =>
    ⟨x β, hmem _ (mem_union_right _ (mem_image_of_mem _ hβ)), hx β hβ⟩
  obtain ⟨e1, e2⟩ := w817546 L Ω F t hb hg C b S M hm w357076 hk N' e u ζ γ G r q c ht (by simpa using w418967 1)
    (hR L S G e ζ lam D).1 hq fun j => hmem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu := (w250711.w405995 C.N b).1
  have hδ := (w344452 L Ω F t hb hg C).2.1 b S M hm w357076
  have hl : ∀ β ∈ S.v259673, 0 ≤ M.v725453 β := fun β hβ =>
    ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1.le
  have w522544 : 0 ≤ delta L C.X b.1 := hδ ▸ div_nonneg (sum_nonneg hl) zero_le_two
  have w495259 := (hP L S G e ζ lam D).1
  refine ⟨fun p hp => ⟨S, M, hm, w357076, .inl ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_, by simpa using hp⟩⟩, w522544,
    ?_, fun w373821 => ?_⟩
  · simpa using (w357076.1 i).1
  · rw [← e1, ← e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right w495259 hu.le
  have w795580 : ∑ i, S.d i = 2 * w236986 Ω F - 2 := hM.degree L Ω F t hb C.X b S M hm.pre
  obtain ⟨w844735, h2⟩ := w577635 L S G e ζ lam D (by rw [w795580]; omega) (by
    by_contra h
    push Not at h
    exact w373821 (w926297 h.1 h.2))
  rw [← e1]
  refine ⟨fun p hp => ⟨S, M, hm, w357076, ?_⟩, ?_⟩
  · rcases w844735 with ⟨τ, h1, h3, h4⟩ | ⟨β, hβ, h1, h3, h4⟩
    · refine .inl ⟨τ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [sum_mul] at h5
      rw [sum_congr rfl fun β hβ => show (2 * τ β - τ β ^ 2) * M.v113546 β / 2 =
        (2 * τ β - τ β ^ 2) * w282760 S e lam β / 2 * b.v791575 C.N by rw [hch β hβ]; ring]
      linarith
    · refine .inr ⟨β, hβ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [hch β hβ]
      linarith
  · have w671926 : 0 ≤ G.A e ζ := by
      unfold v298013.A v662275
      positivity
    rcases h2 with h | ⟨β, hβ, h⟩
    · have := mul_le_mul_of_nonneg_right h hu.le
      linarith
    · have hn := (mem_filter.1 hβ).1
      have hf := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 w357076 β hn).2 hβ).2).1
      have h1 := single_le_sum hl hn
      have h3 := single_le_sum hl hf
      have h4 := mul_le_mul_of_nonneg_right h hu.le
      have h5 := mul_nonneg w671926 hu.le
      rw [← hch β hβ, w289150.v113546] at h4
      rw [hδ, w289150.v333875]
      linarith

end w439130.w902588.w526801
