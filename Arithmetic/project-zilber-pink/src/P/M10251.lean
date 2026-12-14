import P.M20876
set_option autoImplicit false

namespace w581521.v783488
open w810138.w468798 w228282.w468798
open Filter Topology Metric

private lemma w937812 {g : w207321} {m d e : Type} [Fintype m] [Fintype d] [Fintype e] {U : w369767 g m}
    {Q : w273579 d (m ⊕ e)} {w : d → ℂ} {q : v996760 g e} {γ : w467740 g} (hγ : γ ∈ U.Γ)
    (hq : w897359 U Q w q) : w897359 U Q w (w468274 γ q) := by
  obtain ⟨hh, w976298, heq⟩ := hq
  refine ⟨hh, (U.w050415 γ hγ q.1 w976298).1, ?_⟩
  simpa only [w468274, (U.w050415 γ hγ q.1 w976298).2] using heq

theorem w981589 : w181639 := by
  intro w649652 w191430 g m d _ _ U Q Z i w512847 w931850 w025614 hsurj
  obtain ⟨w579066, hw0⟩ := (w649652 d Q.h Q.ne).nonempty
  obtain ⟨r, hr, 𝓑, w941741, hball, w667559, hcov⟩ := w191430 g m d Empty U Q w579066 hw0
  have w367731 : ball w579066 (r / 2) ⊆ ball w579066 r := ball_subset_ball (half_le_self hr.le)
  have hcb : closedBall w579066 (r / 2) ⊆ ball w579066 r := closedBall_subset_ball (half_lt_self hr)
  set T : Set ((d → ℂ) × (m → ℂ)) := {p | p.2 ∈ Z ∧ p.2 ∘ i = p.1}
  have hT : IsClosed T := by
    refine (w512847.preimage continuous_snd).inter (isClosed_eq ?_ continuous_fst)
    exact continuous_pi fun k => (continuous_apply (i k)).comp continuous_snd
  have hcont : ∀ b : 𝓑, ContinuousOn (fun w => (w, U.x (b.1.1 w).1)) (closedBall w579066 (r / 2)) := by
    intro b
    have hb := w667559 b.1 b.2
    have h1 : ContinuousOn (fun w => U.x (b.1.1 w).1) (ball w579066 r) :=
      U.w464246.continuousOn.comp hb.1.continuousOn.fst fun w hw => (hb.2.2 w hw).1
    exact continuousOn_id.prodMk (h1.mono hcb)
  set A : 𝓑 → Set (d → ℂ) := fun b =>
    closedBall w579066 (r / 2) ∩ (fun w => (w, U.x (b.1.1 w).1)) ⁻¹' T
  have hA : ∀ b, IsClosed (A b) := fun b =>
    (hcont b).preimage_isClosed_of_isClosed isClosed_closedBall hT
  have w427365 : ∀ w ∈ ball w579066 (r / 2), ∃ b : 𝓑, w ∈ A b := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hsurj w (hball w (w367731 hw))
    obtain ⟨v, w573381, w483633⟩ := w931850 hz
    let q : v996760 g Empty := (v, fun e => e.elim)
    have hq : w897359 U Q w q := by
      refine ⟨hball w (w367731 hw), w573381, fun j => ?_⟩
      rcases j with j | e
      · have := w025614 z hz j
        rw [hzw, ← w483633] at this
        exact this
      · exact e.elim
    obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov w (w367731 hw) q hq
    have heq := ((w667559 b hb).2.2 w (w367731 hw)).2 _ hmem (w937812 hγ hq)
    have hx : U.x (b.1 w).1 = z := by
      rw [← heq]
      exact ((U.w050415 γ hγ v w573381).2).trans w483633
    refine ⟨⟨b, hb⟩, ball_subset_closedBall hw, ?_⟩
    show U.x (b.1 w).1 ∈ Z ∧ U.x (b.1 w).1 ∘ i = w
    rw [hx]
    exact ⟨hz, hzw⟩
  obtain ⟨w277002, -⟩ := w427365 w579066 (mem_ball_self (half_pos hr))
  have := w941741.to_subtype
  set f : 𝓑 → Set (d → ℂ) := fun b => A b ∪ (ball w579066 (r / 2))ᶜ
  have hf : ∀ b, IsClosed (f b) := fun b => (hA b).union isOpen_ball.isClosed_compl
  have hfU : ⋃ b, f b = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ball w579066 (r / 2)
    · obtain ⟨b, hb⟩ := w427365 w hw
      exact Set.mem_iUnion.2 ⟨b, Or.inl hb⟩
    · exact Set.mem_iUnion.2 ⟨w277002, Or.inr hw⟩
  obtain ⟨p, w386718, hpU⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty
    (ball w579066 (r / 2)) isOpen_ball ⟨w579066, mem_ball_self (half_pos hr)⟩
  obtain ⟨b, hpb⟩ := Set.mem_iUnion.1 hpU
  have hV : interior (f b) ∩ ball w579066 (r / 2) ∈ 𝓝 p :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨hpb, w386718⟩
  refine ⟨p, b.1.1, (w667559 b.1 b.2).1 p (w367731 w386718), Filter.mem_of_superset hV fun w hw => ?_⟩
  have w056385 : w ∈ A b := by
    rcases interior_subset hw.1 with h | h
    · exact h
    · exact absurd hw.2 h
  obtain ⟨w193155, w116273⟩ : U.x (b.1.1 w).1 ∈ Z ∧ U.x (b.1.1 w).1 ∘ i = w := w056385.2
  have hwr : w ∈ ball w579066 r := hcb w056385.1
  refine ⟨⟨hball w hwr, ((w667559 b.1 b.2).2.2 w hwr).1, fun j => ?_⟩, w193155, w116273⟩
  rcases j with j | e
  · have := w025614 _ w193155 j
    rw [w116273] at this
    exact this
  · exact e.elim

end w581521.v783488
