import P.M40050
import P.M54676

namespace w439130.w902588.v581810

open scoped Classical

theorem w436407 : w549980 := by
  intro w654577 w743629 w072722 w785338 w281353 w530770 w744003 w022064 L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB d D₀ ρ hd hf hρ
  obtain ⟨-, uniq, alg, -, -, -, -, -, -, mk⟩ := w072722 L Ω F t ht hg X b S M hM
  obtain ⟨D, hD, hdis⟩ := mk D₀
  obtain ⟨a, N, ha⟩ := w281353 L Ω F t ht hg X b S M hM d D hd hD
  obtain ⟨hp, -, hn⟩ := w785338 L Ω F t ht hg X b S M hM d a D N ha hf
  obtain ⟨σ, hσ⟩ := w743629 L _ S _ M.sp D _ N hD hp
  obtain ⟨i⟩ := S.pos
  obtain ⟨x, hx, -⟩ := hD.2.2 i
  refine ⟨a, D, N, 2 * σ, ha.lift, ⟨x, hx⟩, hdis, ha.w045661, fun n hn2 r q hq hon => ?_⟩
  have ex : ∀ x, ∃ e : ℕ → F, x ∈ D → v383891 X n x (w481399 M x) e ∧ (∀ j i, M.w393737 X n i (e j) ≤ 1) ∧
      w682837 S n (M.sp x) (w840902 M) fun j => M.w785338 X n (e j) := fun x => by
    by_cases hx : x ∈ D
    · obtain ⟨e, he⟩ := w530770 L Ω F t ht hg X b S M hM hB n hn2 x (hD.2.1 x hx)
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose e he using ex
  obtain ⟨τ, hτ⟩ := (w654577 Ω F X n).2 d a D _ N e r q ha.lift ha.w045661 (fun x hx => (he x hx).1) hq
  obtain ⟨l, hl, hs⟩ := w022064 L Ω F t ht hg X b S M hM d a D N ha hf n (by omega) e r q τ
    (fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩) hon (fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩) hτ
  have h2 := hσ n (by omega) _ r _ l (w744003 L Ω F t ht hg X b S M hM hB n hn2 r q hq hon)
    (fun x hx => (he x hx).2.2) hs
  refine ⟨τ, ⟨e, fun x hx => (he x hx).1, hτ⟩, ?_⟩
  have h3 : ∑ β ∈ S.v259673, ρ β = 2 * ∑ β ∈ S.v259673, w919816 S (w947302 M a) (w840902 M) β := by
    have : ∑ β ∈ S.v259673, w919816 S (w947302 M a) (w840902 M) (S.w224517 β) = ∑ β ∈ S.v259673, w919816 S (w947302 M a) (w840902 M) β := by
      have mem : ∀ β ∈ S.v259673, S.w224517 β ∈ S.v259673 := fun β hβ => by
        simp only [w753444.v259673, Set.Finite.mem_toFinset, Set.mem_setOf_eq, S.w460929] at hβ ⊢
        exact hβ.symm
      exact Finset.sum_nbij' S.w224517 S.w224517 mem mem (fun β _ => S.w460929 β) (fun β _ => S.w460929 β) fun _ _ => rfl
    rw [two_mul]
    nth_rewrite 2 [← this]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β hβ => ?_
    obtain ⟨c, hc, hc'⟩ := hρ β hβ
    exact uniq _ _ _ hc' (hn β hβ c hc)
  have h4 := (alg _ _ _ _ (alg _ _ _ _ hl hl).1 (alg _ _ _ _ hl hl).1).1
  convert h4 using 1
  · ring
  · rw [h3]
    linear_combination -2 * h2

end w439130.w902588.v581810
