module
public import P.M43572
public import P.M13215
public import P.M62998

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

theorem w648618 : w732225 := by
  intro p _ n d k t R F A E lam s M τ _ hd hF hA w348608 w552858 w605702 _ _ w588167 _ h0 h1 h2
  classical
  obtain ⟨Q, hQ, w556976⟩ := w795636 p n d t R F A E hF hA w552858
  obtain ⟨w015511, w717004⟩ := Submodule.mem_inf.1 hQ
  set Qh := ∑ a ∈ Q.support.filter (fun a => 1 ≤ v957260 p w763860 a), monomial a (Q.coeff a) with w261472
  set w536585 := ∑ a ∈ Q.support.filter (fun a => ¬ 1 ≤ v957260 p w763860 a), monomial a (Q.coeff a) with hQl
  have hsplit : Q = Qh + w536585 := by
    rw [w261472, hQl, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have w295639 : ∀ (ω : Option (Fin 3) → ℝ) (P : ℝ → Prop) (a : v174850 (fun _ : Option (Fin 3) => n))
      (c : w080701.w702044 p), P (v957260 p ω a) →
      ∀ b ∈ (monomial a c : v129527 (w080701.w702044 p) (fun _ : Option (Fin 3) => n)).support, P (v957260 p ω b) := by
    intro ω P a c h b hb
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h
  have w185222 : Qh ∈ w548977 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) (w501474 d) E := by
    rw [w261472]
    exact Submodule.sum_mem _ fun a ha =>
      w423200.2 (w295639 _ (· = E) a _ (w423200.1 w015511 a (Finset.mem_filter.1 ha).1))
  have w922449 : Qh ∈ w360719 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w763860 1 := by
    rw [w261472]
    exact Submodule.sum_mem _ fun a ha => w910113.2 (w295639 _ (1 ≤ ·) a _ (Finset.mem_filter.1 ha).2)
  have w065503 : w536585 ∈ w548977 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) (w501474 d) E := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      w423200.2 (w295639 _ (· = E) a _ (w423200.1 w015511 a (Finset.mem_filter.1 ha).1))
  have hlt : w536585 ∈ w360719 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w202801 t := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      w910113.2 (w295639 _ ((t : ℝ) ≤ ·) a _ (w910113.1 w717004 a (Finset.mem_filter.1 ha).1))
  have hlg : w536585 ∈ w240864 p (fun _ : Option (Fin 3) => n) (w080701.w702044 p) w763860 1 := by
    rw [hQl]
    exact Submodule.sum_mem _ fun a ha =>
      w516864.2 (w295639 _ (· < 1) a _ (not_le.1 (Finset.mem_filter.1 ha).2))
  have w800715 := w654091 p n d t R F w536585 E lam s M τ hd hF w605702 w588167 h0 h1 h2
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨w065503, hlt⟩, hlg⟩)
  have w539582 := w701706 p n d k R F Qh E hd hF w348608 (Submodule.mem_inf.2 ⟨w185222, w922449⟩)
  obtain ⟨w225285, w491648⟩ := Submodule.mem_inf.1 w800715
  obtain ⟨w239942, w667311⟩ := Submodule.mem_inf.1 w225285
  refine ⟨w498093 p n R F w536585, Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
    ⟨w606670.2 fun a ha => (w606670.1 w239942 a ha).trans w348608, w667311⟩, w491648⟩, ?_⟩
  have e : w859392 p n R A - w498093 p n R F w536585 = w498093 p n R F Qh := by
    rw [← w556976, hsplit, map_add]
    ring
  rw [e]
  exact w539582

end w439130.v447140
