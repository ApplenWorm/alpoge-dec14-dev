import P.M04705
import P.M62585
import P.M26569

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179.Over
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w906888 w439130.w906888.v285448
open w357961.w560388 (w689164 w850890)

open w439130.w906888.v285448.w747698 in
theorem w725736 [v074912] : w747698 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A w231127 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (w534253 ι κ Unit s)) l, 0 ≤ w502878 T l := fun T l => by unfold w502878; split_ifs <;> norm_num
  rw [← w128578 (s := s) p ρ B, w845182 _ _ A (fun a => w864701 k s * N < v957260 p (w502878 (w041750 κ)) a)]
  set G := ev (w080701.w702044 p) (fun _ : κ => n) (w837546 κ n p) (monomial B 1) with hG
  set σ := ev (w080701.w702044 p) (w663352 κ n) (w217279 (n := n) s p ρ) with hσ
  set y := w197712 (s := s) (k := k) n z ρ pl with hy
  have w795580 : ∀ a ∈ G.support, v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a = v957260 p 1 B := fun a ha => by
    have e1 : v957260 p (1 : κ → ℝ) B = v957260 p (w502878 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [w502878]
    rw [e1, w862867 (p := p) (dep := w663352 κ n) (n := n) (fun _ => le_rfl) _ a,
      w862867 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, w519759 p B a ha]
  have w903384 : ∀ S : Finset (v174850 (w663352 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ w722469 p (w198376 ι κ Unit n s) (w080701.w702044 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := w256626 (s := s) p hn hk ρ hρ a
      rw [w795580 a (hS ha)] at h1
      have h2 := w294710 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact w516864.2 fun b hb => (w606670.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => w864701 k s * N < v957260 p (w502878 (w041750 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inl ()))
          (w502878 (w708541 (ι := ι) (φ := Unit) (s := s) κ)) (w864701 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, w290997]
    refine Submodule.sum_mem _ fun a ha => ?_
    have w158765 := (Finset.mem_filter.1 ha).2
    have h1 := w778643 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ w518310 p (w198376 ι κ Unit n s) (w080701.w702044 p)
        (w502878 (w708541 (ι := ι) (φ := Unit) (s := s) κ)) (w864701 k s * N) :=
      w230301.2 fun b hb => w158765.trans_le (w910113.1 h1 b hb)
    have h3 := w545178 h2 (w910113.2 fun b _ => w073840 (hω _) b : A ∈ w360719 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have w494155 : ∀ g : ι → Fin (w067630 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ w864701 k s * N < v957260 p (w502878 (w041750 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inr (.inr (i, g))))
          (w502878 (w591434 (ι := ι) (φ := Unit) κ i)) (2 * w864701 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨w350689, w158765⟩ := Finset.mem_filter.1 ha
    have hsplit : v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a =
        v957260 p (w502878 (w041750 κ)) a + v957260 p (w502878 (w233569 κ)) a := by
      rw [← w406083]; congr 1; funext w910061
      rcases w910061 with ⟨b, c⟩; cases b <;> simp [w502878, w041750, w233569]
    have hE : 2 * w864701 k s * N < v957260 p (w502878 (w233569 κ)) a := by
      have := w795580 a w350689; push Not at w158765; linarith
    have h1 := w113223 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ w084218 (w198376 ι κ Unit n s) (w080701.w702044 p) (y (.inr (.inr (i, g))))
        (w502878 (w591434 (ι := ι) (φ := Unit) κ i)) (2 * w864701 k s * N) :=
      Submodule.mem_comap.2 (w230301.2 fun b hb => hE.trans_le (w910113.1 h1 b hb))
    have h3 := w270185 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold w612697
  refine ⟨add_mem (w903384 _ (Finset.filter_subset _ _)) (w903384 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ w938566 p (w198376 ι κ Unit n s) N y (w915440 κ n i) ⊔ w938566 p (w198376 ι κ Unit n s) N y (w493302 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, w903384 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, w903384 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold w915440
  refine w010873 p _ N y _ _ (w494155 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact w494155 _

open w357961.w560388.w846893.w360855 (w333856 w014659) in
theorem w255623 [v074912] : w635607 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A w671894 w231127 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have w352566 : v602423 (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support,
        w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
          ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) := by
    rw [← w647922.w198601 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← w647922.w410994 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      v393700 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [w647922.w116994]
  have w795580 : ∀ J : v174850 (fun _ : ι => m + 1),
      w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
        ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        w271546 p _ _ 1 w671894 := by
    intro J
    have hB := w647922.w274507 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (w647922.w145704 (p := p) i) (w780248 J hC)
    have hH := w647922.w267756 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s))
      (w647922.w473249 (p := p) Finset.univ i) J 1
    rw [w647922.w116994, w357961.w560388.w846893.w360855.w263582] at hB
    rw [w357961.w560388.w846893.w360855.w263582] at hH
    exact w333856 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (w294710 hB hH)
  have hoff : ∀ J : v174850 (fun _ : ι => m + 1), v957260 p 1 J ≤ 2 * w864701 k s * N → ∀ i' : Fin s, i' < i →
      w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
        ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) ∈
        w271546 p _ _ (w502878 (w591434 κ i')) (2 * w864701 k s * N) := by
    intro J w513829 i' hi'
    have hB := w647922.w274507 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s)) le_rfl
      (w647922.w605559 (p := p) hi') (w780248 J hC)
    have hH := w647922.w267756 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s))
      (w647922.w473249 (p := p) (w591434 κ i') i) J 1
    rw [w647922.w116994] at hB
    exact w333856 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact w513829) (w294710 hB hH)
  refine ⟨(w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N),
    fun J w513829 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 w513829).2
    exact ⟨hJ', w795580 J, hoff J hJ'⟩
  ·
    have hsplit : v602423 (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A := by
      rw [w352566, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have w903384 : ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        w722469 p (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) N :=
      Submodule.sum_mem _ fun J _ => w516864.2 fun a ha => (w606670.1 (w294710 (w795580 J) hA) a ha).trans_lt hN
    have w167635 : ∀ g : ι → Fin (w067630 ι (m + 1) s k + 1),
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i) (monomial J 1) * A ∈
        w084218 (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) (w197712 (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (w502878 (w591434 κ i)) (2 * w864701 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J w513829 => ?_
      have hJ' : 2 * w864701 k s * N < v957260 p 1 J := not_le.1 (Finset.mem_filter.1 w513829).2
      have hI := w647922.w098810 (v285448.w635607.w538545 (ι := ι) (κ := κ) (s := s))
        (v285448.w635607.w265298 (p := p) i _ (v285448.w635607.w637541 (m + 1) z ρ pl i g)) hJ'
      have := w270185 (w014659 _) hI (w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) * A)
      convert this using 1
      ring
    refine ⟨w903384, ?_⟩
    unfold w915440
    refine v285448.w635607.w010873 _ _ (w167635 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w167635 _

end w439130.w949381.w391179.Over
