import P.M39848
import P.M78817
import P.M79082
import P.M11191

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.v686540
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

private theorem w158929 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : w722469 p dep (w080701.w702044 p) N} (x₀ : w689164 (w667447 ι V)) (l : List (w689164 (w667447 ι V)))
    (h0 : q ∈ w465421 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ w465421 p dep N y w) : q ∈ w465421 p dep N y (w689164.v350108 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ w465421 p dep N y a ⊓ w465421 p dep N y (w689164.v350108 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

private theorem v468783 {ι κ φ : Type} {m s : ℕ} : ∀ t, w198376 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold w198376
  split <;> omega

open w230844 in
theorem w479726 : w129761 := by
  intro w514397 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A w231127 hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (w534253 ι κ φ s)) l, 0 ≤ w502878 T l := fun T l => by unfold w502878; split_ifs <;> norm_num
  have w245098 : ∀ v l, w491099 (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ w198376 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (w718215 hn l))
  rw [← w793786 p ρ B, w845182 _ _ A (fun a => w864701 k s * N < v957260 p (w502878 (w056195 κ)) a)]
  set G := ev (w080701.w702044 p) (fun _ : κ => n) (w772680 κ n p) (monomial B 1) with hG
  set σ := ev (w080701.w702044 p) (w017268 κ n) (w354935 (n := n) φ s p ρ) with hσ
  have w795580 : ∀ a ∈ G.support, v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a = v957260 p 1 B := fun a ha => by
    have e1 : v957260 p (1 : κ → ℝ) B = v957260 p (w502878 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [w502878]
    rw [e1, w896069 (p := p) (dep := w017268 κ n) (n := n) (fun _ => le_rfl) _ a,
      w896069 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, w190310 p B a ha]
  have w903384 : ∀ S : Finset (v174850 (w017268 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ w722469 p (w198376 ι κ φ n s) (w080701.w702044 p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := w295526 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [w795580 a (hS ha)] at h1
      have h2 := w294710 (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact w516864.2 fun b hb => (w606670.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => w864701 k s * N < v957260 p (w502878 (w056195 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      w084218 (w198376 ι κ φ n s) (w080701.w702044 p) (w664217 p (w080701.w702044 p) (y' (.inl ())))
        (w502878 (w708541 (ι := ι) (φ := φ) (s := s) κ)) (w864701 k s * N) := by
    refine w514397 p (w198376 ι κ φ n s) (w491099 (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (w864701 k s * N)
      (fun l _ => w245098 _ l) subset_rfl ?_
    have h0 : w664217 p (w080701.w702044 p) (w491099 (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [w664217, w491099]
    rw [h0, w290997]
    refine Submodule.sum_mem _ fun a ha => ?_
    have w158765 := (Finset.mem_filter.1 ha).2
    have h1 := w370188 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ w518310 p (w198376 ι κ φ n s) (w080701.w702044 p)
        (w502878 (w708541 (ι := ι) (φ := φ) (s := s) κ)) (w864701 k s * N) :=
      w230301.2 fun b hb => w158765.trans_le (w910113.1 h1 b hb)
    have h3 := w545178 h2 (w910113.2 fun b _ => w073840 (hω _) b : A ∈ w360719 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have w494155 : ∀ g : ι → Fin (w067630 ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ w864701 k s * N < v957260 p (w502878 (w056195 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        w084218 (w198376 ι κ φ n s) (w080701.w702044 p) (w664217 p (w080701.w702044 p) (y' (.inr (.inr (i, g)))))
          (w502878 (w591434 (ι := ι) (φ := φ) κ i)) (2 * w864701 k s * N) := by
    intro g
    refine w514397 p (w198376 ι κ φ n s) (w491099 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * w864701 k s * N) (fun l _ => w245098 _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨w350689, w158765⟩ := Finset.mem_filter.1 ha
    have hsplit : v957260 p (w502878 (Finset.univ : Finset (Bool × κ))) a =
        v957260 p (w502878 (w056195 κ)) a + v957260 p (w502878 (w056248 κ)) a := by
      rw [← w662983]; congr 1; funext w910061
      rcases w910061 with ⟨b, c⟩; cases b <;> simp [w502878, w056195, w056248]
    have hE : 2 * w864701 k s * N < v957260 p (w502878 (w056248 κ)) a := by
      have := w795580 a w350689; push_neg at w158765; linarith
    have h1 := w881296 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ w084218 (w198376 ι κ φ n s) (w080701.w702044 p)
        (w664217 p (w080701.w702044 p) (w491099 (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (w502878 (w591434 (ι := ι) (φ := φ) κ i)) (2 * w864701 k s * N) :=
      Submodule.mem_comap.2 (w230301.2 fun b hb => hE.trans_le (w910113.1 h1 b hb))
    have h3 := w270185 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold w509259
  refine ⟨add_mem (w903384 _ (Finset.filter_subset _ _)) (w903384 _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ w465421 p (w198376 ι κ φ n s) N y' (w915440 κ n i) ⊔ w465421 p (w198376 ι κ φ n s) N y' (w493302 κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, w903384 _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, w903384 _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold w915440
  refine w989888 p _ N y' _ _ (w494155 _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact w494155 g

section
open w576900
open w877358

theorem w798603 : w366746 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ w905775 w383179 _ z ρ u p _ N y' hu hy i f gg E A w231127 _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have w602365 : ∀ v l, w491099 (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ w198376 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold w198376; split <;> omega))
  have w116464 := (w039961 ι κ φ (m + 1) s k (fun _ => 0) u p w905775 (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : w534253 ι κ φ s → ℤ => w743630 (p := p) (m := m) (T := w591434 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [w591434]) y (u i f)
  generalize v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) (w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at w116464 iU ⊢
  have h0 : 0 < w198376 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have w517820 := fun y => w128763 (p := p) (K := w080701.w702044 p) y _ h0
  have w442854 := fun ω j => w382667 (p := p) (K := w080701.w702044 p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at w442854
  generalize (X (w057773 _ h0) : v129527 (w080701.w702044 p) (w198376 ι κ φ (m + 1) s)) = π at w517820 w442854
  have w155840 : π ∈ w271546 p _ _ 1 k := by
    have := w270500.w123060 (w442854 1 1)
    rw [pow_one] at this
    exact w288042 (by simpa using hk) this
  refine w423702.1 ?_
  have w094317 : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [w443535, w094317, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have w618255 : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have w903384 : π ^ j * (U - π) ^ (E - j) * A ∈ w722469 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) N :=
    w270500.w521463 (w294710 (w294710 (w539713 w155840 j) (w539713 (Submodule.sub_mem _ w116464 w155840) _)) hA) (by
      rw [Nat.cast_sub w618255]
      linarith)
  by_cases hj' : (gg + w864701 k s) * N < j
  · refine Submodule.mem_sup_right (w423702.2 ⟨w903384, h1f p _ _ _ _ _ _ (fun l _ => w602365 (.inl ()) l) subset_rfl ?_⟩)
    have e : w664217 p (w080701.w702044 p) (w491099 (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, w290997, mul_assoc]
    refine w270500.w451970 (w270500.w014659 _)
      (w270500.w778541 (w270500.w215250 (w442854 _ j)) ?_) _
    rwa [w502878, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : w534253 ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ w084218 (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (w664217 p (w080701.w702044 p) y)
          (w502878 (w591434 κ i)) (2 * w864701 k s * N) := fun y e => by
      have h1 := w270500.w215250 (w442854 (w502878 (w591434 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, w502878, if_pos (by simp [w591434])] at h1
      refine w260367 (w270500.w014659 _) ?_ ?_ _ _
      · rw [map_sub, w517820, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub w618255]
        linarith
    have w623496 : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ w617383 p (w198376 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (w591434 κ i) (2 * w864701 k s))) := fun g =>
      w423702.2 ⟨w903384, h1f p _ _ _ _ _ _ (fun l _ => w602365 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [w491099]))⟩
    refine Submodule.mem_sup_left (w206870 (w623496 _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w623496 g

end

open w357961.w560388.w846893.w360855 (w333856 w014659) in
theorem w538717 : w988078 := by
  intro w807248 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A w671894 w231127 _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have w352566 : v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support,
        w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
          ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← w647922.w198601 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← w647922.w410994 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      v393700 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [w647922.w116994]
  have w795580 : ∀ J : v174850 (fun _ : ι => m + 1),
      w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
        ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        w271546 p _ _ 1 w671894 := by
    intro J
    have hB := w647922.w274507 (v468783 (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (w647922.w145704 (p := p) i) (w780248 J hC)
    have hH := w647922.w267756 (v468783 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (w647922.w473249 (p := p) Finset.univ i) J 1
    rw [w647922.w116994, w357961.w560388.w846893.w360855.w263582] at hB
    rw [w357961.w560388.w846893.w360855.w263582] at hH
    exact w333856 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (w294710 hB hH)
  have hoff : ∀ J : v174850 (fun _ : ι => m + 1), v957260 p 1 J ≤ 2 * w864701 k s * N → ∀ i' : Fin s, i' < i →
      w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
        ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        w271546 p _ _ (w502878 (w591434 κ i')) (2 * w864701 k s * N) := by
    intro J w513829 i' hi'
    have hB := w647922.w274507 (v468783 (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (w647922.w605559 (p := p) hi') (w780248 J hC)
    have hH := w647922.w267756 (v468783 (ι := ι) (κ := κ) (φ := φ) (s := s))
      (w647922.w473249 (p := p) (w591434 κ i') i) J 1
    rw [w647922.w116994] at hB
    exact w333856 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact w513829)
      (w294710 hB hH)
  refine ⟨(w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N),
    fun J w513829 => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 w513829).2
    exact ⟨hJ', w795580 J, hoff J hJ'⟩
  ·
    have hsplit : v602423 (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [w352566, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support (fun J => v957260 p 1 J ≤ 2 * w864701 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have w903384 : ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        w722469 p (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) N :=
      Submodule.sum_mem _ fun J _ => w516864.2 fun a ha => (w606670.1 (w294710 (w795580 J) hA) a ha).trans_lt hN
    have w167635 : ∀ g : ι → Fin (w067630 ι (m + 1) s k + 1),
        ∑ J ∈ (w073250 p (fun _ : ι => m + 1) (w080701.w702044 p) C).support.filter
            (fun J => ¬ v957260 p 1 J ≤ 2 * w864701 k s * N),
          w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) *
            ev (w080701.w702044 p) (fun _ : ι => m + 1) (w835798 (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        w084218 (w198376 ι κ φ (m + 1) s) (w080701.w702044 p) (w664217 p _ (y' (.inr (.inr (i, g))))) (w502878 (w591434 κ i))
          (2 * w864701 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : w491099 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            w491099 (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [w491099]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J w513829 => ?_
      have hJ' : 2 * w864701 k s * N < v957260 p 1 J := not_le.1 (Finset.mem_filter.1 w513829).2
      have hI := w647922.w098810 (v468783 (ι := ι) (κ := κ) (φ := φ) (s := s))
        (w647922.w265298 (p := p) i _ hy) hJ'
      have := w270185 (w014659 _) hI (w402490 (κ := κ) (φ := φ) p i (D p (w080701.w702044 p) J C) * A)
      convert this using 1
      ring
    refine ⟨w903384, ?_⟩
    unfold w915440
    refine w158929 _ _ (w167635 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w167635 g

end w439130.w949381.v686540
