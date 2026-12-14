import P.M04642
import P.M11191

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial w949381
open w357961.w560388 (w689164 w850890)

namespace w635607

theorem w010873 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → v608917 p} {q : w722469 p dep (w080701.w702044 p) N} (x₀ : w689164 (w667447 ι V)) (l : List (w689164 (w667447 ι V)))
    (h0 : q ∈ w938566 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ w938566 p dep N y w) : q ∈ w938566 p dep N y (w689164.v350108 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ w938566 p dep N y a ⊓ w938566 p dep N y (w689164.v350108 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w538545 : ∀ t : w534253 ι κ Unit s, w198376 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold w198376
  split <;> omega

theorem w265298 [Fintype ι] [Fintype κ] (i : Fin s) (y : w300491 p (w534253 ι κ Unit s) (w080701.w702044 p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    w548559.w265716 (w039200 (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) (m + 1) (w591434 κ i) y) (-1) m
      (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := w651624 (dep := w198376 ι κ Unit (m + 1) s) (K := w080701.w702044 p) (n := m + 1) (w591434 κ i)
    y (.inl l : w534253 ι κ Unit s) (show m < w198376 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := w651624 (dep := w198376 ι κ Unit (m + 1) s) (K := w080701.w702044 p) (n := m + 1) (w591434 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : w534253 ι κ Unit s)
    (show m < w198376 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [w647922.w306918, w647922.w216464, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - w198376 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - w198376 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : w835798 (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (w317477 p (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) (.inl l) -
          w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) y (.inl l)) -
        (w317477 p (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) (.inr (.inr (.inr (.inl (i, l))))) -
          w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [w835798, w660607, w300491.map, hy]
    abel
  rw [key]
  exact w647922.w772477 hm hc

theorem w637541 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (w067630 ι n s k + 1)) (l : ι) :
    w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [w197712, w300491.v254319, w704587, w198376]

end w635607

open w357961.w560388.w846893.w360855 (w333856 w014659) in
theorem w255623 : w635607 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N _ _ i C A w671894 w231127 _ hC hA hN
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
    have hB := w647922.w274507 (w635607.w538545 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (w647922.w145704 (p := p) i) (w780248 J hC)
    have hH := w647922.w267756 (w635607.w538545 (ι := ι) (κ := κ) (s := s))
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
    have hB := w647922.w274507 (w635607.w538545 (ι := ι) (κ := κ) (s := s)) le_rfl
      (w647922.w605559 (p := p) hi') (w780248 J hC)
    have hH := w647922.w267756 (w635607.w538545 (ι := ι) (κ := κ) (s := s))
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
      have hI := w647922.w098810 (w635607.w538545 (ι := ι) (κ := κ) (s := s))
        (w635607.w265298 (p := p) i _ (w635607.w637541 (m + 1) z ρ pl i g)) hJ'
      have := w270185 (w014659 _) hI (w402490 (κ := κ) (φ := Unit) p i (D p (w080701.w702044 p) J C) * A)
      convert this using 1
      ring
    refine ⟨w903384, ?_⟩
    unfold w915440
    refine w635607.w010873 _ _ (w167635 _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact w167635 g

end w439130.w906888.v285448
