module
public import P.M41209
public import P.M94312
public import P.M90020
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w471100 (hN : v276569.w785336) (hN2 : v276569.w338484)
    (hB : v276569.w551742) (w586463 : v276569.w441213) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : w045875 g c M) (hF : ∀ g' ≤ g, w096935 g' M) : ∃ T : w651927 g M, T.w882065 := by
  obtain ⟨hfin, w592256, hgr, -, w775088⟩ := hF g le_rfl
  have w062432 := w490353 hL hF
  obtain ⟨P⟩ := w811426 hN hfin hgr
  obtain ⟨σ₀, n₂, w645331, hn₂, h₀, h₂', hreg⟩ :=
    P.w583003 hN2 w062432 (w466598.w131303 hB hg hL hF P)
  exact P.w296009 w586463 hL.v585129 hL.w047387 hfin w592256 w775088 w062432 σ₀ n₂ w645331 hn₂ h₀ h₂' hreg

theorem w409032 (hN : v276569.w785336) (hN2 : v276569.w338484)
    (hB : v276569.w551742) (w586463 : v276569.w441213) {g M : ℕ} {c : ℝ} (hg : 2 ≤ g)
    (hL : w045875 g c M) (hF : ∀ g' ≤ g, w096935 g' M) : Nonempty (w651927 g M) :=
  let ⟨T, _⟩ := w471100 hN hN2 hB w586463 hg hL hF
  ⟨T⟩

theorem w309889 (hN : v276569.w785336) (hN2 : v276569.w338484)
    (hB : v276569.w551742) (w586463 : v276569.w441213) (hr : w005582) (hf : w577392) :
    w931620 := by
  intro g hg
  obtain ⟨c, M₁, hL⟩ := w254651 hr g
  choose M₂ hM₂ using hf
  refine ⟨max M₁ ((Finset.range (g + 1)).sup M₂), fun M hM hle h4 => ?_⟩
  refine w409032 hN hN2 hB w586463 hg (hL M (le_trans (le_max_left _ _) hle) hM h4)
    fun g' hg' => hM₂ g' M hM ?_ h4
  exact le_trans (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le hg'))) (le_trans (le_max_right _ _) hle)

end w439130.w611278
