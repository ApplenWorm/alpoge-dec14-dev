import P.M94213

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace w047994

theorem w905775 (h2 : v972529) (h12 : w997614) (w331580 : w410663) (a2 : v011509) (h4 : w347176) (t0 : w988198) (alg : w773193) (c1 : v739701)
    (tr : F.w975152) : w790561 := by
  intro g M ρ x' x u 𝔩 τ₀ B ⟨hM, w731930⟩ mk hn hx' w403806 hB
  have hX := w343154 𝔩 τ₀
  have hBs : B ⊆ w499241 g := fun τ' h => let ⟨_, _, _, m, _⟩ := hB τ' h; m.src
  obtain ⟨𝒯, l⟩ := w731930 M hM dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by positivity
  have w669257 := tr _ _ _ _ (tr _ _ _ _ (c1 g ρ x' x u M _ mk p0 dvd_rfl)).1
  have w752523 := (w669257.2 _ ((alg g M 𝒯 l).1 𝔩 τ₀ hn).1.1).2.1
  have w204339 : ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ w006465 g M, Y = v089970 γ.1 '' v460018 𝔩 τ₀ ∧ x ∈ Y},
      ∀ τ' ∈ B, ∃ τ ∈ Y, w202300 ρ u n τ' τ := by
    intro n w143865
    have hM' : 0 < M * n := Nat.mul_pos hM w143865
    obtain ⟨w942810, l'⟩ := w731930 (M * n) hM' (Dvd.intro n rfl)
    have p1 : 0 < 2 * (M * n) ^ 2 := by positivity
    have co := c1 g ρ x' x u (M * n) _ mk p1 dvd_rfl
    have w588463 := tr _ _ _ _ (tr _ _ _ _ co).1
    have cl : ∀ γ : w467740 g, v556251 (w500648 (M * n)) (w059429 (w006465 g (M * n)) (v089970 γ.1 '' v460018 𝔩 τ₀)) := fun γ => by
      obtain ⟨w431854, -, -, h⟩ := move h2 h12 γ 𝔩
      rw [(h τ₀ hn.1).2.2.1]
      exact ((alg g _ w942810 l').1 w431854 _ ((h τ₀ hn.1).1 hn)).1.1
    have fin : {Z | ∃ γ ∈ w006465 g M, Z = w059429 (w006465 g (M * n)) (v089970 γ.1 '' v460018 𝔩 τ₀)}.Finite :=
      (w896693 h2 _ (a2 g _ w942810 l').2.2.1 hX).subset fun Z ⟨γ, _, e⟩ => ⟨γ, e⟩
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hsub⟩ := w534039 hBs ⟨x', hx'⟩ (w403806 _ hM' (Dvd.intro n rfl))
      (fin.image (F.w373349 (flip (w202300 ρ u (2 * (M * n) ^ 2)))))
      (by rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩; exact (w588463.2 _ (cl γ)).1)
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, r⟩ := hB τ' hτ'
        obtain ⟨τ₂, r₂⟩ := co.left τ' (hBs hτ')
        have r₃ : w202300 ρ u (2 * M ^ 2) τ' τ₂ := w142210 mk p1 ⟨n ^ 2, by ring⟩ r₂
        obtain ⟨γ, hγ, y, hy, e⟩ := (w752523 τ₂ τ' r₃).2 ((w752523 τ τ' r).1 hτ)
        exact ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, τ₂, w828154 h2 _ _ ⟨y, hy, e.symm⟩, r₂⟩)
    obtain ⟨δ, hδ, y, hy, e⟩ := ((w588463.2 _ (cl γ)).2.1 x x' (w198953 mk _)).2 (hsub hx')
    have le := ((t0 g).2 M (M * n) hM' (Dvd.intro n rfl)).2
    refine ⟨_, ⟨δ * γ, Subgroup.mul_mem _ (le hδ) hγ, rfl, ?_⟩, fun τ' hτ' => ?_⟩
    · rw [w325085 h2 _ _ hX]; exact ⟨y, hy, e.symm⟩
    · obtain ⟨τ₂, h₂, w188269, m₂, c₂⟩ := hsub hτ'
      rw [← w471515 h2 hδ (w590365 h2 γ hX), ← w325085 h2 _ _ hX] at h₂
      obtain ⟨δ₂, hδ₂, τ, hτ, rfl⟩ := h₂
      obtain ⟨ε, e1, e2⟩ := w739925 h2 δ₂⁻¹ (w614713 l' (Subgroup.inv_mem _ hδ₂))
      have m₃ := w813195 h4 m₂ ε (Or.inl (w628060 (l'.2.1.mul_left 2) e1))
      rw [e2 _ m₂.tgt, w107979 h2 _ (w590365 h2 _ hX hτ)] at m₃
      obtain ⟨_, -, c₃⟩ : ∃ v, v = w188269 ∧ w217070 n (w188269 n) (u n) :=
        ⟨_, rfl, w944662 (m₂.w555095 n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)
          (w944662 (w628060 ⟨2 * M ^ 2 * n, by ring⟩ c₂) (w828437 (mk.w555095 n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)))⟩
      refine ⟨τ, hτ, _, m₃, ?_⟩
      have := w904567 (w628060 (N := n) ⟨2 * M, by ring⟩ e1) c₃
      rwa [one_mul] at this
  have fin : {Y | ∃ γ ∈ w006465 g M, Y = v089970 γ.1 '' v460018 𝔩 τ₀ ∧ x ∈ Y}.Finite :=
    ((w331580 g 𝔩 τ₀ hn).1 {x} (Set.singleton_subset_iff.2 mk.tgt) isCompact_singleton).subset
      fun Y ⟨γ, _, e, h⟩ => ⟨⟨γ, e⟩, x, h, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl, hx⟩, h⟩ := w913018 fin (fun Y n => ∀ τ' ∈ B, ∃ τ ∈ Y, w202300 ρ u n τ' τ)
    (fun Y n n' a b c τ' hτ' => let ⟨τ, d, e⟩ := c τ' hτ'; ⟨τ, d, w142210 mk a b e⟩) w204339
  exact ⟨γ, hγ, hx, h⟩

theorem w550517 (h2 : v972529) (w004267 : w973823) (w754179 : w814132) (w590779 : w078834) (a2 : v011509) (h4 : w347176) (alg : w773193) (c1 : v739701)
    (w905775 : w790561) (w383179 : w998768) (tr : F.w975152) : w930921 := by
  intro g M ρ y' y u₀ 𝔩 τ₀ w731930 w548667 mk ht
  have hX := w343154 𝔩 τ₀
  obtain ⟨𝒯, l⟩ := w731930.2 M w731930.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := w731930.1; positivity
  have co := c1 g ρ y' y u₀ M _ mk p0 dvd_rfl
  have w512847 := ((alg g M 𝒯 l).1 𝔩 τ₀ ht.1).1
  obtain ⟨w464435, w310518, -, w977970, -⟩ := (tr _ _ _ _ (tr _ _ _ _ co).1).2 _ w512847.1
  obtain ⟨B, h, w431854, w739831, hh, ⟨w, hw, hw0⟩, w511153, w403806, w983705, mono⟩ := w548667 _ (w977970 w512847)
  obtain ⟨f, hf, e⟩ := co.fwd h hh
  have st := (a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩ := hw
  have w001209 : f z ≠ 0 := fun h0 => hw0 ((e _ _ r).2 (by
    have : v089970 γ.1 z ∈ w059429 (w006465 g M) {τ ∈ w499241 g | f τ = 0} := ⟨γ, hγ, z, ⟨hX hz, h0⟩, rfl⟩
    rw [st _ (w632317 hf)] at this
    exact this.2))
  have w249014 : ContinuousOn f (w499241 g) := by
    obtain ⟨k, P, hP, -, rfl⟩ := hf
    exact ((a2 g M 𝒯 l).2.2.2.2.2.2.2 k P hP).w499379.continuousOn
  obtain ⟨O, hO, w228463⟩ := continuousOn_iff'.1 w249014 {0}ᶜ isOpen_compl_singleton
  have w958869 : ∀ τ ∈ w499241 g, (f τ ≠ 0 ↔ τ ∈ O) := fun τ hτ =>
    ⟨fun a => (w228463.subset ⟨a, hτ⟩).1, fun a => (w228463.symm.subset ⟨a, hτ⟩).1⟩
  obtain ⟨O', w494166, -, ⟨x, hx⟩, gen⟩ := w590779 g 𝔩 τ₀ O ht.1 hO ⟨z, (w958869 z (hX hz)).1 w001209, hz⟩
  have hg : v893965 (v460018 𝔩 τ₀) x := ⟨hx.2, gen x hx⟩
  obtain ⟨x'', r''⟩ := co.right x (hX hx.2)
  obtain ⟨ε, hε, x', hx', rfl⟩ := w511153 x'' ((w310518 x x'' r'').1 (w828154 h2 _ _ hx.2))
    fun h0 => (w958869 x (hX hx.2)).2 (w494166 hx.1) ((e _ _ r'').1 h0)
  obtain ⟨u₁, m₁, c₁⟩ := r''
  have hBs : B ⊆ w499241 g := w739831.trans (w877770 w464435)
  have m := w979675 h4 (hBs hx') ε (w965441 l hε) m₁
  obtain ⟨δ, -, hδ, w995028⟩ := w905775 g M ρ x' x _ 𝔩 τ₀ B w731930 m ht.1 hx' (fun M' _ _ => w403806 M') fun τ' hτ' => by
    have : v089970 ε.1 τ' ∈ w059429 (w006465 g M) _ := ⟨ε, hε, τ', w739831 hτ', rfl⟩
    rw [st _ w464435] at this
    obtain ⟨τ, hτ, w188269, m₂, c₂⟩ := this
    exact ⟨τ, hτ, _, w979675 h4 (hBs hτ') ε (w965441 l hε) m₂,
      w904567 (w944662 c₂ (w828437 c₁)) (w696348 _ _)⟩
  have w333905 : v089970 δ.1 '' v460018 𝔩 τ₀ = v460018 𝔩 τ₀ := by
    obtain ⟨t, ht', w368920⟩ := hδ
    have := w758089 h2 hX (hg.2 δ⁻¹ (by rw [← w368920, w107979 h2 _ (hX ht')]; exact ht'))
    rwa [inv_inv] at this
  have ex : v460018 𝔩 x = v460018 𝔩 τ₀ := ((w004267 g 𝔩 τ₀ ht.1).2.1 x hx.2).2.1
  refine ⟨w431854, x', x, _, (w983705 x' hx').1, hg, m, ?_, ?_⟩
  · exact w383179 g M 𝒯 ρ x' x _ 𝔩 w431854 B l m (((w754179 g 𝔩 τ₀).2 ht).1 x hx.2) (ex ▸ hg) hx' (by rw [ex, ← w333905]; exact w995028)
      (w983705 x' hx').1 mono
  · refine ((w977970 w512847).2.2 _ _ ((alg g M 𝒯 l).1 w431854 x' (w983705 x' hx').1.1).1.1 (w632317 hh) fun τ hτ => ?_).resolve_right
      fun hs => hw0 (hs ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩).2
    by_cases h0 : h τ = 0
    · exact Or.inr ⟨w877770 w464435 hτ, h0⟩
    · exact Or.inl (w253176 _ (w983705 x' hx').2 (w511153 τ hτ h0))

end w047994
end w810138
