import P.M17190

noncomputable section

open Set Filter

namespace w439130.w705092.v262492
open w772194 (v506607)

private lemma w958239 {X : Type} {B : Fin 3 → X → ℝ} {α ψ κ : X → ℝ} {c : ℝ} (h₀ : B 0 = α) (h₁ : B 1 = ψ)
    (h₂ : B 2 = κ + c • α) (z : Fin 3 → ℝ) :
    ∑ i, z i • B i = (z 0 + c * z 2) • α + z 1 • ψ + z 2 • κ := by
  rw [Fin.sum_univ_three, h₀, h₁, h₂]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma w747281 {X ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → X → ℝ) (z : ι → ℝ) (i : ι)
    (t : ℝ) : ∑ j, (z + Pi.single i t : ι → ℝ) j • B j = ∑ j, z j • B j + t • B i := by
  simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]

theorem w188941 : w571622 := by
  intro l w118515 w772576 w966067 w718213 w895571 w498291 w346223 dual w114024 core w693347 limit n
    d X _ U y κ b w329077 hopen w651147 hind hcan ε hε
  have w660042 := w329077.1
  obtain ⟨c₁, hc₁⟩ := hcan.free
  have hfα : U.w026923 U.α := (l.w998366 _ X U w660042).2.2.2.2.2.2.1
  have w525059 : U.w026923 (v034202 y) := (w114024 _ _ X U y w660042 w651147).1
  have w123776 : ∀ φ, U.w026923 φ → U.w021741 φ := fun φ h => Submodule.subset_span h
  have w126816 : U.w021741 κ := by
    have h : κ = (κ + (c₁ : ℝ) • U.α) - (c₁ : ℝ) • U.α := by simp
    unfold w166840.w021741 at *
    rw [h]
    exact sub_mem (w123776 _ hc₁) (Submodule.smul_mem _ _ (w123776 _ hfα))
  have w606115 : ∀ a b c : ℝ, U.w021741 (a • U.α + b • v034202 y + c • κ) := by
    intro a b c
    have h1 := w123776 _ hfα
    have h2 := w123776 _ w525059
    unfold w166840.w021741 at *
    exact add_mem (add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)) (Submodule.smul_mem _ c w126816)
  have hF : ∀ a b c a' b' c' : ℝ, a = a' → b = b' → c = c' →
      a • U.α + b • v034202 y + c • κ = a' • U.α + b' • v034202 y + c' • κ := by
    rintro a b c _ _ _ rfl rfl rfl; rfl
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → X → ℝ, B = ![U.α, v034202 y, κ + (c₁ : ℝ) • U.α] := ⟨_, rfl⟩
  have hB₀ : B 0 = U.α := by simp [hB]
  have hB₁ : B 1 = v034202 y := by simp [hB]
  have hB₂ : B 2 = κ + (c₁ : ℝ) • U.α := by simp [hB]
  have w367834 : ∀ i, U.w026923 (B i) := by
    intro i
    fin_cases i
    · simpa [hB₀] using hfα
    · simpa [hB₁] using w525059
    · simpa [hB₂] using hc₁
  have hsum := w958239 hB₀ hB₁ hB₂
  have w939748 : ∀ z : Fin 3 → ℝ, U.w021741 (∑ i, z i • B i) := fun z => by rw [hsum]; exact w606115 _ _ _
  obtain ⟨v, w573381⟩ : ∃ v : (Fin 3 → ℝ) → ℝ, v = fun z => U.w907786 (∑ i, z i • B i) := ⟨_, rfl⟩
  have w257914 : LocallyLipschitz v := w573381 ▸ (w346223 n X (Fin 3) U B w329077 fun i => w123776 _ (w367834 i)).1
  have w201631 : ∀ z, 0 ≤ v z := fun z => by rw [w573381]; exact (w118515 n X U _ w329077 (w939748 z)).1
  have hhom : ∀ s > (0 : ℝ), ∀ z, v (s • z) = s ^ (n + 1) * v z := by
    intro s hs z
    have h : ∑ i, (s • z) i • B i = s • ∑ i, z i • B i := by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    simp only [w573381, h]
    exact (w118515 n X U _ w329077 (w939748 z)).2.1 s hs
  have w270241 : w736986 U y κ := by
    unfold w736986
    exact ⟨w329077, hopen, w651147, ⟨b, hind⟩, hcan⟩
  obtain ⟨c, hc⟩ := w693347 n d X U y κ w270241
  have hderiv : ∀ x, 0 < v x → DifferentiableAt ℝ v x →
      0 ≤ fderiv ℝ v x (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0]) := by
    intro x hx hdx
    refine limit n c v x ![-(c₁ : ℝ), 0, 1] ![0, 1 / 2, 0] (2 * n + 4) w257914.continuous hx hdx hhom ?_
    intro w ε' hε' hpos
    rw [w573381] at hpos
    obtain ⟨V', l', hl', w202207, w313358⟩ := w895571 n X U _ w329077 (w939748 _) hpos ε' hε'
    obtain ⟨w340883, w920957⟩ : ∃ w340883 : ℤ × ℤ × ℤ, w340883 = (w 0 + c₁ * w 2, w 1, w 2) := ⟨_, rfl⟩
    obtain ⟨w427383, hvc⟩ : ∃ w427383 : ℤ × ℤ × ℤ, w427383 = w340883 + ((c : ℤ), 0, 0) := ⟨_, rfl⟩
    have w895817 : ∀ u : ℤ × ℤ × ℤ,
        U.v248192 y κ u = (u.1 : ℝ) • U.α + (u.2.1 : ℝ) • v034202 y + (u.2.2 : ℝ) • κ := fun u => rfl
    have e₀ : ∑ i, ((fun i => (w i : ℝ)) - Pi.single 0 ε' : Fin 3 → ℝ) i • B i + ε' • U.α = U.v248192 y κ w340883 := by
      rw [hsum, w895817]; funext x; simp [w920957]; ring
    have w784294 : ∑ i, (fun i => (w i : ℝ)) i • B i = U.v248192 y κ w340883 := by
      rw [hsum, w895817]; funext x; simp [w920957]
    have w157939 : ∑ i, ((fun i => (w i : ℝ)) + Pi.single 0 (c : ℝ) : Fin 3 → ℝ) i • B i = U.v248192 y κ w427383 := by
      rw [hsum, w895817]
      refine hF _ _ _ _ _ _ ?_ ?_ ?_ <;> simp [hvc, w920957]
      ring
    rw [e₀] at w202207
    have w374150 : (0 : ℝ) < l' := by exact_mod_cast hl'
    obtain ⟨V, w977377, w694315⟩ := hc w340883 V' l' hl' w202207
    rw [← hvc] at w977377
    obtain ⟨⟨J, w513829⟩, -⟩ := id w977377
    have w121407 := (l.change _ X U V J w329077 w513829).2.2.1
    have hH := (w772576 n X V w513829.1).1
    have w811571 : U.w021741 ((c₁ : ℝ) • U.α) := by
      have := w123776 _ hfα
      unfold w166840.w021741 at *
      exact Submodule.smul_mem _ _ this
    have w777486 : (![-(c₁ : ℝ), 0, 1] ⬝ᵥ fun i => (n + 1 : ℝ) * V.w789529 (B i)) / (n + 1) = V.w789529 κ := by
      have w387345 := (hH U.α (w121407 _ (w123776 _ hfα))).2.1 c₁
      have w081924 := (hH κ (w121407 _ w126816)).2.2 _ (w121407 _ w811571)
      simp only [dotProduct, Fin.sum_univ_three, hB₀, hB₂, w081924, w387345]
      simp
      field_simp
      ring
    refine ⟨V.v957260, V'.v957260 / l' ^ (n + 1), (n + 1) * V'.w789529 U.α / l' ^ n,
      fun i => (n + 1 : ℝ) * V.w789529 (B i), ?_, fun t => ?_, w694315, fun i t => ?_, ?_⟩
    · rw [w573381, le_div_iff₀ (by positivity), mul_comm]
      exact w313358
    · refine (w718213 n X U V' (U.v248192 y κ w340883) U.α l' t w329077 (w606115 _ _ _) hfα w374150 w202207).trans_eq ?_
      rw [w573381]; dsimp only; rw [w747281, w784294, hB₀]
    · have h := w718213 n X U V (U.v248192 y κ w427383) (B i) 1 t w329077 (w606115 _ _ _) (w367834 i) one_pos
        (by rwa [one_smul])
      simp only [one_pow, div_one] at h
      refine h.trans_eq ?_
      rw [w573381]; dsimp only; rw [w747281, w157939]
    · intro M η hη
      obtain ⟨R, ha, hb', hcc⟩ := core n d M X U V y κ w427383 w270241 w977377 η hη
      refine ⟨R, fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
      · rw [w777486]; exact ha m hm
      · simpa only [hB₀] using hb' m hm
      · refine (hcc m hm).trans_eq ?_
        rw [w573381]; dsimp only; congr 2
        rw [hsum, w895817]
        refine Eq.trans (b := ((m : ℝ) * w427383.1) • U.α + ((m : ℝ) * w427383.2.1 - 1 / 2) • v034202 y +
          (1 + (m : ℝ) * w427383.2.2) • κ) ?_ (hF _ _ _ _ _ _ ?_ ?_ ?_)
        · funext x; simp; ring
        all_goals simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        all_goals simp [hvc, w920957]
        ring
  obtain ⟨w795580, w599618, -⟩ := w966067 n X U w329077
  have w519012 := w498291 (Fin 3) v _ w257914 w201631 hderiv (Pi.single 0 1)
  have hpos : ∀ t > (0 : ℝ), 0 < U.w907786 (U.α + t • (κ - v034202 y)) := by
    intro t ht
    have h := w519012 t ht.le
    have e₁ : v (Pi.single 0 1) = U.w907786 U.α := by
      rw [w573381]; dsimp only; rw [hsum]; congr 1; funext x; simp
    have e₂ : v (Pi.single 0 1 + t • (![-(c₁ : ℝ), 0, 1] - (2 : ℝ) • ![0, 1 / 2, 0])) =
        U.w907786 (U.α + t • (κ - v034202 y)) := by
      rw [w573381]; dsimp only; rw [hsum]; congr 1; funext x; simp; ring
    rw [e₁, e₂, w599618] at h
    exact lt_of_lt_of_le (by exact_mod_cast w795580) h
  have w959106 : U.w021741 (κ - v034202 y) := by
    convert w606115 0 (-1) 1 using 1
    funext x; simp; ring
  exact dual n X U (κ - v034202 y) w329077 w959106 (Or.inl hpos) ε hε

end w439130.w705092.v262492
