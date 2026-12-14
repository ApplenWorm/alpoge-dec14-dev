import P.M64661

noncomputable section
namespace w439130.v240138
open w563048.V Polynomial w285463 CategoryTheory AlgebraicGeometry KaehlerDifferential w163538

theorem w033454 (h : w238957) : w521400 := by
  intro K L _ _ _ _ _ _ m Q d k A S _ pos
  let w : w289150 K L m → L := fun c => d c.φ / c.val (derivative c.G)
  have good : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).w961102 b, c.w767388 (v449027 A.ρ j) Q ∧ d c.φ ≠ 0 ∧ w c ≠ 0 ∧
      ∀ y, c.ring (v449027 A.ρ j) ≤ S.X.v129527 y → w518640 (c.ring (v449027 A.ρ j)) (S.X.v129527 y) := fun j hj b c hc => by
    obtain ⟨e, g, -, i, u⟩ := (A.good j hj).w667821 b c hc
    have n : d c.φ ≠ 0 := fun z => u.1 (by simp [w289150.v222264, z, pos.ne'])
    refine ⟨g, n, div_ne_zero n (h.w005433 K L m Q _ c g).2.1, fun y le => ?_⟩
    have le' : (A.Δ j).ring (v449027 A.ρ j) b ≤ c.ring (v449027 A.ρ j) :=
      w199476.2 ⟨fun _ => w394308, Set.range_subset_iff.2 i⟩
    have hU := (S.w667821 j hj).2.1 b
    exact (w444391 hU ((hU.2.2.2 y).2 (le'.trans le))).mono le' le
  have cmp : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).w961102 b, ∀ j' ∈ A.J, ∀ b', ∀ c' ∈ (A.Δ j').w961102 b', ∀ y,
      c.ring (v449027 A.ρ j) ≤ S.X.v129527 y → c'.ring (v449027 A.ρ j') ≤ S.X.v129527 y → w883243 (S.X.v129527 y) (w c / w c') :=
    fun j hj b c hc j' hj' b' c' hc' y le le' => by
      obtain ⟨g, n, z, l⟩ := good j hj b c hc
      obtain ⟨g', n', z', l'⟩ := good j' hj' b' c' hc'
      exact ⟨div_ne_zero z z', v746408 h.w005433 h.w837537 g g' (l y le) (l' y le') d n',
        inv_div (w c) (w c') ▸ v746408 h.w005433 h.w837537 g' g (l' y le') (l y le) d n⟩
  choose j hj b c hc O mem le w667821 using S.w189907
  have on : ∀ y, ∀ z ∈ O y, (c y).ring (v449027 A.ρ (j y)) ≤ S.X.v129527 z := fun y z => ((w667821 y).2.2.2 z).1
  obtain ⟨f, -, w160708⟩ := on (genericPoint _) _ (mem _) (w551681 (.inl rfl))
  have ne : d (S.X.ι f) ≠ 0 := w160708 ▸ (good _ (hj _) _ _ (hc _)).2.1
  have ex : ∀ y, ∃ e, w290935 S.π (O y) (e • D _ _ f) ∧
      w883243 ((c y).ring (v449027 A.ρ (j y))) (d (S.X.ι f) * S.X.ι e / w (c y)) := fun y => by
    obtain ⟨g, n, -⟩ := good _ (hj y) _ _ (hc y)
    obtain ⟨⟨δ, h₁, h₂, u⟩, -⟩ := h.w837537 K L m Q _ _ g
    have u' := u ⟨_, w551681 (.inl rfl)⟩ rfl
    obtain ⟨hV, -, sup⟩ := S.w667821 _ (hj y)
    obtain ⟨e, e₁, e₂⟩ := w308758 S hV (w667821 y) ((le y).trans (by rw [sup]; cases b y <;> simp)) h₁ h₂ _
      (div_ne_zero_iff.1 u'.1).1 f ne
    refine ⟨e, e₁, ?_⟩
    convert w457840 u' using 1
    rw [e₂]
    simp only [w]
    field_simp
  choose e nodal unit using ex
  have mat : S.v005351 (d (S.X.ι f)) e w := fun j' hj' b' c' hc' y le' => by
    convert v231634 (w505663 (unit y) (on y y (mem y)))
      (cmp _ (hj y) _ _ (hc y) j' hj' b' c' hc' y (on y y (mem y)) le') using 1
    rw [div_mul_div_cancel₀ (good _ (hj y) _ _ (hc y)).2.2.1]
  refine ⟨D _ _ f, e, d (S.X.ι f), fun z => ne ?_, fun y => ⟨O y, e y, mem y, nodal y, fun z hz => ?_⟩, mat⟩
  · obtain ⟨l, l₁, l₂⟩ := v768555 S
    rw [← l₂, z, ← zero_smul S.X.X.functionField (0 : Ω[S.X.X.functionField⁄Base S.π]), l₁, map_zero, zero_mul]
  · rw [← w626910, map_div₀]
    convert v231634 (w505663 (unit y) (on y z hz)) (w457840 (mat _ (hj y) _ _ (hc y) z (on y z hz))) using 1
    have := (good _ (hj y) _ _ (hc y)).2.2.1
    field_simp

end w439130.v240138
