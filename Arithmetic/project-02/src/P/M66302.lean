module
public import P.M46962

public section

namespace w439130.w250134.w453766

open NumberField Module

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

namespace w613020

private lemma v345639 (N : w613020 K E) (w : InfinitePlace K) : N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private lemma v575726 (N : w613020 K E) (w : InfinitePlace K) (s : E) :
    N.toFun w (-s) = N.toFun w s := by
  have h := N.smul w (-1) s
  rwa [neg_one_smul, ← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one,
    one_mul] at h

private lemma w873317 (N : w613020 K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s (-s)
  rw [add_neg_cancel, v345639, v575726] at h
  linarith

end w613020

open w613020

private noncomputable def w667014 (N : w613020 K E) (f : E) (w : InfinitePlace K)
    (x : E ⧸ Submodule.span K {f}) : ℝ :=
  sInf (N.toFun w '' {s | (Submodule.span K {f}).mkQ s = x})

variable (N : w613020 K E) (f : E) (w : InfinitePlace K)

private lemma w036528 (x : E ⧸ Submodule.span K {f}) :
    (N.toFun w '' {s | (Submodule.span K {f}).mkQ s = x}).Nonempty := by
  obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ x
  exact ⟨_, s, hs, rfl⟩

private lemma w046486 {x : E ⧸ Submodule.span K {f}} {s : E}
    (hs : (Submodule.span K {f}).mkQ s = x) : w667014 N f w x ≤ N.toFun w s :=
  csInf_le ⟨0, by rintro _ ⟨t, -, rfl⟩; exact w873317 N w t⟩ ⟨s, hs, rfl⟩

private lemma w439371 {x : E ⧸ Submodule.span K {f}} {y c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, (Submodule.span K {f}).mkQ s = x → y ≤ c * N.toFun w s) :
    y ≤ c * w667014 N f w x := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨s, hs⟩ := Submodule.mkQ_surjective _ x
    simpa using h s hs
  · rw [← div_le_iff₀' hc]
    refine le_csInf (w036528 N f w x) ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [div_le_iff₀' hc]
    exact h s hs

private lemma w014451 {x : E ⧸ Submodule.span K {f}} {y : ℝ}
    (h : ∀ s, (Submodule.span K {f}).mkQ s = x → y ≤ N.toFun w s) :
    y ≤ w667014 N f w x := by
  simpa using w439371 N f w zero_le_one (c := 1) (by simpa using h)

private lemma w791699 (a : K) (x : E ⧸ Submodule.span K {f}) :
    w667014 N f w (a • x) ≤ w a * w667014 N f w x :=
  w439371 N f w (apply_nonneg w a) fun s hs => by
    rw [← N.smul]
    exact w046486 N f w (by rw [map_smul, hs])

private noncomputable def w896653 : w613020 K (E ⧸ Submodule.span K {f}) where
  toFun := w667014 N f
  add_le w x y := by
    rw [← sub_le_iff_le_add]
    refine w014451 N f w fun s hs => ?_
    rw [sub_le_comm]
    refine w014451 N f w fun t ht => ?_
    rw [sub_le_iff_le_add']
    exact (w046486 N f w (by rw [map_add, hs, ht])).trans (N.add_le w s t)
  smul w a x := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [zero_smul, map_zero, zero_mul]
      exact le_antisymm ((w046486 N f w (map_zero _)).trans_eq (v345639 N w))
        (w014451 N f w fun s _ => w873317 N w s)
    refine le_antisymm (w791699 N f w a x) ?_
    have h := w791699 N f w a⁻¹ (a • x)
    rwa [inv_smul_smul₀ ha, map_inv₀, le_inv_mul_iff₀ (w.pos_iff.mpr ha)] at h
  bounded g w := by
    obtain ⟨B, hB⟩ := N.bounded (g ∘ₗ (Submodule.span K {f}).mkQ) w
    refine ⟨max B 0, fun x => w439371 N f w (le_max_right _ _) ?_⟩
    rintro s rfl
    exact (hB s).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (w873317 N w s))

theorem w058039 : w766209 := by
  intro K _ _ E _ _ N f
  refine ⟨w896653 N f, fun w s => w046486 N f w rfl, fun w s => ?_⟩
  change ∃ t : K, _ ≤ 2 * w667014 N f w _
  rcases (w014451 N f w fun t _ => w873317 N w t).eq_or_lt with h | h
  · have hs : s ∈ Submodule.span K {f} := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
      by_contra hx
      obtain ⟨g, hg⟩ : ∃ g : Module.Dual K (E ⧸ Submodule.span K {f}),
          g ((Submodule.span K {f}).mkQ s) ≠ 0 := by
        by_contra! H
        exact hx ((Module.forall_dual_apply_eq_zero_iff K _).mp H)
      obtain ⟨C, hC⟩ := (w896653 N f).bounded g w
      have hle : w (g ((Submodule.span K {f}).mkQ s)) ≤ C * w667014 N f w _ := hC _
      rw [← h, mul_zero] at hle
      exact (w.pos_iff.mpr hg).not_ge hle
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hs
    refine ⟨t, ?_⟩
    rw [sub_self, v345639, ← h, mul_zero]
  · obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (w036528 N f w _) (by linarith : w667014 N f w
        ((Submodule.span K {f}).mkQ s) < 2 * w667014 N f w _)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq _).mp hs₀.symm)
    exact ⟨t, by rw [ht, sub_sub_cancel]; exact hlt.le⟩

end w439130.w250134.w453766
