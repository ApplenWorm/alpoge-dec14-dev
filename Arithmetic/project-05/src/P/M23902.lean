module
public import P.M87487

@[expose] public section

noncomputable section

namespace w439130.w165611

variable {F : Type} [Field F]

private theorem w980987 {x y : Fin 2 → F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : v095923 x y = 0) : Projectivization.mk F x hx = Projectivization.mk F y hy := by
  unfold v095923 at h
  rw [Projectivization.mk_eq_mk_iff']
  by_cases h0 : y 0 = 0
  · have h1 : y 1 ≠ 0 := fun h1 => hy (funext fun i => by fin_cases i <;> simp [h0, h1])
    refine ⟨x 1 / y 1, funext fun i => ?_⟩
    fin_cases i
    · have : x 0 = 0 := by
        rw [h0, mul_zero, sub_eq_zero] at h
        exact (mul_eq_zero.mp h).resolve_right h1
      simp [h0, this]
    · simp [h1]
  · refine ⟨x 0 / y 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
      field_simp
      linear_combination h

private theorem w488251 {P Q : Projectivization F (Fin 2 → F)} (hPQ : P ≠ Q) :
    v095923 P.rep Q.rep ≠ 0 := fun h => hPQ <| by
  rw [← Projectivization.mk_rep P, ← Projectivization.mk_rep Q]
  exact w980987 _ _ h

theorem w777206 : w628264 := by
  intro w455764 w661898 w208364 F _ _ δ f hf
  have hlt : (2 : ℕ∞) < {P : Projectivization F (Fin 2 → F) | f.w504043 P.rep}.encard :=
    lt_of_not_ge hf
  obtain ⟨t, w082701, ht⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  obtain ⟨P, Q, R, hPQ, hPR, hQR, rfl⟩ := Set.encard_eq_three.mp ht
  have hP : f.w504043 P.rep := w082701 (by simp)
  have hQ : f.w504043 Q.rep := w082701 (by simp)
  have hR : f.w504043 R.rep := w082701 (by simp)
  obtain ⟨g₀, M₀, hg₀, w972213⟩ := w661898 F δ f P.rep Q.rep R.rep hP hQ hR
    (w488251 hPQ) (w488251 hPR) (w488251 hQR)
  set V : Set ℝ := {s | s ≤ g₀.size ∧ ∃ (g : w247009 F δ) (M : GL (Fin 2) F), f.v089376 g M ∧ g.w461013 ∧ g.size = s}
  have hV : V.Finite := (w455764 F δ g₀.size).subset fun s ⟨hs, g, _, _, _, hgs⟩ => ⟨hs, g, hgs⟩
  have w713276 : V.Nonempty := ⟨g₀.size, le_rfl, g₀, M₀, hg₀, w972213, rfl⟩
  obtain ⟨s, ⟨hs, g, M, hg, hgf, rfl⟩, w159613⟩ := Set.exists_min_image V id hV w713276
  refine ⟨g, M, hg, hgf, fun g' N hN w447323 => ?_⟩
  by_cases hle : g'.size ≤ g₀.size
  · exact w159613 _ ⟨hle, g', N * M, w208364 F δ f g g' M N hg hN, w447323, rfl⟩
  · exact hs.trans (le_of_not_ge hle)

end w439130.w165611
