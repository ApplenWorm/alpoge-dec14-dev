module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

open MvPolynomial

namespace w876398

theorem w992229 (z : ℚ × ℚ) : w284285 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) z = z.swap := by
  simp [w284285, ev, renameEquiv_apply, Prod.swap]

theorem small (w911481 : w558872) (hG : w597018) (hCS : w931429) (w799368 : w375132) (w045178 : w790625)
    (hSE : w180748) (hQF : w595080) {f : w260135} {lam μ : ℚ} {a : ℝ} (htop : v256876 f lam μ)
    (w605702 : 0 < lam) (w585435 : lam ≤ 1) (ha : 0 < a) (hk : 1 ≤ v490912 f lam μ a)
    (hirr : lam = 1 → Irrational a) (hnum : ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r)) :
    w518530 (w447486 lam a) (w731249 f) ∨ v820467 f ∨ (w089941 f ∧ v490912 f lam μ a = 1) := by
  rcases w911481 f lam μ a htop w605702 w585435 ha hk hnum with
    h | ⟨rfl, rfl, h2⟩ | ⟨rfl, hμ, w795580⟩ | ⟨rfl, hμ, w053627, w795580⟩ | ⟨rfl, h1, ht⟩
  · exact Or.inl (hG f lam μ a htop w605702 w585435 ha hk h)
  · exact Or.inl (hCS f a htop ha h2)
  · have hi := hirr rfl
    generalize hm : v490912 f 1 μ a = k at *
    subst hμ
    exact Or.inl (w799368 f k a htop ha hi w795580 hk hm)
  · have hi := hirr rfl
    generalize hm : v490912 f 1 μ a = k at *
    subst hμ
    rcases w045178 f k a htop w795580 w053627 hm with h | ⟨b, hb⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl (hSE f k a b hi w795580 w053627 hb)
  · exact Or.inr (Or.inr ⟨hQF f lam htop w605702 ht, h1⟩)

theorem w150650 {lam : ℚ} {a : ℝ} (w605702 : 0 < lam) (ha : 0 < a)
    (hden : ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r)) :
    ¬ ((1 / lam).num = 1 ∧ ∃ r : ℚ, (a ^ (-(1 / lam : ℝ))) ^ (1 / lam).den = r) := by
  rintro ⟨h1, r, hr⟩
  have hpos : 0 < lam.num := Rat.num_pos.2 w605702
  have hd : lam.den = 1 := by
    rw [one_div, Rat.num_inv, Int.sign_eq_one_of_pos hpos, one_mul] at h1
    exact_mod_cast h1
  have hcast : ((1 / lam).den : ℝ) = lam := by
    simp only [one_div, Rat.den_inv, hpos.ne', ↓reduceIte]
    rw [Rat.cast_def, hd, Nat.cast_one, div_one, Nat.cast_natAbs, Int.cast_abs,
      abs_of_pos (by exact_mod_cast hpos)]
  have w885669 : (lam : ℝ) ≠ 0 := by exact_mod_cast w605702.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le, hcast,
    show -(1 / (lam : ℝ)) * lam = -1 by field_simp, Real.rpow_neg_one] at hr
  exact hden ⟨hd, r⁻¹, by rw [Rat.cast_inv, ← hr, inv_inv]⟩

theorem w601057 (w862524 : w415724) (hT : v652689) (hST : w286944) {f : w260135} {lam : ℚ} {a : ℝ}
    {P : Prop} (w605702 : 0 < lam) (ha : 0 < a)
    (h : w518530 (w447486 (1 / lam) (a ^ (-(1 / lam : ℝ)))) (w731249 (rename (Equiv.swap 0 1) f)) ∨
      v820467 (rename (Equiv.swap 0 1) f) ∨ (w089941 (rename (Equiv.swap 0 1) f) ∧ P)) :
    w518530 (w447486 lam a) (w731249 f) ∨ v820467 f ∨ (w089941 f ∧ P) := by
  have w936621 : renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1) f = rename (Equiv.swap 0 1) f :=
    renameEquiv_apply _ _ _
  have h0 : w284285 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1)) 0 = 0 := by
    rw [w992229]; rfl
  rcases h with ⟨κ, c, hκ, hc, hS⟩ | h | ⟨h, hP⟩
  · obtain ⟨w568087, c₀, w546330, hc₀, hsub⟩ := hST lam a κ c w605702 ha hκ
    refine Or.inl ⟨w568087, c₀, w546330, hc₀, ?_⟩
    have hsurj : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, w284285 (renameEquiv ℚ (Equiv.swap (0 : Fin 2) 1))
        ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) :=
      fun z => ⟨z.swap, by rw [w992229]; rfl⟩
    have w217862 := (hT _ f (w447486 (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c) h0).2.2.2.2.2.2 hsurj
      (by rwa [w936621])
    refine (w862524 f).1 (w447486 lam a w568087 c₀) _ ?_ w217862
    intro z hz
    exact ⟨z.swap, hsub hz, by rw [w992229, Prod.swap_swap]⟩
  · exact Or.inr (Or.inl ((hT _ f Set.univ h0).2.2.2.1 (by rwa [w936621])))
  · exact Or.inr (Or.inr ⟨(hT _ f Set.univ h0).2.2.2.2.1 (by rwa [w936621]), hP⟩)

end w876398

theorem w131146 : w303275 := by
  intro w862524 hT hSM hST w911481 hG hCS w799368 w045178 hSE hQF f lam μ a htop w605702 ha hk hden hnum
  rcases le_or_gt lam 1 with hle | hgt
  · refine w876398.small w911481 hG hCS w799368 w045178 hSE hQF htop w605702 hle ha hk ?_ hnum
    rintro rfl ⟨r, rfl⟩
    exact hden ⟨Rat.den_one, r, rfl⟩
  · obtain ⟨w578022, hm⟩ := hSM f lam μ a htop w605702 ha
    have hlt : 1 / lam < 1 := by rw [div_lt_one w605702]; exact hgt
    refine w876398.w601057 w862524 hT hST w605702 ha ?_
    rw [← hm]
    refine w876398.small w911481 hG hCS w799368 w045178 hSE hQF w578022 (by positivity) hlt.le
      (Real.rpow_pos_of_pos ha _) (hm ▸ hk) (fun h => absurd h hlt.ne)
      (w876398.w150650 w605702 ha hden)

end w439130.v648205.w626428
