import P.M55303

namespace w439130.w285463.v296206
open CategoryTheory AlgebraicGeometry Module Height

theorem w293194 : w867137 := by
  intro Γ move fib config Φ n N f w357546
  obtain ⟨c, hc⟩ := config Φ n N f w357546
  refine ⟨c * (n + 2), fun E _ _ φ x y H inj hx hy H0 ⟨E', L, _, _, _, _, _, e, z, G, w382967, top, pl, tr, ht, w715738⟩ α val => ?_⟩
  obtain ⟨gen, one, base, sp⟩ := fib _ E φ
  obtain ⟨w, hw⟩ := (Γ.words' E φ.C).2.2.2
  let Y : Fin (n + 1) → φ.C.v294081 := Fin.cons x y
  choose W mem small using fun j => w715738 (Y j) (Fin.range_cons x y ▸ Set.mem_range_self j)
  have pos : (0 : ℝ) < finrank E E' := Nat.cast_pos.2 finrank_pos
  choose a ha using fun j => show ∃ a, (z 0 ∉ W j ∨ (W j).valuation (z 0 - algebraMap E' L a) < 1) ∧
      logHeight₁ a ≤ finrank E E' * H from (small j).elim (fun h => ⟨0, .inl h, by simpa using mul_nonneg pos.le H0⟩)
    fun ⟨a, h, k⟩ => ⟨a, .inr h, k⟩
  have b (j) : ((Y j).1 ≫ φ.i) ≫ Φ.π = φ.t := (base _).2 ⟨_, rfl⟩
  have m (j g) : g ∈ (w (Y j)).1 ↔ g ∈ w461946 (Y j).v903378 := SetLike.ext_iff.1 (hw _) g
  have w240406 := move Φ n E _ φ.q (fun j => (w (Y j)).1) (fun j => (Y j).1 ≫ φ.i) ⟨(b 0).symm ▸ gen,
    fun j => (b j).trans (b 0).symm, one.comp (Fin.cons_injective_iff.2 ⟨fun ⟨j, k⟩ => hx (k ▸ hy j), inj⟩),
    fun j => (sp _ _).2 (hw _), hy⟩ E' L (algebraMap E E') e W (RingHom.ext w382967) top ⟨_, tr⟩ fun j => ⟨fun t => by
      obtain ⟨p, w097175, r⟩ := Algebra.IsIntegral.isIntegral (R := E) t
      let ψ : E →+* W j := ((algebraMap E' L).comp (algebraMap E E')).codRestrict _ fun s =>
        Set.mem_of_eq_of_mem (w382967 s).symm ((mem j _).2 ((m j _).1 ((w (Y j)).2.1 s)))
      obtain ⟨u, k⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := W j) (x := algebraMap E' L t) ⟨p.map ψ, w097175.map ψ, by
        rw [Polynomial.eval₂_map]
        exact (p.hom_eval₂ _ (algebraMap E' L) t).symm.trans (by rw [r, map_zero])⟩
      exact k ▸ u.2, SetLike.ext fun g => (mem j g).trans (m j g).symm⟩
  have key := hc E' L _ W _ z G a (algebraMap E E' α) w240406 ⟨pl, tr, fun j => (ha j).1⟩ trivial
    ((((Γ.w253152 _ E _).2.2 E' _).2 f _).2 ⟨α, val, rfl⟩)
  have up : logHeight₁ (algebraMap E E' α) = finrank E E' * logHeight₁ α := by
    rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← Γ.w446511]
    congr 1
    ext i
    fin_cases i <;> simp
  have s := Finset.sum_le_card_nsmul .univ _ _ fun j _ => (ha j).2
  rw [Finset.card_fin, nsmul_eq_mul] at s
  rw [up, ← finrank_mul_finrank ℚ E E'] at key
  have : (0 : ℝ) ≤ (n + 1) * (finrank ℚ E * finrank E E') := by positivity
  refine le_of_mul_le_mul_left (key.trans ?_) pos
  push_cast at s ⊢
  rw [mul_assoc (c : ℝ), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) c.cast_nonneg

end w439130.w285463.v296206
