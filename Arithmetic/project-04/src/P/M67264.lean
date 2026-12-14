module

public import P.M21101
public import P.M54047
public import P.M98092
public import P.M13146

@[expose] public section

namespace w387988

open scoped LinearAlgebra.Projectivization

theorem w092948 (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ¬ p ∣ Nat.card G) :
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
  classical
  have hcard : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G =
      Nat.card (G.map (w989251 p)) := by
    rw [← w008434, Subgroup.relIndex_ker]
  have w441061 (g : GL (Fin 2) (ZMod p)) :
      w989251 p g = 1 ↔ g ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
    rw [← w008434, MonoidHom.mem_ker]
  have w472461 (g) (hg : g ∈ G) : ¬ p ∣ orderOf g := fun hd ↦
    hG (hd.trans (Subgroup.orderOf_dvd_natCard G hg))
  have h2 : ∀ h : G.map (w989251 p), h ≠ 1 →
      {x : ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2) | h • x = x}.ncard = 2 := by
    rintro ⟨h, hmem⟩ w713276
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    exact w999353 (fun hc ↦ w713276 (Subtype.ext ((w441061 g).2 hc))) (w472461 g hg)
  rcases w146015 h2 with
    h1 | ⟨x, y, hxy, hfix, ⟨h, hmem⟩, w713276, hx, hy⟩ | ⟨hmem, h5⟩
  · refine Or.inl ⟨!![1, 0; 0, -1], by simp [Matrix.trace_fin_two], by simp [Matrix.det_fin_two],
      fun g hg ↦ Or.inl ?_⟩
    have : Subsingleton (G.map (w989251 p)) := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
      ((w441061 g).mp (congrArg Subtype.val
        (Subsingleton.elim (⟨_, Subgroup.mem_map_of_mem _ hg⟩ : G.map (w989251 p)) 1)))
    rw [← hc]
    exact Matrix.scalar_commute c (fun _ ↦ Commute.all _ _) _
  · obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hmem
    refine Or.inl ⟨2 • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) -
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) (ZMod p)) • 1, ?_,
      w504939 (fun hc ↦ w713276 (Subtype.ext ((w441061 g).2 hc)))
        (w472461 g hg),
      fun g' hg' ↦ w133402 hxy hx hy
        (hfix ⟨_, Subgroup.mem_map_of_mem _ hg'⟩)⟩
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp only [nsmul_eq_mul, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
    ring
  · refine Or.inr ⟨hcard ▸ hmem, fun g hg ↦ ?_⟩
    obtain ⟨e, he, w462571⟩ := h5 ⟨_, Subgroup.mem_map_of_mem _ hg⟩
    exact ⟨e, he, (w441061 _).mp (by rw [map_pow]; exact congrArg Subtype.val w462571)⟩

end w387988
