import P.M78132
import P.M48107

namespace w439130.v240138
open CategoryTheory AlgebraicGeometry w285463 w890006

namespace w313940

theorem w589352 {F : Type} [Field F] [CharZero F] (M : w667230 F) (y : M.X) (q : ℚ) : (q : F) ∈ M.v129527 y := by
  obtain ⟨h1, h2, -⟩ := w781790 ℚ M.X M.b ⊤ trivial
  exact ⟨_, (h2 _).1 (h1 q) y trivial, eq_ratCast (M.ι.comp (v996365 M.b)) q⟩

theorem w709178 {F F' : Type} [Field F] [Field F'] (i : F →+* F') {M : w667230 F} {M' : w667230 F'}
    (π : M'.X ⟶ M.X) {y : M'.X}
    (h : ∀ a, w890006.v807956 M' y (π.stalkMap y a) = i (w890006.v807956 M (π y) a)) {W : ValuationSubring F'}
    (hW : v441415 M' W y) : v441415 M (W.comap i) (π y) := by
  refine ⟨fun x hx => ?_, fun x hx h1 => ?_⟩ <;> obtain ⟨a, rfl⟩ := (w228450 M).1 hx
  · exact hW.1 ((w228450 M').2 ⟨_, h a⟩)
  · have h2 := w739344 W i h1
    obtain ⟨a', ha'⟩ := (w228450 M').1 (hW.2 _ ((w228450 M').2 ⟨_, h a⟩) h2)
    have h0 : i (w890006.v807956 M (π y) a) ≠ 0 := fun e => by simp [e] at h2
    have hu : IsUnit (π.stalkMap y a) := .of_mul_eq_one a' (w842528 M' y (by
      rw [map_mul, ha', h, mul_inv_cancel₀ h0, map_one]))
    obtain ⟨u, hu⟩ := (isUnit_of_map_unit (π.stalkMap y).hom a hu).exists_right_inv
    refine (w228450 M).2 ⟨u, eq_inv_of_mul_eq_one_right ?_⟩
    rw [← map_mul, hu, map_one]

end w313940
open w313940

theorem w585245 (h : w719406) : w580007 := by
  intro K L _ _ _ _ _ _ m Q d k A
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨j₀, w095346, -⟩ := A.cover ⊤ fun _ => trivial
  obtain ⟨T, V, hV, -⟩ := (h.projective K).1 _ A.ρ (Function.ne_iff.2 ⟨j₀, (A.ne j₀ w095346).1⟩)
  obtain ⟨X, U, hU, -⟩ := (h.projective L).1 _ (v724479 A) (Function.ne_iff.2 ⟨_, w979042 A w095346 false⟩)
  replace hV := fun j hj => hV j (A.ne j hj).1
  replace hU : ∀ j ∈ A.J, ∀ b, X.w449565 (U (j, ⟨j, .inr b⟩)) ((A.Δ j).ring (v449027 A.ρ j) b) := fun j hj b =>
    w792647 A hj b ▸ hU _ (w979042 A hj b)
  choose W hW using w766138 X
  have w511153 (y : X.X) : ∃ j ∈ A.J, ∃ b, (A.Δ j).ring (v449027 A.ρ j) b ≤ (W y).toSubring := by
    obtain ⟨j, hj, le⟩ := A.cover ((W y).comap (algebraMap K L)) fun q => by
      rw [ValuationSubring.mem_comap, map_ratCast]
      exact (hW y).1 (w589352 X y q)
    exact ⟨j, hj, w624591 (A.good j hj) _ le⟩
  obtain ⟨π, hπ, compat⟩ := ((h.projective K).2 T).2 L (algebraMap K L) X fun y => by
    obtain ⟨j, hj, b, le⟩ := w511153 y
    refine ⟨_, _, hV j hj, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ((hU j hj b).2.2.2 y).1 ((hW y).v509008 (hU j hj b) le) (w394308 ha)
  have dom (y : X.X) := w709178 (algebraMap K L) π (compat y) (hW y)
  refine ⟨⟨X, T, π, V, fun j b => U (j, ⟨j, .inr b⟩), fun j hj => ⟨hV j hj, hU j hj, ?_⟩, fun t => ?_, compat,
    fun y => ?_⟩⟩
  · have back (b) : U (j, ⟨j, .inr b⟩) ≤ π ⁻¹ᵁ V j := fun y hy =>
      (dom y).v509008 (hV j hj) fun a ha => (hW y).1 (((hU j hj b).2.2.2 y).1 hy (w394308 ha))
    refine le_antisymm (fun y hy => ?_) (sup_le (back _) (back _))
    obtain ⟨b, le⟩ := w624591 (A.good j hj) (W y) fun a ha => (dom y).1 (((hV j hj).2.2.2 _).1 hy ha)
    have := (hW y).v509008 (hU j hj b) le
    cases b
    · exact .inl this
    · exact .inr this
  · obtain ⟨W', hW'⟩ := w766138 T t
    obtain ⟨j, hj, le⟩ := A.cover W' fun q => hW'.1 (w589352 T t q)
    exact ⟨j, hj, hW'.v509008 (hV j hj) le⟩
  · obtain ⟨j, hj, b, le⟩ := w511153 y
    obtain ⟨c, hc, le'⟩ := w188066 (A.good j hj) _ le
    obtain ⟨O, hO, w494166⟩ := ((h.projective L).2 X).1 _ _ (hU j hj b) _ (w575270 (A.good j hj) hc)
      ((A.good j hj).w667821 b c hc).2.1.ne
    rw [w644009 (A.good j hj) hc] at w494166
    exact ⟨j, hj, b, c, hc, O, (hW y).v509008 w494166 le', hO, w494166⟩

end w439130.v240138
