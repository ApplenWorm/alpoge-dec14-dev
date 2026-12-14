import P.M26123

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w303889
open w541206 w742786
open w772194 (v506607)

theorem w241722 (fl : w443776) (fn : v125222) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    (hA : w060579 A γ) (hk : 0 < k) (hφ : w371391 k φ.1) (hf : w371391 (k + 1) f.1) (hn : IsIntegrallyClosed A)
    {B : Type} {U : w166840 B 1} {u : B → w209440 k d} {T : w166840 (B × ℂ × ℂ) 2} {x : B} (hx : x ∈ U.Ω)
    (hu : v294300 (u x).1 φ f = 0) (hp : ∀ z, T.p z = ![U.p z.1 0, z.2.1])
    (w976298 : T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2})
    (hs : ∀ z ∈ T.Ω, ((u z.1).F z.2.1).Separable) : ∃ w : B × ℂ × ℂ → A →ₐ[ℂ] ℂ,
      (∀ z ∈ (w363010 U T Prod.fst x).Ω, w z φ = z.2.1 ∧ w z f = z.2.2) ∧
      ∀ t, MvPolynomial.eval t (w363010 U T Prod.fst x).Δ ≠ 0 →
        BijOn w ((w363010 U T Prod.fst x).v288850 t) (w715738 φ (t 0)) := by
  obtain ⟨-, v, -, -, w573381, -⟩ := fn A γ k d φ f (u x) hA hk hφ hf hu hn
  have hF := ((fl A γ k φ f hA hk hφ hf).2.2.2 d (u x) hu).2
  have hw : ∀ z ∈ (w363010 U T Prod.fst x).Ω, v z.2 φ = z.2.1 ∧ v z.2 f = z.2.2 := by
    rintro z ⟨hz, rfl⟩
    exact w573381 z.2 ⟨mem_univ _, hs z hz, (w976298.subset hz).2.2⟩
  have w423081 : ∀ t z, z ∈ (w363010 U T Prod.fst x).v288850 t ↔ z ∈ (w363010 U T Prod.fst x).Ω ∧ z.2.1 = t 0 := fun t z => by
    simp [w166840.v288850, w363010, hp, funext_iff, Fin.forall_fin_one]
  refine ⟨fun z => v z.2, hw, fun t ht => ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun w hw' => ?_⟩⟩
  · exact (hw z hz.1).1.trans ((w423081 t z).1 hz).2
  · refine Prod.ext (hz.1.2.trans hz'.1.2.symm) (Prod.ext ?_ ?_)
    · rw [((w423081 t z).1 hz).2, ((w423081 t z').1 hz').2]
    · rw [← (hw z hz.1).2, ← (hw z' hz'.1).2]
      exact congrArg (· f) h
  · have hmem : ∀ y, ((u x).F (t 0)).IsRoot y → (x, t 0, y) ∈ T.Ω := fun y hy =>
      w976298.superset ⟨hx, by rwa [hp, ← w996191 U T Prod.fst], hy⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root ((u x).F (t 0))
      (natDegree_pos_iff_degree_pos.1 (hk.trans_eq (hF (t 0)).2.1.symm)).ne'
    have hb := (hF (t 0)).2.2 (hs (x, t 0, y) (hmem y hy))
    have hz : (x, t 0, w f) ∈ (w363010 U T Prod.fst x).Ω :=
      ⟨hmem _ (by simpa using (mem_rootSet.1 (hb.mapsTo hw')).2), rfl⟩
    exact ⟨_, (w423081 t _).2 ⟨hz, rfl⟩, hb.injOn (hw _ hz).1 hw' (hw _ hz).2⟩

end w439130.w705092.w303889
