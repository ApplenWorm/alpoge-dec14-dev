import P.M74193
import P.M49170

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial w387988.w430892
  w630365.w827606 w630365.w730248

theorem w859475 : w730248 := by
  intro w667729 w222759 K _ G X hX Γ hΓ
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, -, -, w469651⟩ := w667729 K G
  obtain ⟨n', σ, w845741, hσ⟩ := w469651 X hX
  haveI : IsAlgClosure K v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := w222759 K r (Fin n) (Fin n') ρ hρ ω H span closed trivial v864631
    (fun i => map (algebraMap K v864631) (σ i)) (fun i => (w845741 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map e.toAddMonoidHom) (w400705 e hΓ)
  classical
  refine ⟨s.image fun a => ((e.symm a.1).toMul, v576004 e a.2), fun P => ?_⟩
  have on : (e (.ofMul P)).w662836 (fun i => map (algebraMap K v864631) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [hσ P]
    simp only [w473788.v294081.w662836, aeval_map_algebraMap]
  have mem : e (.ofMul P) ∈ Γ.toAddSubgroup.map e.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (w849241 e a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (w849241 e a P).1 h⟩

end w630365.w167906
