import P.M15162

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial w387988.w430892 w827606

namespace w730248

theorem w849241 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (a : N × AddSubgroup N)
    (P : M) : (f.symm a.1).toMul⁻¹ * P ∈ v576004 f a.2 ↔ f (.ofMul P) - a.1 ∈ a.2 := by
  rw [w901920, ofMul_mul, ofMul_inv, ofMul_toMul, map_add, map_neg, f.apply_symm_apply, neg_add_eq_sub]

theorem w400705 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ : Subgroup M} (hΓ : Γ.FG) :
    (Γ.toAddSubgroup.map f.toAddMonoidHom).FG := by
  obtain ⟨S, hS⟩ := (Subgroup.fg_iff_add_fg Γ).1 hΓ
  classical
  exact ⟨S.image f, by rw [Finset.coe_image, ← hS, AddMonoidHom.map_closure]; rfl⟩

end w730248

open w730248 in
theorem w859475 : w730248 := by
  intro w961102 w290048 cut presentation projective K _ A X hX Γ hΓ
  obtain ⟨m, ⟨c⟩⟩ := w961102 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (v915263 c)
  obtain ⟨n', σ, w845741, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := w398425 w290048 presentation c
  haveI : IsAlgClosure K v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := projective K r (Fin n) (Fin n') ρ hρ ω G span closed hΛ v864631
    (fun i => map (algebraMap K v864631) (σ i)) (fun i => (w845741 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (w400705 f hΓ)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, v576004 f a.2), fun P => ?_⟩
  have on : (f (.ofMul P)).w662836 (fun i => map (algebraMap K v864631) (σ i)) ↔ Set.range P.left ⊆ X := by
    rw [← w660725 hf hσ P]
    simp only [w473788.v294081.w662836, aeval_map_algebraMap]
  have mem : f (.ofMul P) ∈ Γ.toAddSubgroup.map f.toAddMonoidHom ↔ P ∈ Γ := by
    rw [AddSubgroup.mem_map_equiv, AddEquiv.symm_apply_apply]
    rfl
  rw [← mem, ← on, hs]
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨_, Finset.mem_image_of_mem _ ha, (w849241 f a P).2 h⟩
  · rintro ⟨_, hb, h⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, ha, (w849241 f a P).1 h⟩

end w630365
