import P.M73403
import P.M49170

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField MvPolynomial w387988.w430892 w827606
  w730248

namespace w099477

theorem w831019 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} (G : ω.w606158) (hΛ : ∀ b, ω.Λ b = ∅) : G.v415162 := by
  refine ⟨∅, fun L _ _ O _ n P x y _ hx _ _ => ?_⟩
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (x l)) Finset.univ_nonempty
  have hxb : x b ≠ 0 := by
    intro h0
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx.1
    have h1 := hb l (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1
    exact hl h1
  refine ⟨b, hΛ b, hxb, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, div_eq_mul_inv, map_mul, map_inv₀]
  calc O.valuation (x l) * (O.valuation (x b))⁻¹ ≤ O.valuation (x b) * (O.valuation (x b))⁻¹ :=
        mul_le_mul_left (hb l (Finset.mem_univ _)) _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero _).2 hxb)

theorem w075713 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) {Γ Γ₀ : Subgroup M}
    (h : ∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) :
    ∀ v ∈ Γ.toAddSubgroup.map f.toAddMonoidHom, ∃ n : ℕ, n ≠ 0 ∧ n • v ∈ Γ₀.toAddSubgroup.map f.toAddMonoidHom := by
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨n, hn, w398051⟩ := h (Additive.toMul Q) hQ
  refine ⟨n, hn, ⟨.ofMul (Additive.toMul Q ^ n), w398051, ?_⟩⟩
  change f (.ofMul (Additive.toMul Q ^ n)) = n • f Q
  rw [ofMul_pow, ofMul_toMul, map_nsmul]

end w099477

open w099477 in
theorem w618543 : w099477 := by
  intro w961102 w290048 cut presentation w222759 K _ A X hX Γ Γ₀ w603800 w157548
  obtain ⟨m, ⟨c⟩⟩ := w961102 K A
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (v915263 c)
  obtain ⟨n', σ, w845741, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := w398425 w290048 presentation c
  haveI : IsAlgClosure K v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := w222759 K r (Fin n) (Fin n') ρ hρ ω G span closed (w831019 G hΛ) v864631
    (fun i => map (algebraMap K v864631) (σ i)) (fun i => (w845741 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (w400705 f w603800)
    (w075713 f w157548)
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

namespace w167906

open w099477 in
theorem w618543 : w099477 := by
  intro ext embeds w858687 w961102 sat w222759 K _ G X hX Γ Γ₀ w603800 w157548
  obtain ⟨r, n, ρ, T, E, ψ, hρ, w003287, hψ⟩ := ext K G
  obtain ⟨r', n', ρ', T', φ, o, e, ω, h, w694965, hφ, h0, hΛ, w155384⟩ := embeds K r (Fin n) ρ hρ T w003287 G.t E
  obtain ⟨H, span, closed, hH⟩ := w858687 K r' (Fin n') ρ' w694965 T' o e h0 ω h hΛ w155384
  have w215269 : H.v415162 :=
    sat K r (Fin n) ρ hρ T w003287 G.t E r' (Fin n') ρ' w694965 T' φ hφ ω H hΛ hH
  let ψ' : ∀ (R : Type) [CommRing R] [Algebra K R],
      T'.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X) := fun R _ _ => (φ R).symm.trans (ψ R)
  have hψ' : ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T'.w300491 R),
      (ψ' S (T'.map f P)).toMul.left = w756521 (f : R →+* S) ≫ (ψ' R P).toMul.left := by
    intro R S _ _ _ _ f P
    obtain ⟨Q, rfl⟩ := (φ R).surjective P
    simp only [ψ', AddEquiv.trans_apply]
    rw [← hφ, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    exact hψ R S f Q
  obtain ⟨-, w469651⟩ := w961102 K G r' (Fin n') ρ' T' ψ' hψ'
  obtain ⟨eL, w842380⟩ := hH v864631
  let f : Additive G.v294081 ≃+ H.v294081 v864631 := (ψ' v864631).symm.trans eL
  obtain ⟨n'', σ, w845741, hσ⟩ := w469651 X hX
  have on : ∀ P : G.v294081, (f (.ofMul P)).w662836 (fun i => map (algebraMap K v864631) (σ i)) ↔
      Set.range P.left ⊆ X := by
    intro P
    have hQ := (w842380 ((ψ' v864631).symm (.ofMul P)) _).1
      ⟨(eL ((ψ' v864631).symm (.ofMul P))).1.rep_nonzero, (eL ((ψ' v864631).symm (.ofMul P))).1.mk_rep⟩
    have key := hσ _ _ hQ
    rw [AddEquiv.apply_symm_apply, toMul_ofMul] at key
    rw [key]
    simp only [f, AddEquiv.trans_apply, w473788.v294081.w662836, aeval_map_algebraMap]
  haveI : IsAlgClosure K v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  obtain ⟨s, hs⟩ := w222759 K r' (Fin n') (Fin n'') ρ' w694965 ω H span closed w215269 v864631
    (fun i => map (algebraMap K v864631) (σ i)) (fun i => (w845741 i).imp fun _ h => h.map _)
    (Γ.toAddSubgroup.map f.toAddMonoidHom) (Γ₀.toAddSubgroup.map f.toAddMonoidHom) (w400705 f w603800)
    (w075713 f w157548)
  classical
  refine ⟨s.image fun a => ((f.symm a.1).toMul, v576004 f a.2), fun P => ?_⟩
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

theorem w924668 : w315862 := by
  intro w222759 K _ G X hX
  letI : IsCommMonObj G.X := G.comm
  obtain ⟨s, hs⟩ := w222759 K G X hX (CommGroup.torsion G.v294081) ⊥
    ⟨∅, by rw [Finset.coe_empty, Subgroup.closure_empty]⟩ fun Q (hQ : IsOfFinOrder Q) =>
      ⟨orderOf Q, hQ.orderOf_pos.ne', by rw [pow_orderOf_eq_one]; exact Subgroup.one_mem _⟩
  exact ⟨s, hs⟩

end w167906
end w630365
