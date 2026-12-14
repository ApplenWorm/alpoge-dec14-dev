module
public import P.M04861
public import P.M54019
public import P.M63108
public import P.M70351
public import P.M45221

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial

namespace w328444
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {σ : ι' → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

theorem w975677 [CharZero k] (w421624 : w883088) (hρ : v178736 ρ)
    (hσ : v178736 σ) (G : ω.w606158) (hω : ω.v862333) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E]
    {z : Fin (r + 1) → E} {P : G.v294081 E} (hP : P.v753664 z) (hs : (v243971 ω σ).w733592 z) :
    ∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 σ := by
  classical
  obtain ⟨o, K, _, _, ξ, hΛ, w884877, w938824, hadj, w339470, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hξ : ω.w402805 o ξ :=
    ⟨hΛ, w938824, fun i => by simpa [aeval_map_algebraMap] using w339470 (Sum.inl i)⟩
  obtain ⟨Ξ, w943557⟩ : ∃ Ξ : G.v294081 K, Ξ.v753664 ξ :=
    w473788.v294081.w345183 (ω := ω) hρ hξ.2.2 ⟨o, hΛ, by rw [w938824]; exact one_ne_zero⟩
  have hsub := w421624 k r ι ρ hρ ω G hω E K o ξ Ξ hξ w943557 hadj (w838961 hω hξ hadj hpos hrank)
  have hP1 : P.v753664 fun l => z l / z o := by
    convert hP.smul (inv_ne_zero w884877) using 1
    funext l
    simp [div_eq_inv_mul]
  have w220305 : Ξ.w440010 E P :=
    (w473788.v294081.w486827 w943557 hP1 w938824 (div_self w884877)).2 fun q hq => hspec q hq
  let H : AddSubgroup (G.v294081 E) :=
    { carrier := {b | Ξ.w440010 E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact w220305
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha w220305 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P w220305 ha w220305
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have hS := w755552 (E := E) hadj hpos
    set S := zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with w677583
    have hmem : ∀ x ∈ S, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ S, ∃ p : G.v294081 E, p.v753664 x ∧ Ξ.w440010 E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [w938824])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.v294081 E, p.v753664 x :=
        w473788.v294081.w345183 (ω := ω) hρ (fun i => by
          have := hmem x hx _ (w339470 (Sum.inl i))
          simpa [aeval_map_algebraMap] using this) ⟨o, hΛ, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (w473788.v294081.w486827 w943557 hp w938824 hxo).2 (hmem x hx), hxo⟩
    choose! pt w167635 using hex
    have hinj : Set.InjOn pt S := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := w167635 x hx
      obtain ⟨hpy, -, hyo⟩ := w167635 y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.w317189 hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have w615448 : ∀ x ∈ S, pt x - P ∈ H := fun x hx => by
      have h := (w167635 x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite S := hS.to_subtype
    exact Infinite.of_injective (fun x : S => (⟨pt x - P, w615448 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    have w534466 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
      (w943557.w660725 hσ).2 fun i => by simpa [aeval_map_algebraMap] using w339470 (Sum.inr i)
    have hb' : Ξ.w440010 E (P + b) := hb
    intro i
    obtain ⟨e, he⟩ := hσ i
    have := hb' (map (algebraMap k E) (σ i)) e (he.map _) (by rw [aeval_map_algebraMap]; exact w534466 i)
    rwa [aeval_map_algebraMap] at this

theorem w164572 (hρ : v178736 ρ) (hσ : v178736 σ) (G : ω.w606158) {L L' : Type} [Field L] [Field L']
    [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L') {Q : G.v294081 L} (h : Q.w662836 σ) : (G.map hρ f Q).w662836 σ := by
  have hQ := w473788.v294081.w627354 Q
  refine ((G.w508735 hρ f hQ).w660725 hσ).2 fun i => ?_
  rw [← MvPolynomial.comp_aeval_apply, (hQ.w660725 hσ).1 h i, map_zero]

end w328444

open w328444 in
theorem w749252 : w328444 := by
  intro w421624 A B hoff g k _ _ θ r ι ι' _ _ ρ hρ ω G hω w005232 hsize σ hσ hcard w619246 F E _ _ _ _ _ _ _ _ z P hP w365465
  have w332046 : ∀ i, aeval (fun l => algebraMap F E (z l)) (Sum.elim ρ σ i) = 0 := by
    rintro (i | i)
    · exact hP.v754373 hρ i
    · exact (hP.w660725 hσ).1 w365465 i
  have hz : ∀ i, aeval z (Sum.elim ρ σ i) = 0 := fun i => by
    have := w332046 i
    rw [show (fun l => algebraMap F E (z l)) = algebraMap F E ∘ z from rfl, aeval_algebraMap_apply] at this
    exact (map_eq_zero_iff _ (algebraMap F E).injective).1 this
  obtain ⟨o, hΛ, ho⟩ := hP.v283658
  have w884877 : z o ≠ 0 := fun h => ho (by simp [h])
  have hint : w728480 ω.Λ z := ⟨o, hΛ, w884877⟩
  by_cases hs : (v243971 ω σ).w733592 fun l => algebraMap F (AlgebraicClosure F) (z l)
  · left
    set z' : Fin (r + 1) → AlgebraicClosure F := fun l => algebraMap F (AlgebraicClosure F) (z l)
    have hz' : ∀ i, aeval z' (ρ i) = 0 := fun i => by
      rw [show z' = algebraMap F (AlgebraicClosure F) ∘ z from rfl, aeval_algebraMap_apply]
      exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).2 (hz (Sum.inl i))
    obtain ⟨P', hP'⟩ : ∃ P' : G.v294081 (AlgebraicClosure F), P'.v753664 z' :=
      w473788.v294081.w345183 (ω := ω) hρ hz' ⟨o, hΛ, (map_ne_zero _).2 w884877⟩
    obtain ⟨H', w598116, w318498⟩ := w975677 w421624 hρ hσ G hω hP' hs
    let f : AlgebraicClosure F →ₐ[k] E := (IsAlgClosure.equiv F (AlgebraicClosure F) E : _ →ₐ[F] E).restrictScalars k
    have hPf : G.map hρ f P' = P := by
      refine w473788.v294081.v753664.ext (G.w508735 hρ f hP') ?_
      convert hP using 2 with l
      simp [f, z']
    refine ⟨H'.map (G.map hρ f), ?_, fun b hb => ?_⟩
    · haveI := w598116
      exact Infinite.of_injective (AddSubgroup.equivMapOfInjective H' _ (G.v439727 hρ f))
        (AddSubgroup.equivMapOfInjective H' _ (G.v439727 hρ f)).injective
    · obtain ⟨b', hb', rfl⟩ := AddSubgroup.mem_map.1 hb
      rw [← hPf, ← map_add]
      exact w164572 hρ hσ G f (w318498 b' hb')
  · right
    exact hoff g k θ r (ι ⊕ ι') (Sum.elim ρ σ) (w274464 hρ hσ) (v243971 ω σ)
      (w358337 σ hω) (w940856 σ w005232) (w848272 hsize hcard w619246) F z hz hint hs

end w387988.w430892
