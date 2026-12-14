module
public import P.M38405
public import P.M72365

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
open Filter

theorem w806476 : w179248 := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have w646646 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (M : ℂ) ^ 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ pow_ne_zero _ w646646
  have hs : Tendsto (fun z : Unit → Fin g → ℂ => c • z) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap (continuous_const_smul c) (isOpenMap_smul₀ hc0)
  obtain ⟨z, ⟨ev, w000881, -⟩, w521630, w597734, -⟩ :=
    (dense_of_mem_residual ((gen Unit).and (hs.eventually (gen Unit)))).nonempty
  replace w000881 : w078688 τ x (z ()) (ev ()) := w000881 ()
  replace w597734 : w078688 τ x (c • z ()) (w521630 ()) := w597734 ()
  have w509952 : ∀ {w : Fin g → ℂ}, w836993 τ M w → w836993 τ M (c • w) := by
    rintro w ⟨n, rfl⟩
    refine ⟨fun j => (M : ℤ) ^ 2 * n j, ?_⟩
    rw [w443008, w443008, ← Matrix.mulVec_smul]
    congr 1
    ext j
    simp [hc]
    ring
  obtain ⟨T, hT⟩ : ∃ T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = c • y () :=
    ⟨{ toFun := fun y => c • y ()
       map_add' := fun y y' => smul_add _ _ _
       map_smul' := fun a y => by
         simp only [Pi.smul_apply, RingHom.id_apply]
         exact smul_comm _ _ _ }, fun _ => rfl⟩
  have hper : ∀ y : Unit → Fin g → ℂ, (∀ j, w836993 τ M (y j)) → w836993 τ M (T y) := fun y hy => by
    rw [hT]
    exact w509952 (hy ())
  have scale : ∀ {σ : ℂ ≃ₐ[w687479] ℂ} {w w' : Fin g → ℂ}, w492574 τ M σ w w' → w492574 τ M σ (c • w) (c • w') := by
    intro σ w w' hm
    have key := hL g M hM τ he hτ g M τ Unit T hM he hτ hper σ (fun _ => w) (fun _ => w') fun _ => hm
    rwa [hT, hT] at key
  have hrange : ∀ y, w521630 () y ∈ Set.range (ev ()) := fun y =>
    ((V _ _ w000881).2.2.2 _).2 fun σ hm => by
      have h1 := ((V _ _ w597734).2.1 σ _).1 (scale hm)
      have h2 := (V _ _ w597734).1 _ h1
      exact congrArg (fun f : E →ₐ[w687479] ℂ => f y) h2
  obtain ⟨ν, hν⟩ := w043134 (ev ()) (w521630 ()) hrange
  refine ⟨ν, fun a y => ?_⟩
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  obtain ⟨n, rfl⟩ : ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a :=
    ⟨fun j => (a j).val, funext fun j => by simp⟩
  have hva := hΘ.value n (z ()) (ev ()) w000881
  obtain ⟨σ, hσ⟩ := (hG E (ev ())).2 ((ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  have w789497 : (σ : ℂ →ₐ[w687479] ℂ).comp (ev ()) = (ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))) :=
    AlgHom.ext hσ
  have hm : w492574 τ M σ (z ()) (z () + w443008 τ fun j => n j / M) := by
    refine ((V _ _ w000881).2.1 σ _).2 ?_
    rw [w789497]
    exact hva
  have h1 := ((V _ _ w597734).2.1 σ _).1 (scale hm)
  have h2 : w078688 τ x (c • (z () + w443008 τ fun j => n j / M)) (w521630 ()) := by
    refine ((V _ _ w597734).2.2.1 _).2 ⟨fun j => -n j, ?_⟩
    have hsub : c • z () - c • (z () + w443008 τ fun j => n j / M) = -(c • w443008 τ fun j => n j / M) := by
      rw [smul_add]
      abel
    rw [hsub, w443008, w443008, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
    congr 1
    ext j
    simp [hc]
    field_simp
  have h3 := (V _ _ h2).1 _ h1
  apply (ev ()).injective
  calc (ev ()) (Θ.t _ (ν y)) = σ (ev () (ν y)) := (hσ (ν y)).symm
    _ = σ (w521630 () y) := by rw [hν]
    _ = w521630 () y := congrArg (fun f : E →ₐ[w687479] ℂ => f y) h3
    _ = ev () (ν y) := (hν y).symm

end w439130.w611278.Dual
