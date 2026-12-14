import P.M89221
import P.M43023
set_option autoImplicit false

namespace w341306
open MvPolynomial w092512

theorem w335249 : w711768 → w564828 → w378233 → w423808 := by
  intro w582664 sh w975834 n d K Ω _ _ _ _ _ T 𝓕 d3 w942729 w298886 h1 h2
  rcases 𝓕.eq_empty_or_nonempty with rfl | ⟨F₀, m₀⟩
  · exact ⟨∅, subset_rfl, Set.finite_empty, fun _ m => m.elim⟩
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have w222759 := fun F => (w582664 n Ω F).2.1
  have w113447 : ∀ F ∈ 𝓕, ∀ O : ValuationSubring Ω, (∀ t ∈ T, algebraMap K Ω t ∈ O) → w966096 O (map (algebraMap K Ω) F) := fun F m O o => by
    obtain ⟨G, e, s⟩ := (h1 F m).2 (O.comap (algebraMap K Ω)) o
    refine ⟨_, ?_, ((w582664 n _ G).2.2.2.2.2.1 O (((algebraMap K Ω).comp (O.comap (algebraMap K Ω)).subtype).codRestrict O fun x => x.2)).2.2.2.2 s⟩
    rw [← e, map_map, map_map]
    rfl
  obtain ⟨E, hE⟩ : ∃ E, E = map (algebraMap K Ω) F₀ := ⟨_, rfl⟩
  have hm : E.IsHomogeneous d := hE ▸ (h1 F₀ m₀).1.map _
  have w136914 : ∀ g h : GL (Fin n) Ω, subst g.val E = subst h.val E → subst (g * h⁻¹).val E = E := fun g h e => by
    rw [Units.val_mul, ← w222759, e, w222759, Units.mul_inv, (w582664 n Ω E).1]
  let A : Subgroup (GL (Fin n) Ω) := .ofDiv {g | subst g.val E = E} ⟨1, (w582664 n Ω E).1⟩ fun g a h b => w136914 g h (Eq.trans a (Eq.symm b))
  have : Finite A := by
    obtain ⟨G, e, s⟩ := w113447 F₀ m₀ ⊤ fun _ _ => trivial
    exact w975834 n d Ω E d3 hm (by rw [hE, ← e]; exact ((w582664 n _ G).2.2.2.2.2.1 Ω _).2.2.2.2 s)
  choose! g hg using h2 F₀ m₀
  have fx : ∀ (σ : Ω ≃ₐ[K] Ω) (F : MvPolynomial (Fin n) K), map (σ : Ω →+* Ω) (map (algebraMap K Ω) F) = map (algebraMap K Ω) F := fun σ F =>
    (map_map _ _ F).trans (congrArg (fun f => map f F) (RingHom.ext σ.commutes))
  have c : ∀ F ∈ 𝓕, ∀ σ : Ω ≃ₐ[K] Ω, v182749 σ (g F) * (g F)⁻¹ ∈ A := fun F m σ => w136914 _ _ (by
    have := ((w582664 n Ω E).2.2.2.2.2.1 Ω (σ : Ω →+* Ω)).1 (g F).val
    rw [hE, fx, ← hg F m, fx] at this
    rw [hE, ← hg F m]
    exact this.symm)
  obtain ⟨M, _, hM⟩ := w942729 Ω (insert (Nat.card A : K)⁻¹ T) (Nat.card A) (w298886.insert _)
  obtain ⟨s, l, f, q⟩ := fin 𝓕 g c M fun F m i j => hM _ (v957260 (c F m) i j) fun O o σ t => by
    have o' := fun t u => o t (Set.mem_insert_of_mem _ u)
    have u := o _ (Set.mem_insert _ _)
    rw [map_inv₀, map_natCast] at u
    exact w420516 O (c F m σ) u (sh n d Ω O _ (g F) d3 ((h1 F₀ m₀).1.map _) (w113447 F₀ m₀ O o') (hg F m ▸ w113447 F m O o')) t i j
  refine ⟨s, l, f, fun F m => (q F m).imp fun F₁ r => ⟨r.1, r.2.imp fun γ e => map_injective _ (algebraMap K Ω).injective ?_⟩⟩
  rw [((w582664 n K F₁).2.2.2.2.2.1 Ω (algebraMap K Ω)).1, hg F m, hg F₁ (l r.1), w222759, e]
end w341306
