import P.M91105
noncomputable section
namespace w439130.w618655
open V.w052580 w824234 Encodable w261090

theorem w329704 : w468617 := by
  intro _T S L w245618 w925879 w050056 P _ V κ a R hκ hR
  obtain ⟨G, w055576, w245618⟩ := w245618
  obtain ⟨W, w714283, hL⟩ := L
  obtain ⟨B, w010438, w734432, hB⟩ := w714283
  obtain ⟨c, w525304, hc⟩ := hR
  have w482155 := hκ.2
  have w144969 := w733139.w366159 w010438
  refine ⟨fun π => 2 * B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode w723853)) + G (2 * encode w723853) + 3))
    + Nat.card (κ π))), by fun_prop, fun π y v hy w725415 => ?_⟩
  have := hκ.1 π
  obtain ⟨R', hd, hR'⟩ := hc π
  have w163894 : ∀ y' : V π → ℂ, R π y' ↔ R' (Sum.elim Empty.elim y') := fun y' =>
    hR' (PUnit.unit, y') (Sum.elim Empty.elim y') ⟨trivial, by rw [Sum.elim_comp_inr]⟩
  have hA : w027625 (c π) fun z : Option (κ π) ⊕ V π → ℂ => R π (z ∘ Sum.inr) := by
    refine w027625.congr' (w027625.w876644 hd (Sum.elim Empty.elim Sum.inr : Empty ⊕ V π → Option (κ π) ⊕ V π)) fun z => ?_
    rw [w163894]
    have : (Sum.elim Empty.elim (z ∘ Sum.inr) : Empty ⊕ V π → ℂ) = z ∘ Sum.elim Empty.elim Sum.inr :=
      funext fun o => by rcases o with e | u; exact e.elim; rfl
    rw [this]
  have w214820 : w027625 (G (Nat.card (κ π) + G (2 * encode w723853)))
      fun z : Option (κ π) ⊕ V π → ℂ => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)) :=
    w245618.all _ (κ π) (fun k z => z (Sum.inr (a π k)) = z (Sum.inl (some k))) _ (by omega)
      fun k => w027625.mono' (w672133 S w245618 _ _) (by omega)
  have hV : w027625 (G (2 * encode w723853)) fun z : Option (κ π) ⊕ V π → ℂ => z (Sum.inr v) = z (Sum.inl none) :=
    w672133 S w245618 _ _
  let w452652 : Fin 3 → (Option (κ π) ⊕ V π → ℂ) → Prop := ![fun z => R π (z ∘ Sum.inr),
    fun z => ∀ k, z (Sum.inr (a π k)) = z (Sum.inl (some k)), fun z => z (Sum.inr v) = z (Sum.inl none)]
  have h3 := w245618.all _ (Fin 3) w452652 (c π + G (Nat.card (κ π) + G (2 * encode w723853)) + G (2 * encode w723853) + 3)
    (by simp) fun j => by
      fin_cases j
      · exact w027625.mono' hA (by omega)
      · exact w027625.mono' w214820 (by omega)
      · exact w027625.mono' hV (by omega)
  have hQ := w245618.ex (Option (κ π)) (V π) (fun z => ∀ j, w452652 j z) _ h3
  let enum : κ π ≃ Fin (Nat.card (κ π)) := Finite.equivFin (κ π)
  let e : Option (κ π) → ℕ := fun o => o.elim 0 fun k => (enum k : ℕ) + 1
  obtain ⟨E', w745764, hO⟩ := w245618.order (Option (κ π)) _ e (G (G (c π + G (Nat.card (κ π) + G (2 * encode w723853)) + G (2 * encode w723853) + 3)) + Nat.card (κ π))
    (w027625.mono' hQ (Nat.le_add_right _ (Nat.card (κ π))))
    fun o => by rcases o with _ | k <;> simp [e]; have := (enum k).2; omega
  let x' : ℕ → ℂ := fun k => if h : k < Nat.card (κ π) then y (a π (enum.symm ⟨k, h⟩)) else 0
  have hce : ∀ t, v189870 t x' ∘ e = fun o => o.elim t (y ∘ a π) := fun t => funext fun o => by
    rcases o with _ | k
    · rfl
    · simp [e, x', w153743]
  have key : ∀ t, (∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t) ↔ v922859 E' (v189870 t x') := by
    intro t
    rw [← hO, hce]
    constructor
    · rintro ⟨y', h1, h2, h3⟩
      refine ⟨y', fun j => ?_⟩
      fin_cases j
      · exact h1
      · exact fun k => congrFun h2 k
      · exact h3
    · rintro ⟨y', h⟩
      exact ⟨y', h 0, funext fun k => h 1 k, h 2⟩
  obtain ⟨p, hp, w713276, w869464⟩ := hL E' x'
  have w386718 : encode p ≤ B (G (G (G (c π + G (Nat.card (κ π) + G (2 * encode w723853)) + G (2 * encode w723853) + 3))
      + Nat.card (κ π))) := hp.trans ((hB _ : W _ ≤ B _).trans (w734432 w745764))
  obtain ⟨hfin, -⟩ := w600743 S p x' w713276
  rcases w869464 with h1 | h1
  · let v₀ : ℕ → Option (Option (κ π)) := v189870 (some none) fun k =>
      if h : k < Nat.card (κ π) then some (some (enum.symm ⟨k, h⟩)) else none
    have w000881 : ∀ t : ℂ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))
        (v107705.val (fun i => (v₀ i).elim 0 (MvPolynomial.X : Option (κ π) → MvPolynomial (Option (κ π)) ℤ)) p) =
          p.val (v189870 t x') := by
      intro t
      rw [show ∀ q : MvPolynomial (Option (κ π)) ℤ, MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π)) q =
        (MvPolynomial.aeval (fun o : Option (κ π) => o.elim t (y ∘ a π))).toRingHom q from fun _ => rfl, w820787]
      congr 1
      funext i
      rcases i with _ | k
      · simp [v₀, w926605]
      · simp only [Function.comp, v₀, x', w153743]
        split_ifs <;> simp
    refine ⟨_, (S.w467944 _ p v₀).trans (by beta_reduce; omega), ?_, ?_⟩
    · rw [w000881]
      exact h1 _ ((key _).1 ⟨y, hy, rfl, rfl⟩)
    · obtain ⟨t, ht⟩ := w713276
      exact ⟨t, by rw [w000881]; exact ht⟩
  · have hsub : {t | ∃ y', R π y' ∧ y' ∘ a π = y ∘ a π ∧ y' v = t}ᶜ ⊆ {t | p.val (v189870 t x') = 0} :=
      fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using w725415.union (hfin.subset hsub).countable) not_countable_complex

end w439130.w618655
