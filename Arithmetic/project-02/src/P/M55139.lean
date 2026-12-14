import P.M80179
noncomputable section
namespace w439130.w618655
open V.w052580 w824234 Encodable w466374

theorem w816428 : w251623 := by
  intro _T S L w245618 D Γ R hR
  obtain ⟨G, w055576, w245618⟩ := w245618
  obtain ⟨W, w714283, hL⟩ := L
  obtain ⟨B, w010438, w734432, hB⟩ := w714283
  have hT : w537421 (Γ.v952775 fun _ => Unit) fun _ x => x.2 () := (D.var (Γ := Γ) fun _ => Unit).v601682 (Hom.v419109 (Γ.v952775 fun _ => Unit)) fun _ => ()
  obtain ⟨c, w525304, hc⟩ := hR _ (Hom.w642841 Γ fun _ => Unit) _ hT
  refine ⟨fun π => B (G (c π)), (w733139.w366159 w010438).comp (w055576.comp w525304), fun π x w725415 => ?_⟩
  obtain ⟨R', ⟨E, v, hE, hRE⟩, hR'⟩ := hc π
  obtain ⟨y, hy⟩ := Γ.ex π x
  let w : ℕ → Option ℕ := fun i => match v i with
    | none => none
    | some (Sum.inl _) => some (i + 1)
    | some (Sum.inr _) => some 0
  obtain ⟨E', w745764, hO⟩ := w245618.order ℕ (fun z => v922859 E fun i => (w i).elim 0 z) (fun k => min k (c π)) (c π)
    ⟨E, w, hE, fun _ => Iff.rfl⟩ fun k => min_le_right k (c π)
  let x' : ℕ → ℂ := fun k => match v k with
    | some (Sum.inl u) => y u
    | _ => 0
  have key : ∀ t, R π x t ↔ v922859 E' (v189870 t x') := by
    intro t
    refine (hR' (x, fun _ => t) (Sum.elim y fun _ => t) ⟨by rw [Sum.elim_comp_inl]; exact hy, by
      rw [Sum.elim_comp_inr]⟩).trans ?_
    rw [hRE, ← hO]
    refine w244786 S fun i hi => ?_
    rcases w731994 : v i with _ | u | u
    · simp [w, w731994]
    · have h1 : min (i + 1) (c π) = i + 1 := min_eq_left (by omega)
      simp [w, x', w731994, h1, w153743]
    · simp [w, w731994, w926605]
  obtain ⟨p, hp, w713276, w869464⟩ := hL E' x'
  have w386718 : encode p ≤ B (G (c π)) := hp.trans ((hB _ : W _ ≤ B _).trans (w734432 w745764))
  obtain ⟨hfin, hcard⟩ := w600743 S p x' w713276
  rcases w869464 with h1 | h1
  · have hsub : {t | R π x t} ⊆ {t | p.val (v189870 t x') = 0} := fun t ht => h1 t ((key t).1 ht)
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans (hcard.trans w386718)⟩
  · have hsub : {t | R π x t}ᶜ ⊆ {t | p.val (v189870 t x') = 0} := fun t ht => h1 t fun h => ht ((key t).2 h)
    exact absurd (by simpa using w725415.union (hfin.subset hsub).countable) not_countable_complex

end w439130.w618655
