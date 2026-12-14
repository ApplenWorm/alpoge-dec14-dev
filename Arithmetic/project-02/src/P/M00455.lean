import P.M39438

noncomputable section

namespace w439130.w618655

open V.w052580 w824234 Encodable w445758

theorem w516669 : w445758 := by
  intro T w177507 SL hK hC hS
  have w965514 : v750849 fun (E : List v107705) u => v922859 E u := ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩
  obtain ⟨w270133, -, w131366⟩ := hC (List v107705) _ w965514
  have hex : ∀ E x, ∃ p : v107705, w351376 (E, p) x := by
    intro E x
    obtain ⟨t₁, -, ht₁⟩ := w177507.avoid ℕ x ∅ Set.countable_empty
    by_cases h : v922859 E (v189870 t₁ x)
    · obtain ⟨p, hp, w573381⟩ := v537254 T w177507 hK (w270133 E) x t₁ ht₁ fun h' => (w131366 E _).2 h' h
      exact ⟨p, hp, Or.inr fun t ht => w573381 t ((w131366 E _).1 ht)⟩
    · obtain ⟨p, hp, w573381⟩ := v537254 T w177507 hK E x t₁ ht₁ h
      exact ⟨p, hp, Or.inl w573381⟩
  have w317364 : v750849 fun (q : List v107705 × ℕ) x => w351376 (q.1, (decode₂ v107705 q.2).getD []) x :=
    T.w773799.comp (w157300 T hC) (f := fun q : List v107705 × ℕ => (q.1, (decode₂ v107705 q.2).getD []))
      (Computable.fst.pair (Computable.option_getD (Primrec.decode₂.to_comp.comp Computable.snd)
        (Computable.const []))) (v := fun p : (List v107705 × ℕ) × ℕ => p.2) Computable.snd
  obtain ⟨N, hN, w679712⟩ := hS (List v107705) _ w317364 fun E x => by
    obtain ⟨p, hp⟩ := hex E x
    refine ⟨encode p, ?_⟩
    show w351376 (E, (decode₂ v107705 (encode p)).getD []) x
    rw [decode₂_encode]
    exact hp
  obtain ⟨G, w112793, hG⟩ := SL.prog (List v107705) ℕ N hN
  refine ⟨G, w112793, fun E x => ?_⟩
  obtain ⟨c, hc, w926297⟩ := w679712 E x
  have hg : w351376 (E, (decode₂ v107705 c).getD []) x := w926297
  cases hd : decode₂ v107705 c with
  | none =>
    rw [hd] at hg
    obtain ⟨⟨t, ht⟩, -⟩ := hg
    exact (ht (by simp [v107705.val])).elim
  | some p =>
    rw [hd] at hg
    have hg' : w351376 (E, p) x := hg
    refine ⟨p, ?_, hg'.1, hg'.2⟩
    have hpc : encode p = c := decode₂_eq_some.1 hd
    have hb : encode (N E) ≤ G (encode E) := hG E _ le_rfl
    rw [encode_nat] at hb
    omega

end w439130.w618655
