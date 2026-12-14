import P.M69236
noncomputable section
namespace w439130.w618655
open w902588 w529554

theorem w289676 : w390727 := by
  intro L dl w344057 pl fd rep rel kl
  constructor
  · intro Γ C Q φ hc hQ hφ
    obtain ⟨n, w482155, hn⟩ := hc.1
    obtain ⟨e, w654577, he⟩ := hφ.1
    have w757562 : w733139 fun π => e π + (n π + 1) ^ 2 := w654577.add ((w482155.add (.const 1)).pow (.const 2))
    refine v282432.congr (R := fun π x => ∃ y : Bool × ℕ × ℕ → ℂ,
        φ π x = (C π x).v602622 (e π + (n π + 1) ^ 2) y ∧ (Q π x).v494659 1 ((C π x).v602622 (e π + (n π + 1) ^ 2) y))
      (dl.w922488 fun Γ' ρ a ha => ?_) fun π x => ⟨fun h => ?_, fun ⟨y, hy, h⟩ => hy ▸ h⟩
    · exact dl.and (kl.eq (hc.pull ρ) (hφ.pull ρ) (kl.el (hc.pull ρ) (w757562.comp ρ.w050328) ha))
        (dl.subst (R := fun π x y => (Q (ρ.par π) (ρ.pt x)).v494659 1
          ((C (ρ.par π) (ρ.pt x)).v602622 (e (ρ.par π) + (n (ρ.par π) + 1) ^ 2) y))
          (v282432.pull hQ ((ρ.v200066 (w757562.comp ρ.w050328)).v952775 fun _ => Bool × ℕ × ℕ)) ha)
    · obtain ⟨y, hy⟩ := (rep (C π x) (n π) (hn π x)).2 (φ π x) _ (Nat.add_le_add_right (he π x) _)
      exact ⟨y, hy, hy ▸ h⟩
  · intro Γ C W R hc hW hR
    obtain ⟨n, w482155, hn⟩ := hc.1
    obtain ⟨g, tg, hg⟩ := kl.w252323 hc
    have w757562 : w733139 fun π => w833574 (g π) (n π) :=
      (tg.add (.const 1)).add ((w482155.add (.const 1)).pow (.const 2))
    have h := w310799 (W := W) fd rep hn hg
    refine v282432.congr (dl.w691976 (Y := w207828 Γ C W) (W := w863079 Γ W) (r := v780494 Γ C W _) (h := h)
      (R := fun π x a => R π x (ULift.down a)) ?_ ?_)
      fun π x => ⟨fun ⟨Q, hQ⟩ => ⟨⟨Q⟩, hQ⟩, fun ⟨a, ha⟩ => ⟨_, ha⟩⟩
    · refine v282432.congr (Γ := Γ.v952775 (w863079 Γ W)) (R := fun π x => ∀ w : W π, ∃ P : w877358 ℂ (C π x.1).K, ∀ Q,
          Q.v494659 1 ((C π x.1).v602622 (w833574 (g π) (n π)) fun m => x.2 (w, m)) ↔ Q = P)
        (dl.w342952 hW fun Γ' ρ j => ?_) fun π x => ⟨fun ⟨a, ha⟩ w => ⟨_, ha w⟩, fun hx => ?_⟩
      · exact w263194 L dl w344057 fd rep rel kl ((hc.pull (Hom.w642841 Γ _)).pull ρ)
          (kl.el ((hc.pull (Hom.w642841 Γ _)).pull ρ) (w757562.comp ρ.w050328)
            (w956036 ((dl.var (w863079 Γ W)).pull ρ) fun π m => (j π, m)))
      · choose P hP using hx
        exact ⟨⟨P⟩, hP⟩
    · exact hR _ (Hom.w974621 Γ _ _ _ h) _ (w793060 dl w344057 rel kl hc w757562 h)

end w439130.w618655
