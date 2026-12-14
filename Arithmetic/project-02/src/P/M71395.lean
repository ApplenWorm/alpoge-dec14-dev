import P.M10602
noncomputable section
namespace w439130.w618655.w529554
open w902588

def w833574 (g n : ℕ) : ℕ := g + 1 + (n + 1) ^ 2

theorem w801377 (L : w325526) (fd : w050295) (rep : v208099) {C : w523303} {n g : ℕ} (hn : C.w943908 n)
    (hg : w236986 ℂ C.K ≤ g) (u : C.K) :
    (∃ P : w877358 ℂ C.K, ∀ Q, Q.v494659 1 u ↔ Q = P) ↔ Z u u ∧ ∀ y, C.v602622 (w833574 g n) y ≠ 0 →
      Z u (C.v602622 (w833574 g n) y) → ¬Z u (C.v602622 (w833574 g n) y)⁻¹ ∧
        ∀ a : ℂ, a ≠ 0 → ¬Z u (C.v602622 (w833574 g n) y - algebraMap ℂ C.K a) := by
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨⟨P, (hP P).2 rfl, (hP P).2 rfl⟩, fun y hy ⟨Q, w659561, hQf⟩ => ⟨?_, ?_⟩⟩
    · rintro ⟨Q', w939995, w218278⟩
      have e : Q' = Q := ((hP Q').1 w939995).trans ((hP Q).1 w659561).symm
      rw [e] at w218278
      rw [v364476 Q hy] at hQf
      rw [v364476 Q (inv_ne_zero hy), w926864 L Q hy] at w218278
      omega
    · rintro a ha ⟨Q', w939995, w218278⟩
      have e : Q' = Q := ((hP Q').1 w939995).trans ((hP Q).1 w659561).symm
      rw [e] at w218278
      have := w305260 L Q hQf w218278
      rw [sub_sub_cancel] at this
      exact w784327 L Q ha this
  · rintro ⟨⟨P, w577635, -⟩, h⟩
    refine ⟨P, fun Q => ⟨fun hQ => ?_, fun e => e ▸ w577635⟩⟩
    by_contra w713276
    obtain ⟨f, hfd, hf⟩ := (fd ℂ C.K).single P
    obtain ⟨y, rfl⟩ := (rep C n hn).2 f (w833574 g n)
      (Nat.add_le_add_right (hfd.trans (Nat.add_le_add_right hg 1)) _)
    have w029106 : C.v602622 (w833574 g n) y ≠ 0 := fun h0 => w713276 ((hf Q).1 (Or.inl h0))
    obtain ⟨h1, h2⟩ := h y w029106 ⟨P, w577635, (hf P).2 rfl⟩
    have hQf : ¬Q.v494659 1 (C.v602622 (w833574 g n) y) := fun h' => w713276 ((hf Q).1 h')
    by_cases h0 : Q.v494659 0 (C.v602622 (w833574 g n) y)
    · have w573381 := L.w701526 ℂ C.K Q _ h0
      by_cases ha : Q.val (C.v602622 (w833574 g n) y) = 0
      · rw [ha, map_zero, sub_zero] at w573381
        exact hQf w573381
      · exact h2 _ ha ⟨Q, hQ, w573381⟩
    · refine h1 ⟨Q, hQ, Or.inr ?_⟩
      rw [w926864 L Q w029106]
      rw [v364476 Q w029106] at h0
      omega

theorem w263194 (L : w325526) (dl : w081967) (w344057 : w285275) (fd : w050295) (rep : v208099)
    (rel : v425403) (kl : w123192) {Γ : w289150} {C : ∀ π, Γ.X π → w523303} {u : ∀ π x, (C π x).K}
    (hc : w628217 Γ C) (hu : w490344 Γ C u) :
    v282432 Γ fun π x => ∃ P : w877358 ℂ (C π x).K, ∀ Q, Q.v494659 1 (u π x) ↔ Q = P := by
  obtain ⟨n, w482155, hn⟩ := hc.1
  obtain ⟨g, tg, hg⟩ := kl.w252323 hc
  have w757562 : w733139 fun π => w833574 (g π) (n π) :=
    (tg.add (.const 1)).add ((w482155.add (.const 1)).pow (.const 2))
  refine v282432.congr ?_ fun π x => w801377 L fd rep (hn π x) (hg π x) (u π x)
  refine dl.and (w515006 dl w344057 rel kl hc hu hu) (dl.w416830 fun Γ' ρ a ha => ?_)
  have hc' := hc.pull ρ
  have hf := kl.el hc' (w757562.comp ρ.w050328) ha
  refine dl.imp (dl.not (kl.eq hc' hf (kl.zero hc'))) (dl.imp (w515006 dl w344057 rel kl hc' (hu.pull ρ) hf)
    (dl.and (dl.not (w515006 dl w344057 rel kl hc' (hu.pull ρ) (kl.inv hc' hf)))
      (dl.w846684 fun Γ'' ρ' b hb => ?_)))
  have w120835 := hc'.pull ρ'
  exact dl.imp (w344057.ne hb w344057.zero) (dl.not (w515006 dl w344057 rel kl w120835 ((hu.pull ρ).pull ρ')
    (kl.sub w120835 (hf.pull ρ') (kl.const w120835 hb))))

end w439130.w618655.w529554
