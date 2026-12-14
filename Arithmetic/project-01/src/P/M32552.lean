import P.M42459
import P.M92212
import P.M12672
import P.M11525
set_option autoImplicit false

open MvPolynomial
namespace w249175.P.w910407
variable {g n : ℕ} {I I' : Type} [Fintype I] [Fintype I'] {ϑ : (Fin g → ℂ) → I → ℂ} {w769879 : (Fin g → ℂ) → I' → ℂ}
theorem w464246 (h : Differentiable ℂ ϑ) : AnalyticOnNhd ℂ ϑ Set.univ := w242173.K.w823796 isOpen_univ h.continuous.continuousOn fun u _ t => v532100 h u t
theorem v908891 {Λ Λ' : AddSubgroup (Fin g → ℂ)} {f : (Fin g → ℂ) → Fin n → ℂ} (w502884 : w239205.T.v885827 Λ) (le : Λ ≤ Λ') (w420966 : w239205.T.w457959 (RingHom.id ℂ) Λ' f)
    {H H' : Matrix (Fin g) (Fin g) ℂ} (t : w239205.T.w292459 Λ H ϑ) (t' : w239205.T.w292459 Λ H' w769879) (n0 : ∀ z, ϑ z ≠ 0) (w894717 : ∀ z, w769879 z ≠ 0) {p : I → ℂ} {p' : I' → ℂ}
    (p0 : p ≠ 0) (w888094 : p' ≠ 0) (h : ∀ m : MvPolynomial (I ⊕ I') ℂ, (∀ z (s s' : ℂ), eval (Sum.elim (s • ϑ z) (s' • w769879 z)) m = 0) → eval (Sum.elim p p') m = 0) :
    ∃ z, (∃ c : ℂ, p = c • ϑ z) ∧ ∃ c : ℂ, p' = c • w769879 z := by
  obtain ⟨K, w067778, hK⟩ := w115587 w502884.2
  have q : ∀ w, ∀ l ∈ Λ, ∃ c : ℂ, f (w + l) = c • f w := fun w l m => (w420966.inj _ _).2 (by rw [add_sub_cancel_left]; exact le m)
  have co : w242173.K.v144735 (ι := fun _ : Unit => Fin n) Set.univ fun _ => f := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => w464246 w420966.diff, fun u _ _ => w420966.ne u, ⟨K, w067778, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l, w222759, rfl⟩ := hK u
      exact ⟨w, m, fun _ => q w l w222759⟩
    · obtain ⟨c, r⟩ := r ()
      exact w420966.w729444 u v c r
  obtain ⟨S, hS⟩ := w242173.K.v144735.w916092 (ι := fun _ : Bool => I ⊕ I') (f := fun b z => v157470 (ϑ z) (w769879 z) b) co (fun b => w464246 (w201695 t.diff t'.diff b))
    (fun u _ => w194760 (n0 u) (w894717 u)) ⟨K, w067778, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l, w222759, rfl⟩ := hK u
      obtain ⟨χ, -, a⟩ := t.w443008 l w222759
      obtain ⟨χ', -, a'⟩ := t'.w443008 l w222759
      exact ⟨w, m, w756523.2 ⟨⟨_, a w⟩, _, a' w⟩, fun _ => q w l w222759⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (v157470 p p') (w194760 p0 w888094)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (v157470 (ϑ z) (w769879 z)) (w194760 (n0 z) (w894717 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, w756523.1 hz⟩
end w249175.P.w910407

open w249175.P.w910407 in
theorem w249175.P.w159225 : w249175.w628073 := by
  intro g G _ e Λ u B I I' _ _ H H' ϑ y y' t n0 v all w419095 η w512593 η' w944821
  obtain ⟨w769879, t', w894717, v'⟩ := w419095.ex
  obtain ⟨n, Λ', f, le, w420966⟩ := B.w314679
  have w : ∀ a (d d' : w249175.Q), ∃ z, ∃ s s' : ℂ, (fun i => e (Sum.elim (d • y a) (d' • y' a) i)) = Sum.elim (s • ϑ z) (s' • w769879 z) := fun a d d' => by
    obtain ⟨z, m⟩ := B.w069986 a
    obtain ⟨c, p⟩ := v z a m
    obtain ⟨c', p'⟩ := v' z a m
    exact ⟨z, lift e (n0 z) (w894717 z) p p' d d'⟩
  constructor
  · intro h
    obtain ⟨z, ⟨c, p⟩, c', p'⟩ := v908891 B.w502884 le w420966 t t' n0 w894717 (nz e w512593) (nz e w944821) fun m hm => by
      obtain ⟨S, s1, s2⟩ := w242173.K.w576292 e m
      refine s1 _ fun P hP => w521630 e (h P fun a _ d d' _ _ => s2 _ ?_ P hP)
      obtain ⟨z, s, s', q⟩ := w a d d'
      rw [q]
      exact hm z s s'
    obtain ⟨a, m⟩ := all z _ η (w249175.P.w910407.v308409 (nz e w512593) p)
    obtain ⟨d, q⟩ := v z a m
    obtain ⟨d', q'⟩ := v' z a m
    exact ⟨a, v477196 e w512593 p q, v477196 e w944821 p' q'⟩
  · rintro ⟨a, ⟨d, -, rfl⟩, d', -, rfl⟩ P hP
    obtain ⟨z, s, s', q⟩ := w a d d'
    refine (ev e _ P).1 ?_
    rw [q]
    refine congrFun (Continuous.ext_on (w249175.P.w910407.v279909 B.w502884.2) (v046139 e t.diff.continuous t'.diff.continuous s s' P) (continuous_const (y := (0 : ℂ))) ?_) z
    rintro x ⟨r, w575353, m⟩
    obtain ⟨b, w841755⟩ := B.tor x r w575353 m
    have nb : r • b = 0 := B.ker.2 _ (by simpa using u.sub_mem (u.nsmul_mem w841755 r) ((B.ker.1 _).2 m))
    obtain ⟨c, p⟩ := v x b w841755
    obtain ⟨c', p'⟩ := v' x b w841755
    show eval₂ e (Sum.elim (s • ϑ x) (s' • w769879 x)) P = 0
    rw [p, p', smul_smul, smul_smul]
    exact v081207 e (fun c c' => hP b r c c' w575353 nb) _ _
