import P.M24587
import P.M69756
import P.M02019
import P.M81562
import P.M79974

set_option autoImplicit false
noncomputable section
namespace w837530.Q.w944037
open MvPolynomial w399838 w399838.w558391
variable {κ : Type} [Fintype κ] {R : ℕ} {η : ℂ}
attribute [local irreducible] w399838.A

theorem v599770 (h : w851393 R η) : w123946 R η := by
  obtain ⟨P, p0, ⟨d, s⟩, e⟩ := h
  have u : ∀ m : Unit →₀ ℕ, Finsupp.single () (m ()) = m := fun m => Finsupp.ext fun _ => Finsupp.single_eq_same
  have c : ∀ i, (∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m)).coeff i = P.coeff (Finsupp.single () i) := fun i => by
    refine (map_sum (Polynomial.lcoeff ℤ i) _ _).trans ((Finset.sum_eq_single (Finsupp.single () i) (fun m _ n => ?_) fun n => ?_).trans ?_)
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_neg]
      rintro rfl
      exact n (u m).symm
    · rw [notMem_support_iff.1 n, map_zero, map_zero]
    · simp
  refine ⟨∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m), fun z => p0 (MvPolynomial.ext _ _ fun m => ?_),
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (c i).trans (by_contra fun n => ?_), fun i => (c i).symm ▸ s _, ?_⟩
  · have := c (m ())
    rw [z, u] at this
    simpa using this.symm
  · have := w060607.w507150 d (mem_support_iff.2 n) ()
    rw [Finsupp.single_eq_same] at this
    omega
  · rw [aeval_def, eval₂_eq'] at e
    simpa using e
theorem w999366 {x x' : κ → ℂ} {P : MvPolynomial κ ℂ} (l : 1 ≤ R) (e : Eqv w864701 R () x () x') (h : v071449 R P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : κ → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (κ × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (w807417 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => w060607.w031921 l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem v600458 (b : w524132 R) (c : Fintype.card κ ≤ R) (a : w123946 R η) {P : MvPolynomial (Option κ) ℤ} (h : w117227 R P) :
    ∃ Q, v071449 (A 2 R) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P := by
  refine ⟨bind₁ (fun o => o.elim (C η) X) (map (algebraMap ℤ ℂ) P), w456392 (w060607.w012922 (R := A (0 + 1) R) (w693945.v381367 c)
    (Fintype.card_option.trans_le (w693945.ad b (w693945.v381367 c) (w693945.w220534 b (by decide)))) (w693945.w220534 b (by decide)) (fun o => ?_)
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans (w693945.v381367 h.1), fun m => ?_⟩) ((w060607.w461592 (w693945.w641148 b)).trans w693945.w400815.le), fun x => ?_⟩
  · cases o
    exacts [w060607.w907492 (w203318 a (w693945.v381367 le_rfl)), w913296 (w693945.w220534 b (by decide)) _]
  · rw [coeff_map]
    exact w203318 (w060607.w511838 (h.2 m) (le_trans (by decide) b)) (w693945.v381367 le_rfl)
  · exact (aeval_bind₁ x _ _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp)))
theorem snd {S : (κ → ℂ) → Prop} (l : 1 ≤ R) (d : w671894 R S) : w671894 R fun w : Unit × (κ → ℂ) => S w.2 :=
  fun _ w _ w' u => d () _ () _ fun P Q a b => by
    let e : κ × Unit → Empty ⊕ κ × Unit := .inr
    have v : ∀ (w : Unit × (κ → ℂ)) P, ev (K := ℂ) w (rename e P) = ev (K := ℂ) w.2 P := fun w P => eval_rename e _ P
    rw [← v, ← v, ← v, ← v]
    exact u _ _ (w807417 l Sum.inr_injective a) (w807417 l Sum.inr_injective b)

theorem w684624 : w327192 := fun κ _ R b c => ⟨fun η 𝓔 a h _ x _ x' e u P p s s0 => by
  obtain ⟨Q, w087246, w105579⟩ := v600458 b c (v599770 a) (h P p)
  have l : 1 ≤ A 9 R := w693945.w220534 b (by decide)
  replace w087246 : v071449 (A 9 R) Q := w456392 w087246 (w693945.w743159 (by decide))
  refine (w105579 _).symm.trans ((v532100 Q x').2 (fun n k => (w999366 l e ⟨(homogeneousComponent_isHomogeneous n Q).totalDegree_le.trans
    (k.trans w087246.1), fun m => ?_⟩).1 ((v532100 Q x).1 (fun s s0 => (w105579 _).trans (u P p s s0)) n k)) s s0)
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [w087246.2 m, w060607.w031921 l], fun S d => by
  have id := ((K.v783589.w001567 Unit κ R _ () b (Nat.zero_le _) c (snd (le_trans (by decide) b) d)).2 _ (Or.inl rfl)).2 (·.elim)
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := K.v783589.w397363 (A 9 R) {z | w123946 (A 9 R) z} (w693945.w641148 b) fun _ h => h
  have e : A 1 (A 9 R) ≤ A 10 R := w693945.w400815.le
  choose H h1 h2 using fun g : {f ∈ vanishingIdeal ℂ {x | S x} | v071449 (A 9 R) f} => w057762 K.v783589.w085240 a3 (R := A 20 R)
    (w693945.up (w693945.ad b e (w693945.w743159 (by decide)))) (w693945.up (w693945.v665522 b (w693945.w249014 b e) (w693945.up e))) g.2.2
  refine ⟨ζ, w728843 (w203318 a1 (w693945.up e)), Set.range H, Set.forall_mem_range.2 h1, fun x => ?_⟩
  simp only [Set.forall_mem_range, h2]
  exact ⟨fun h f z => (id.le.trans (Ideal.span_le.2 fun g m => h ⟨g, m⟩) : _ ≤ RingHom.ker (eval x)) z, fun h g => h g g.2.1⟩⟩
end w837530.Q.w944037
