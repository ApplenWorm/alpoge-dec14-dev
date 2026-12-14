module
public import P.M87027

@[expose] public section

noncomputable section
namespace w387988.w430892.w064250
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S] {r : ℕ} {k : Type} [Field k] {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k}

private theorem w156546 {ω : w473788 ρ} {L : Type} [Field L] [Algebra k L]
    {o' : Fin (dim S r + 1)} {x : Fin (dim S r + 1) → L} (hx : (w911782 S ω).w402805 o' x) :
    ∃ o, o' = v382616 S r (o, none) ∧ ω.Λ o = ∅ := by
  obtain ⟨h1, h2⟩ := w699316 (S := S) (Λ := ω.Λ) hx.1
  refine ⟨((v382616 S r).symm o').1, ?_, h2⟩
  rw [← h1, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem w816215 {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    (hx : ∀ i, aeval x (eqns (S := S) ρ i) = 0) {o : Fin (r + 1)} (ho : x (v382616 S r (o, none)) = 1) (s : S)
    (t : Fin 2) : x (v382616 S r (o, v952775 s t)) * x (v382616 S r (o, den s t)) = 1 := by
  obtain ⟨h0, -, h2⟩ := w049327 hx o s
  rw [ho, one_pow] at h0 h2
  fin_cases t
  · simpa [v952775, den] using h0
  · simpa [v952775, den] using h2

private theorem w013453 {ω : w473788 ρ} {L : Type} [Field L] [Algebra k L] {x : Fin (dim S r + 1) → L}
    {o : Fin (r + 1)} (hx : (w911782 S ω).w402805 (v382616 S r (o, none)) x) (hΛ : ω.Λ o = ∅) :
    ω.w402805 o (fun l => x (v382616 S r (l, none))) := by
  refine ⟨hΛ, hx.2.1, fun i => ?_⟩
  simpa [eqns, aeval_rename, Function.comp_def] using hx.2.2 (.inr (.inl (i, none)))

theorem w411672 {ω : w473788 ρ} (h : ω.v862333) : (w911782 S ω).v862333 := by
  intro L _ _ o' x hx D hD
  obtain ⟨o, rfl, w122053⟩ := w156546 hx
  have hx1 := hx.2.1
  have hrel := w816215 hx.2.2 hx1
  have hDz : ∀ l, D (x (v382616 S r (l, none))) = 0 := by
    refine h L o _ (w013453 hx w122053) D fun a => ?_
    simpa [w663781 ω a o hx1] using hD (w945867 S ω.g (.inl a))
  have hnum : ∀ s t, D (x (v382616 S r (o, v952775 s t))) = 0 := by
    intro s t
    have h0 := hD (w945867 S ω.g (.inr (s, t)))
    rw [w895712 ω s t o hx1] at h0
    exact (mul_eq_zero.mp h0).resolve_left (right_ne_zero_of_mul_eq_one (hrel s t))
  have hden : ∀ s t, D (x (v382616 S r (o, den s t))) = 0 := by
    intro s t
    have h0 := congrArg D (hrel s t)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, hnum, smul_zero, add_zero, smul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (left_ne_zero_of_mul_eq_one (hrel s t))
  have hcol : ∀ κ, D (x (v382616 S r (o, κ))) = 0 := by
    rintro (_ | ⟨s, t⟩)
    · exact hDz o
    · fin_cases t
      · exact hnum s 0
      · exact hden s 0
      · exact hnum s 1
      · exact hden s 1
  intro j
  obtain ⟨⟨l, κ⟩, rfl⟩ := (v382616 S r).surjective j
  rw [w162934 hx.2.2 hx1 l κ, Derivation.leibniz, hDz, hcol, smul_zero, smul_zero, add_zero]

theorem w087225 {ω : w473788 ρ} (h : ω.v556251) : (w911782 S ω).v556251 := by
  intro L _ _ o' x hx a D D'
  obtain ⟨o, rfl, w122053⟩ := w156546 hx
  have hx1 := hx.2.1
  obtain ⟨e, rfl⟩ := (w945867 S ω.g).surjective a
  rcases e with a | ⟨s, t⟩
  · simp only [w663781 ω a o hx1]
    exact h L o _ (w013453 hx w122053) a D D'
  · have hrel := w816215 hx.2.2 hx1 s t
    simp only [w895712 ω s t o hx1]
    set v := x (v382616 S r (o, v952775 s t))
    set u := x (v382616 S r (o, den s t))
    have e1 := congrArg D hrel
    have e2 := congrArg D' hrel
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e1 e2
    rw [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    linear_combination (u * D' v) * e1 - (u * D v) * e2 - (D u * D' v - D' u * D v) * hrel

end w387988.w430892.w064250
