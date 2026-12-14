module
public import P.M51548

@[expose] public section

namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v126221

private theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  unfold w854558 w536890 at hx ⊢
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem w679661 (above : w325260) (closure : w836347) (sizes : w797885)
    (indep : w105980) (w283887 : w757657) (deriv : w642516) (w947678 : w499161)
    (basis : w653097) (w667821 : w016207) (w873206 : Field.v386368.w377997) :
    w236859 := by
  intro dual lift etale G G' hL w727006 X g τ _ ω S c hX hτ hS w589554
  obtain ⟨w552858, hT, a, ha⟩ := w589554
  have hp : ∀ k, X.y k ∈ X.z.A := by
    rintro (k | i)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  obtain ⟨K', _, _, x', z', hloc, w107972, hx', heq, hind, htop⟩ :=
    lift X.K ℚ (Fin X.m ⊕ Fin X.s) (S.γ ⊕ τ) X.z X.y (w799342 X S a) (w190533 X S a) (Sum.elim c ω) hp
      (closure X g hX) (above X τ ω S c a w552858 hT ha)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap X.K K').injective
  have hs : X.s ≤ g := by
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨hU, w264725⟩ := sizes etale G w727006.2.2.2.2.2.2.2.2.2.1 X g τ ω S c a K' x' z' (by omega) hS w552858 hT ha
    w107972 hx' heq
  have w759487 : ∀ b, 3 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hL.1.2 b
    nlinarith
  have w974735 : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (by have := w759487 (G^[m] b); omega)
  have hle : G (3 * g) ≤ G' g :=
    calc G (3 * g) ≤ G^[2] g := hL.1.1 (by have := w759487 g; simpa using this)
      _ ≤ G^[97] (G^[2] g) := w974735 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := hL.2 g
  have w376869 : 8 * g ≤ G' g := by have := w759487 (3 * g); omega
  have hb := basis w873206 indep w283887 w947678 X g (G' g) τ S a K' x' hX hT (fun k => (ha k).1) heq hind htop
    (fun j => w968506 hle (hU j)) (fun l => w968506 hle (w264725 l))
  exact w667821 dual indep deriv w947678 X g (G' g) τ ω S c a K' x' z' hX hτ hS w376869 hT ha hloc w107972 hx' heq hind htop
    (fun l => w968506 hle (w264725 l)) hb

end w439130.v262029.w374723.w838338
