import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

theorem w723265 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ n))) := by
  refine (ZMod.isUnit_iff_coprime _ _).2 (Nat.Coprime.pow_right n ((Nat.coprime_primes q.2 P.2).2 ?_))
  exact fun e => h (Subtype.ext e.symm)

theorem w707226 : w305207 := by
  intro _ hframe A d n ι _ _ K dep τ a
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP w158248 E hE h hh
    have hF := (hframe ((P : ℕ) ^ n) a.q a.w892880 z E (w723265 w158248 n)).1 hE
    obtain ⟨κ₁, l, hz⟩ := (K.S.exact P hP).zeta
    have hfix : (fun α => w205776 h (w565990 a.q a.w892880 z E α)) = w565990 a.q a.w892880 z E := by
      funext α
      rcases α with ⟨β, _ | _⟩
      · funext ω
        show w205776 h (E (β, false)) ω + ((z (G.w036615.v153197 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * w205776 h (E (β, true)) ω =
          E (β, false) ω + ((z (G.w036615.v153197 β) : ℤ) : ZMod ((P : ℕ) ^ n)) * E (β, true) ω
        rw [hh, hh]
      · funext ω
        show ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.w892880 (G.w036615.v153197 β) * w205776 h (E (β, true)) ω =
          ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) ^ a.w892880 (G.w036615.v153197 β) * E (β, true) ω
        rw [hh]
    show ((A.res P).act.hom h).app Unit ((K.S.ζ' P (w565990 a.q a.w892880 z E) (G.wt dep s t)).step b) =
      (K.S.ζ' P (w565990 a.q a.w892880 z E) (G.wt dep s t)).step b
    rw [← w058570.w372066, ← w058570.v050755, hz.w163620 _ _ h hF, hfix]
  · intro P hP w158248 E hE h hh
    induction x with
    | atom i => exact hU i P hP w158248 E hE h hh
    | sup x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [v747052.Hom.w107827, ihx, ihy]
    | inf x y ihx ihy =>
      show ((A.res P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [v747052.Hom.w102243, ihx, ihy]

end w439130.E.w816080
