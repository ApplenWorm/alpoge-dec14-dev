import P.M02694
import P.M15203

set_option autoImplicit false
namespace w581521.w476154.w101995
open w581521.w527224

theorem w301269 : w811198 := fun _ ν K b r hp w173738 lt hK iso hb r1 => w408519.w301269 ν K b r hp w173738 lt hK iso hb r1
theorem w891295 {p : ℕ} [Fact p.Prime] (u : w245920.w938593 p) : u.v.ν p < 1 :=
  u.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))
theorem w670872 : w994896 := fun p _ u => by
  obtain ⟨g1, g2, w731638⟩ := w408519.w670872 u.v.ν u.K u.W u.v.w173738 (w891295 u) u.hW u.w619158
    (fun a ha h => (u.w420516.1 a ha h).trans_eq u.v.hp.2.symm) u.den
  have g : ∀ σ : w245920.w509195, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a := fun σ h =>
    (g1 σ h).imp fun τ t => ⟨⟨t.1, fun a ha => (t.2 a (isAlgebraic_algebraMap (⟨a, ha⟩ : u.K))).trans (h a ha),
      fun _ e => (Finset.notMem_empty _ e).elim⟩, t.2⟩
  refine ⟨g, fun z => ?_, w731638⟩
  obtain ⟨σ, s1, s2⟩ := g2 z
  exact (g σ s1).imp fun τ t => ⟨t.1, fun i ζ e => (t.2 ζ (s2 i ζ e).1).trans (s2 i ζ e).2⟩

end w581521.w476154.w101995
