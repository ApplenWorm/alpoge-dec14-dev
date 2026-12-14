import P.M67198
import P.M56570

namespace w439130.w906888
open w357961

theorem w928681 (A : v746865) (P : Nat.Primes) :
    ∃ r : v760493 A.tow058570 (A.w546284 P) (w637941 P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (w637941 P)) (S : A.M.Sub ι),
      w322504.w553964 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) = w322504.w553964 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := w074383 (K' := w637941 P) (w977193 (ZMod P) (w488772 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def w656312 (A : v746865) (P : Nat.Primes) : v760493 A.tow058570 (A.w546284 P) (w637941 P) :=
  (w928681 A P).choose

noncomputable def _root_.w357961.v746865.w905805 (A : v746865) : v746865 :=
  { A with
    res := fun P => (w656312 A P).res
    red := fun P => (w656312 A P).red
    w884336 := fun P => (w656312 A P).w884336
    w391139 := fun P => (w656312 A P).w391139
    w009409 := fun P => (w656312 A P).w009409
    w099784 := fun P => (w656312 A P).w099784
    w738573 := fun P => (w656312 A P).w738573 }

theorem w391135 (A : v746865) : w347031 A.w905805 :=
  fun P _ _ _ _ t S => (w928681 A P).choose_spec t S

def _root_.w357961.v622112.w905805 {A : v746865} (d : v622112 A) : v622112 A.w905805 :=
  { d with }

theorem w487609 : w963912 := fun ⟨A⟩ => ⟨A.w905805, w391135 A⟩

end w439130.w906888
