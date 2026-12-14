module
public import P.M93831
public import P.M68732
public import P.M94857
public import P.M52599
public import P.M62551
public import P.M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w265235

open w883580 w357961 w357961.w080701 w903466 w357961.w080701.w063112

theorem w063303 {w : w883580.w178017} {sc : w816080} {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ}
    [∀ α, NeZero (q α)] (N : ℕ) {a : τ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (q α) (a α))
    (X : w131897 → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : w369767 X) :
    (w889322.v361912 fun _ : Fin N => w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o i α => X o (α, i)) =
      w.w300709 N J (fun k ω => X ω k) := by
  obtain ⟨hU, hI⟩ := (w834876 (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : τ × Fin N, w521195 ((J k.1).tow223076.tow889322.Y fun ω => X ω k) ∧
      v050344 (fun ω => X ω k) ((J k.1).tow223076.tow889322.Y fun ω => X ω k) := fun k =>
    ⟨w755866 w.A.prod ((J k.1).tow223076.tow889322.mean _ (hU k)), (J k.1).tow223076.tow889322.fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := w525773 hI hx
  have hp := hK.w010747 hmem
  have hc := hK.w132189 (s := Finset.univ) (t := Finset.univ)
    (u := fun (α : τ) (i : Fin N) => (J α).tow223076.tow889322.Y fun ω => X ω (α, i))
    (fun α _ i _ => hmem (α, i))
  exact (hp.trans hc).symm

end w920300.v468098.w167928.w265235

end
