module
public import P.M67757

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module w351061 Polynomial IntermediateField w563048.V w655421
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {hT : w177396} {s : w119141} {d : ℕ} {Ω : Type}

theorem w084521.w386029 (hs : s.w026923) (V : w084521 hT s d Ω) {U w622650 q w389306 : V.v276569}
    (hU : U * w622650 = 1) (hq : q * w389306 = 1) :
    ∃ b : w201712 s V.v276569, b.U = U ∧ b.w622650 = w622650 ∧ b.q = q ∧ b.w389306 = w389306 ∧
      ∀ o, (V.C o).w200862 (V.f o) (b.w560990 (V.v080867 o)) := by
  classical
  obtain ⟨x, y, w925012, t, W, w359813, w061005, w620509, hG, hπ, w107972, w846707, w703229, w292249, w900683⟩ := V.w066877 hs
  let b₀ : w201712 s V.v276569 := ⟨x, y, w925012, U, w622650, q, w389306, 0, 0, 0, 0⟩
  choose Uc D hD hUc using V.w760200 b₀ hG hπ w061005
  choose l hl using fun η => w314732.w928793 (D η) (hD η)
  have key : ∀ η, b₀.w399135 (s.w702092 η) ∣
      (Polynomial.C (Polynomial.C (b₀.v200100 η)) * b₀.w611455 η * Uc η) *
        (derivative (b₀.w399135 (s.w702092 η)) ^ s.σ.w095456 * Polynomial.C (derivative (b₀.w418377 η))) -
      Polynomial.C (Polynomial.C (b₀.v200100 η)) * b₀.w611455 η * Polynomial.C ((D η).comp (b₀.w393044 η)) :=
    fun η => by
      have := (hUc η).mul_left (Polynomial.C (Polynomial.C (b₀.v200100 η)) * b₀.w611455 η)
      convert this using 1
      ring
  let b : w201712 s V.v276569 := ⟨x, y, w925012, U, w622650, q, w389306,
    fun η => Polynomial.C (Polynomial.C (b₀.v200100 η)) * b₀.w611455 η * Uc η, D, l, fun η => (D η).natDegree⟩
  have w632393 : b.w776169 := ⟨w359813, w061005, w620509, hU, hq, hl, key⟩
  refine ⟨b, rfl, rfl, rfl, rfl, fun o => ⟨w632393.map (V.v080867 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨t o, w846707 o, fun c c' j => ?_⟩⟩⟩
  · exact (w201712.w034425 _ _ c).trans (hG c o)
  · exact (w609803.w926879 _ _).trans (hπ o)
  · exact funext fun i => w107972 o i
  · have h := w900683 o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.w028586, w703229] at h
    rw [w201712.w376797]
    exact h
  · have h := w900683 o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.w215328.ne c' j l hl
    rw [s.σ.w778034, w292249] at h
    rw [w201712.w376797]
    exact h

end w439130.w250134
