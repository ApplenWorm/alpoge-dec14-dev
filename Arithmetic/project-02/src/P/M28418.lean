import P.M09808
import P.M44677

noncomputable section

namespace w439130.w902588.Pair.w096886

open Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem w826900 {ν : w267866 L t → V → ℝ≥0} {W : Submodule Ω V} (h : w092911 ν W) :
    FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -⟩ := h
  subst hs
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem w836453 {ν : w267866 L t → V → ℝ≥0} {W : Submodule Ω V} [FiniteDimensional Ω W] {a ε : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hW : ∀ W' ≤ W, w180682 ν W' ≤ 0) :
    ∃ U ≤ W, a * (finrank Ω W - finrank Ω U : ℝ) ≤ ε - w180682 ν W ∧ w961709 ν U (a + ε) := by
  set S : Set ℝ := {x | ∃ U ≤ W, x = w180682 ν U + a * finrank Ω U}
  have w713276 : S.Nonempty := ⟨_, W, le_rfl, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨a * finrank Ω W, ?_⟩
    rintro x ⟨U, hU, rfl⟩
    have h1 := hW U hU
    have h2 : (finrank Ω U : ℝ) ≤ finrank Ω W := by exact_mod_cast Submodule.finrank_mono hU
    nlinarith
  have hmax : ∀ U' ≤ W, w180682 ν U' + a * finrank Ω U' ≤ sSup S := fun U' hU' =>
    le_csSup hbdd ⟨U', hU', rfl⟩
  obtain ⟨x, ⟨U, hU, rfl⟩, hx⟩ := exists_lt_of_lt_csSup w713276 (sub_lt_self (sSup S) hε)
  refine ⟨U, hU, ?_, ?_⟩
  · have h1 := hmax W le_rfl
    have h2 := hW U hU
    linarith
  · intro U' hU'
    have h1 := hmax U' (hU'.trans hU)
    have : FiniteDimensional Ω U := Submodule.finiteDimensional_of_le hU
    by_cases heq : finrank Ω U' = finrank Ω U
    · have : U' = U := Submodule.eq_of_le_of_finrank_eq hU' heq
      subst this
      simp
    · have hle : finrank Ω U' ≤ finrank Ω U := Submodule.finrank_mono hU'
      have hlt : (finrank Ω U' : ℝ) + 1 ≤ finrank Ω U := by exact_mod_cast lt_of_le_of_ne hle heq
      nlinarith

theorem w007182 (ν : V → ℝ≥0) : ∀ (n : ℕ) (e : Fin n → V), n = 0 → w907786 Ω ν e = 1 := by
  rintro n e rfl
  simp [w907786]

theorem w390442 (hA : w900823) (hB : v696127 L t) (ν : w267866 L t → V → ℝ≥0) :
    w180682 ν (⊥ : Submodule Ω V) = 0 := by
  have hM := hA.mean L Ω t hB
  have h : (fun b : w267866 L t => w553964 (w907786 Ω (ν b) (v929462 (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [w007182 _ _ _ (finrank_bot Ω V), w094607]
    rfl
  unfold w180682
  rw [h]
  exact hM.w327158.v665726

theorem w913229 (hA : w900823) (hB : v696127 L t) {ν ν' : w267866 L t → V → ℝ≥0} {W : Submodule Ω V}
    {a : ℝ} (hν : w092911 ν W) (hν' : w092911 ν' W) (hle : ∀ b, ∀ v ∈ W, ν' b v ≤ ν b v) (hN : w961709 ν W a) :
    w961709 ν' W a := by
  have hD := hA.degree L Ω t hB V V V
  have hM := hA.mean L Ω t hB
  intro W' hW'
  have hsub := hN W' hW'
  obtain ⟨s1, e1⟩ := hD.drop_eq ν ν' W hν hν'
  obtain ⟨s2, e2⟩ := hD.drop_eq ν ν' W' (hD.sub ν W W' hν hW') (hD.sub ν' W W' hν' hW')
  have hmono : v463997 (fun b => drop (ν b) (ν' b) W) ≤ v463997 (fun b => drop (ν b) (ν' b) W') := by
    refine hM.w327158.mono hM.both s1 s2 fun b => ?_
    have h := (hA.norm Ω V V b.1).w028512 (ν b) (ν' b) W W' 1 (hν.1 b) (hν'.1 b) hW' one_pos
      (fun v w573381 => by rw [one_mul]; exact hle b v w573381)
    simpa [w094607] using h
  linarith

theorem w812521 (hA : w900823) (hB : v696127 L t) {ν : w267866 L t → V → ℝ≥0} {W : Submodule Ω V}
    (hν : w092911 ν W) {a : ℝ} (h : ∀ v ∈ W, v ≠ 0 → w525959 ν v ≤ a) : w180682 ν W ≤ finrank Ω W * a := by
  have hD := hA.degree L Ω t hB V V V
  have := w826900 hν
  by_cases hW : W = ⊥
  · subst hW
    rw [w390442 hA hB, finrank_bot]
    simp
  · have hpos : (0 : ℝ) < finrank Ω W := by
      exact_mod_cast Nat.pos_of_ne_zero fun h0 => hW (Submodule.finrank_eq_zero.mp h0)
    have key : ∀ ε : ℝ, 0 < ε → w180682 ν W / finrank Ω W ≤ a + ε := by
      intro ε hε
      obtain ⟨v, w573381, w961853, hlv⟩ := hD.small ν W ε hν hW hε
      linarith [h v w573381 w961853]
    have h2 : w180682 ν W / finrank Ω W ≤ a := le_of_forall_pos_le_add key
    rwa [div_le_iff₀ hpos, mul_comm] at h2

end w439130.w902588.Pair.w096886
