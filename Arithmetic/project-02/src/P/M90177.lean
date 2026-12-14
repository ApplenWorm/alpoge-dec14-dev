import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w385464 : w560568 := by
  intro cl hK hSK w962639 w886360 w965514 w050874 k F _ _ _ _ X hg Q hS Δ hΔ o m i hm s hs hs0 P hP
  have w537204 := (hK k F X).2
  obtain ⟨inj, w995028, -⟩ := w962639 k F X hg Q
  obtain ⟨K0, -, unit, -⟩ := (hSK k F X hg Q).2 P hP
  have w471465 := (w886360 k F X hg Q Δ hΔ i).1
  have hg' : (2 : ℤ) ≤ w236986 k F := by exact_mod_cast hg
  have hι : Q.ι s ≠ 0 := (map_ne_zero_iff _ inj).2 hs0
  have reg : ∀ R, Q.w345138 R → ∀ t, R.v494659 0 (Q.ι t) := fun R hR t => w866021 (p := fun t => R.v494659 0 (Q.ι t))
    (fun u _ q _ => by simpa [Q.w457691] using R.w058150 cl.w633397 (R.w133803 cl.w041664 (Q.i u)) (hR q))
    (fun s s' h h' => by rw [map_add]; exact cl.w252861 _ _ R 0 _ _ h h') (w537175 t)
  have lift : ∀ (n : ℤ) (E : v211053 k F), ∀ t ∈ box (w169090 k E) (w169090 k E), w236986 k F + E.v957260 ≤ n * (2 * w236986 k F - 2) →
      Δ.v494659 i (Q.ι t) → Q.ι t ≠ 0 → ∃ s' ∈ w744042 X n n i, s' ≠ 0 ∧ P.v121985 (Q.ι s') = P.v121985 (Q.ι t) := by
    intro n E t ht hd h1 h2
    obtain ⟨η, hη, w458178⟩ := (w537204 (n • X.K + 0 - E)).2.2.2.1 (by rw [w670036, add_zero, w706039, cl.w350606]; omega)
    have mul : ∀ f ∈ w169090 k E, η * f ∈ X.R n 0 := fun f hf => by
      simpa only [sub_add_cancel, Frame.R] using (w537204 _).2.1 E η hη f hf
    have h3 : Q.j η ≠ 0 := by simpa using w458178
    have h4 : Q.i η ≠ 0 := by simpa using w458178
    refine ⟨η ⊗ₜ η * t, ⟨w580702 mul mul ht, (w471465 _).2 ?_⟩, fun h => ?_, ?_⟩
    · simpa only [map_mul, zero_add] using Δ.w058150 cl.w633397 (reg Δ hΔ.1 (η ⊗ₜ η)) h1
    · have := congrArg Q.ι h
      simp [Q.w457691, w458178, h2] at this
    · rw [map_mul, Q.w457691, mul_assoc, P.w107207 cl.w633397 cl.w041664 h4, cl.w633397 _ _ P _ _ h3 h2, unit,
        zero_add]
  have low := (P.w428718 hι).1 (reg P hP s)
  have high : P.v121985 (Q.ι s) ≤ 6 * w236986 k F - 6 := by
    obtain ⟨s', h1, h2, h3⟩ := lift 3 _ s hs.1 (by rw [w221478]; omega) ((w471465 _).1 hs.2) hι
    have := ((hK _ _ Q.Y).2 _).2.2.2.2.2.1 _ (w995028 3 s' (w570544 le_top le_rfl h1.1))
      ((map_ne_zero_iff _ inj).2 h2) {P}
    rw [Finset.sum_singleton, add_zero, w706039, cl.w350606, Q.w858492, Finsupp.smul_apply, K0, smul_zero, h3] at this
    omega
  refine ⟨⟨low, high⟩, lift 12 _ s hs.1 (by rw [w221478]; omega) ((w471465 _).1 hs.2) hι, fun w713276 => ?_⟩
  obtain ⟨tan, cross⟩ := w050874 k F X hg Q Δ hΔ
  obtain ⟨y, hy⟩ := cross P hP w713276
  obtain ⟨d, a, ha⟩ := hS y
  obtain ⟨a', A, hA⟩ := Q.w107538 d a ha.1
  have iter : ∀ n : ℕ, n ≤ P.v121985 (Q.ι s) → ∃ t ∈ box (w169090 k (.single o (m + n) + .single y (2 * n)))
      (w169090 k (.single o (m + n) + .single y (2 * n))),
        Δ.v494659 i (Q.ι t) ∧ Q.ι t ≠ 0 ∧ P.v121985 (Q.ι t) = P.v121985 (Q.ι s) - n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, by simpa using hs.1, (w471465 _).1 hs.2, hι, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t', ht', e⟩ := w965514 k F X hg Q o y d a a' A ha hA _ _ t ht
      obtain ⟨h4, h5⟩ := hy d a a' A ha hA (Q.ι t) (by omega)
      refine ⟨t', ?_, e ▸ tan a a' A hA _ _ h1, e ▸ h4, by rw [e]; omega⟩
      simpa only [Nat.cast_succ, mul_add, mul_one, add_assoc] using ht'
  obtain ⟨t, ht, h1, h2, h3⟩ := iter (P.v121985 (Q.ι s)).toNat (by omega)
  obtain ⟨s', h4, h5, w911673⟩ := lift 12 _ t ht (by rw [w763942, w221478, w221478]; omega) h1 h2
  exact ⟨s', h4, h5, by omega⟩

end w439130.w902588.v878938
