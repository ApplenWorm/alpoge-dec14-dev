import Mathlib
import P.M61274
import P.M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.C

namespace w066518

theorem w889561 (w513829 : w099071.J.w834119) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : w895908 x i k) :
    w390237 x i k ∨ (i ≠ k ∧ w390237 x i i ∧ w390237 x k k) := by
  unfold w895908 at h
  by_cases hik : i = k
  · left
    unfold w390237
    rw [if_pos hik] at h ⊢
    exact h
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h
    by_cases hc : w974330 (x i)
    · right
      refine ⟨hik, ?_, ?_⟩
      · unfold w390237
        rw [if_pos rfl]
        exact hc
      · unfold w390237
        rw [if_pos rfl]
        exact (w513829 N _ _ hN).1 hc
    · left
      unfold w390237
      rw [if_neg hik]
      exact ⟨hc, N, hN⟩

def w882505 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (t : Fin n × Fin n × Fin n × Fin n) : Set (Fin n → ℂ) :=
  {x | x ∈ w687955 p ∧ s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2) ∧ w390237 x t.1 t.2.1 ∧
    w390237 x t.2.2.1 t.2.2.2}

theorem w917459 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    {p : Ideal (MvPolynomial (Fin n) K)} (h : w248628 p) (T : Finset (Fin n)) :
    w534286 T p :=
  ⟨fun i _ c hc => h.1 i c hc, fun i _ k _ N hik => h.2 i k N hik⟩

theorem w543012 {n : ℕ} {a b : Fin n} (h : a ≠ b) : s(a, a) ≠ s(b, b) := by
  intro he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

end w066518

open w066518 in
theorem w174347 (hC : w811879) (w513829 : w099071.J.w834119) : w806327 := by
  intro A B hA hU K _ _ _ n p hp hdim w790653
  have hfin : ∀ t : Fin n × Fin n × Fin n × Fin n, (w882505 p t).Finite := by
    intro t
    by_cases w713276 : s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    · exact (hC A B hA hU K n p hp (le_of_eq hdim) t.1 t.2.1 t.2.2.1 t.2.2.2 w713276
        (w917459 w790653 _)).subset (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩)
    · exact Set.finite_empty.subset (fun x hx => (w713276 hx.2.1).elim)
  refine (Set.finite_iUnion hfin).subset ?_
  rintro x ⟨hx, i, k, i', k', w713276, h1, h2⟩
  rw [Set.mem_iUnion]
  rcases w889561 w513829 h1 with g1 | ⟨hik, ga, gb⟩
  · rcases w889561 w513829 h2 with g2 | ⟨hik', w362906, gb'⟩
    · exact ⟨(i, k, i', k'), hx, w713276, g1, g2⟩
    · exact ⟨(i', i', k', k'), hx, w543012 hik', w362906, gb'⟩
  · exact ⟨(i, i, k, k), hx, w543012 hik, ga, gb⟩

theorem w738757 : w301649 := fun hC w513829 => w174347 hC w513829

theorem w409341 (hC : w811879) : w806327 := w174347 hC w099071.J.w546346

end w099071.C
