import P.M32383
import P.M27405
import P.M48642
import P.M75423

set_option autoImplicit false
namespace w581521.w441269.T
open Matrix Finset w581521.Lie w581521.LT
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {x y z : w719592 r}

theorem w026783 (x : w719592 r) (i : Fin r) : w464435 A x (x - A *ᵥ Pi.single i (x i)) :=
  ⟨_, w038703.z.s 0 i, by rw [zero_vecMul, sub_zero, zero_add]⟩
theorem w437257 (a : w464435 A x y) (b : w464435 A y z) : w464435 A x z := by
  obtain ⟨m, o, rfl⟩ := a
  obtain ⟨m', o', rfl⟩ := b
  refine ⟨m + m', ?_, by rw [mulVec_add, sub_sub]⟩
  induction o' with
  | z => rwa [add_zero]
  | s k i _ h => rw [← add_assoc, sub_sub, ← vecMul_transpose, ← add_vecMul]; exact h.s _ i
theorem v513519 : w251936 := fun r A 𝓜 w133764 sym l m z => by
  obtain ⟨N, w530770⟩ := w399549 w133764 sym
  have h : w053045 A := ⟨sym, w133764.two, w133764.neg, w530770.pos, by simpa using l, fun S _ n c =>
    coe_eq_univ.1 (w133764.con S n fun i a j => c i a j (mem_univ j))⟩
  have m768693 : ∀ μ ∈ 𝓜, v327689 A μ := fun μ a v q => m μ a v (w530770.w156056 q.1)
  suffices w442759 A 𝓜 by
    obtain ⟨e, f, a, t⟩ := this
    refine ⟨e, f, fun μ k => (h.v382633 e).w554853 (fun x => ⟨0, .z, by rw [mulVec_zero, sub_zero]⟩) (fun x _ i => w437257 (w026783 x i))
      (fun x y i p => ?_) ((m768693 μ k).v382633 e) ?_ (a μ k), t⟩
    · convert w437257 p (w026783 _ i) using 1
      rw [sub_sub, ← mulVec_add, ← Pi.single_add, Pi.sub_apply, show (A.submatrix e e *ᵥ Pi.single i (y i)) i = 2 * y i from
        (dotProduct_single _ _ _).trans (congrArg (· * _) (w133764.two _)), show y i + (y i - 2 * y i) = 0 by ring, Pi.single_zero,
        mulVec_zero, sub_zero]
    obtain ⟨_, _, _, _, _, _, t⟩ := t
    exact (t.mu _ ⟨μ, k, rfl⟩).1
  have k : ∀ {n} {X : Matrix (Fin n) (Fin n) ℤ}, Is A X →
      (∀ {𝓝}, w053045 X → (∀ μ ∈ 𝓝, v327689 X μ) → (∃ x ∈ 𝓝, x ≠ 0) → w442759 X 𝓝) → w442759 A 𝓜 := fun ⟨e, q⟩ t => by
    obtain rfl := Fin.equiv_iff_eq.1 ⟨e⟩
    subst q
    obtain ⟨x, a, d⟩ := z
    exact w200422 e.symm (t (h.v382633 _) (Set.forall_mem_image.2 fun x a => (m768693 x a).v382633 _)
      ⟨_, ⟨x, a, rfl⟩, fun o => d (funext fun i => by simpa using congrFun o (e i))⟩)
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 + 1 := ⟨r - 2, by omega⟩
  rcases w144260 _ A w133764 with q | q | q | ⟨l, q⟩ | q | q | q | q | q
  · exact k q w591327
  · exact k q fun h => (w620480 h).elim
  · exact k q fun h => (w307683 h).elim
  · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    exact k q w480511
  exacts [k q w706620, k q w563376, k q w102497, k q fun h => absurd h.sym (by decide), k q fun h => absurd h.sym (by decide)]

end w581521.w441269.T
