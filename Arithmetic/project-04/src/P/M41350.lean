import P.M72662
import P.M32951
set_option autoImplicit false
noncomputable section

namespace w756626.K.w864303
open w399838 w399838.w419881 w399838.w060607 Set
attribute [local irreducible] w857491
variable {k K σ : Type} [Field k] [Field K] {g : ℕ}
theorem w690790 [CharZero K] [Uncountable K] : One fun x y : K => x = y := ⟨fun _ _ => sub_eq_zero.symm, fun 𝓓 h c n => by
  have f := (w274578 h).1
  have t : ∀ c ∉ w025910 𝓓, ∀ f ∈ 𝓓, f.eval c = 0 ↔ f = 0 := fun c n f m => ⟨fun e => by_contra fun o => n ⟨f, m, o, e⟩, fun e => by simp [e]⟩
  refine ⟨(w025910 𝓓)ᶜ, fun c' n' f m => (t c n f m).trans (t c' n' f m).symm, fun a => not_countable_univ
    (union_compl_self (w025910 𝓓) ▸ f.countable.union a), ?_⟩
  obtain ⟨_, ⟨m, a, rfl⟩, b⟩ := exists_mem_notMem_of_ncard_lt_ncard (t := Nat.cast '' (Finset.range ((w025910 𝓓).ncard + 1) : Set ℕ)) (by
    rw [ncard_image_of_injective _ Nat.cast_injective, ncard_coe_finset]; simp) f
  exact ⟨m, b, .inl ⟨m, by simpa [Nat.lt_succ_iff] using a, rfl⟩⟩⟩
theorem w505247 {x y : K} (h : w123946 g x) (h' : w123946 g y) : w123946 (ack 4 (g + 18)) (x - y) := by
  have l := w180749 4 (g + 2)
  have := w467931 (w758391 h (by omega)) (w722621 (w511838 (c := -1) (R := g + 2) (by simp; omega) (by omega)) (w758391 h' (by omega)) (by omega)) (by omega)
  rw [← Function.iterate_add_apply, Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
  exact w758391 this (w098987 _ _)
open MvPolynomial
theorem w789778 {P Q : MvPolynomial σ K} (h : v071449 g P) (h' : v071449 g Q) : v071449 (ack 4 (g + 18)) (P - Q) :=
  ⟨(totalDegree_sub P Q).trans ((max_le h.1 h'.1).trans (by have := lt_ack_right 4 (g + 18); omega)), fun m => by
    rw [coeff_sub]; exact w505247 (h.2 m) (h'.2 m)⟩
variable [Algebra k K]
theorem w174985 {c : k} : w123946 g (algebraMap k K c) ↔ w123946 g c := by
  simp only [w123946, Polynomial.aeval_algebraMap_apply, map_eq_zero]
theorem w888700 {P : MvPolynomial σ k} : v071449 g (map (algebraMap k K) P) ↔ v071449 g P := by
  simp only [v071449, coeff_map, w174985, totalDegree, support_map_of_injective _ (algebraMap k K).injective]
def co (K σ : Type) [Fintype σ] : v405338.ι K (σ → K) ≃ σ := Equiv.prodPUnit σ
theorem w201548 [Fintype σ] (z : σ → K) (P : MvPolynomial (v405338.ι K (σ → K)) k) : w399838.ev z (map (algebraMap k K) P) = aeval z (rename (co K σ) P) := by
  rw [w399838.ev, eval_map, aeval_rename]
  rfl
variable [IsAlgClosed k] [CharZero k]
theorem v485831 {c : K} (h : w123946 g c) : c ∈ range (algebraMap k K) := by
  obtain ⟨p, o, -, -, e⟩ := h
  exact (IsAlgClosed.splits (p.map (algebraMap ℤ k))).mem_range_of_isRoot ((Polynomial.map_ne_zero_iff (algebraMap ℤ k).injective_int).2 o)
    (by rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_map_algebraMap, e])
theorem v467982 {P : MvPolynomial σ K} (h : v071449 g P) : P ∈ range (map (algebraMap k K)) :=
  mem_range_map_iff_coeffs_subset.2 fun _ m => let ⟨n, _, e⟩ := mem_coeffs_iff.1 m; e ▸ v485831 (h.2 n)
end w756626.K.w864303
