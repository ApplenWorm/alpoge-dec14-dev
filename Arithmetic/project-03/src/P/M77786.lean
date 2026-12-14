module

public import Mathlib

@[expose] public section

open Finset
namespace w357961.v174784.w631040

variable {K A B : Type*} [Fintype K] [Fintype A] [DecidableEq A] {k : ℕ}

def w089917 (k : ℕ) (ω : K → A) : Prop := ∀ a, #{i | ω i = a} * Fintype.card A = k

omit [Fintype A] in
theorem w697142 (ω : K → A) (σ : Equiv.Perm K) (a : A) : #{i | ω (σ i) = a} = #{i | ω i = a} :=
  card_equiv σ (by simp)

theorem w089917.w651775 {ω : K → A} (h : w089917 k ω) (σ : Equiv.Perm K) : w089917 k fun i => ω (σ i) :=
  fun a => by rw [w697142, h a]

theorem w089917.w892979 {ω : K → A} (h : w089917 k ω) (τ : Equiv.Perm A) : w089917 k fun i => τ (ω i) :=
  fun a => by simpa only [Equiv.eq_symm_apply] using h (τ.symm a)

theorem w089917.w747875 {ω ω' : K → A} (h : w089917 k ω) (h' : w089917 k ω') :
    ∃ σ : Equiv.Perm K, ∀ i, ω (σ i) = ω' i := by
  have hc (a : A) : Fintype.card {i // ω' i = a} = Fintype.card {i // ω i = a} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact Nat.eq_of_mul_eq_mul_right (Fintype.card_pos_iff.2 ⟨a⟩) ((h' a).trans (h a).symm)
  exact ⟨Equiv.ofFiberEquiv fun a => Fintype.equivOfCardEq (hc a), Equiv.ofFiberEquiv_map _⟩

theorem w558600 {m : ℕ} (hk : Fintype.card K = m * Fintype.card A) :
    ∃ ω : K → A, w089917 (Fintype.card K) ω := by
  classical
  let e : K ≃ Fin m × A := Fintype.equivOfCardEq (by simp [hk])
  refine ⟨fun i => (e i).2, fun a => ?_⟩
  have : #{i | (e i).2 = a} = #((univ : Finset (Fin m)) ×ˢ ({a} : Finset A)) :=
    card_equiv e fun i => by simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton]
  simp [this, hk]

theorem w089917.v201049 {R : Type*} [CommSemiring R] {ω : K → A} (h : w089917 k ω) (f : A → R) :
    (∑ i, f (ω i)) * Fintype.card A = k * ∑ a, f a := by
  rw [← sum_fiberwise univ ω, Finset.sum_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (g := fun _ => f a) fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, ← h a]
  push_cast
  ring

theorem w089917.map [Nonempty A] [Fintype B] [DecidableEq B] {ω : K → A} (h : w089917 k ω) {r : A → B}
    (hr : w089917 (Fintype.card A) r) : w089917 k fun i => r (ω i) := fun b => by
  have h₁ := h.v201049 fun a => if r a = b then 1 else 0
  simp only [sum_boole, Nat.cast_id] at h₁
  refine Nat.eq_of_mul_eq_mul_right (Fintype.card_pos (α := A)) ?_
  rw [mul_right_comm, h₁, mul_assoc, hr b]

theorem w859320 {r : K → A} (h : ∀ a a', #{i | r i = a} = #{i | r i = a'}) :
    w089917 (Fintype.card K) r := fun a => by
  rw [← card_univ (α := K), card_eq_sum_card_fiberwise (f := r) (s := univ) (t := univ) (by simp),
    sum_congr rfl fun a' _ => h a' a, sum_const, card_univ, smul_eq_mul, mul_comm]

theorem w657206 {N : Type*} [DecidableEq N] {I J : Finset N} (h : I ⊆ J) (X : N → Type*)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] :
    w089917 (Fintype.card ((n : J) → X n)) fun (b : (n : J) → X n) (n : I) => b ⟨n, h n.2⟩ := by
  let put (a : (n : I) → X n) (b : (n : J) → X n) : (n : J) → X n :=
    fun n => if hn : n.1 ∈ I then a ⟨n, hn⟩ else b n
  have hres (a b) : (fun n : I => put a b ⟨n, h n.2⟩) = a := funext fun n => dite_eq_left n.2
  have w446239 (a' b) : put (fun n : I => b ⟨n, h n.2⟩) (put a' b) = b := funext fun n => by
    by_cases hn : n.1 ∈ I <;> simp [put, hn]
  refine w859320 fun a a' => card_nbij' (put a') (put a) ?_ ?_ ?_ ?_
  · exact fun b _ => by simpa using hres a' b
  · exact fun b _ => by simpa using hres a b
  · intro b hb
    obtain rfl : _ = a := by simpa using hb
    exact w446239 a' b
  · intro b hb
    obtain rfl : _ = a' := by simpa using hb
    exact w446239 a b

end w357961.v174784.w631040
