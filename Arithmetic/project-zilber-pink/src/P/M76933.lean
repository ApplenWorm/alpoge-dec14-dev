module

public import P.M22201

@[expose] public section


open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def w476846 (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ w356815 ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem w356815.w077417 [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : w356815 ((c : ℚ) • S) S := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact w356815.v121055 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by
    simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem w476846.v207317 (h : w476846 H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact le_trans (by exact_mod_cast hq) hH

theorem w356815.w273642 (h : w356815 S T) (hH : 1 ≤ H) : w476846 H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem v949032.w097677 [Nonempty V] (h : v949032 S T) : ∃ H, w476846 H S T := by
  obtain ⟨q, hq, h⟩ := h.w008011
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by rwa [Nat.cast_pow]⟩

theorem w476846.mono (h : w476846 H S T) (hH : H ≤ H') : w476846 H' S T := by
  obtain ⟨q, hq, w837062, h⟩ := h
  exact ⟨q, hq, w837062.trans hH, h⟩

protected theorem w476846.trans (h : w476846 H S T) (h' : w476846 H' T U) : w476846 (H * H') S U := by
  obtain ⟨q, hq, hH, A, hA⟩ := h
  obtain ⟨q', hq', w837062, h'⟩ := h'
  have h1 : w356815 ((q' : ℚ) • (q : ℚ) • S) ((q' : ℚ) • T) :=
    ⟨A, fun x => by rw [Pi.smul_apply, hA x, w524088, Pi.smul_apply]⟩
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH w837062 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · simpa [smul_smul, mul_comm] using h1.trans h'

theorem w476846.w125422 (h : w476846 H S T) (h' : w356815 T U) : w476846 H S U := by
  simpa using h.trans (h'.w273642 le_rfl)

theorem w356815.w214213 (h : w356815 S T) (h' : w476846 H T U) : w476846 H S U := by
  simpa using (h.w273642 le_rfl).trans h'

protected theorem w476846.w595371 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : w476846 H S T) (h' : w476846 H' S' T') :
    w476846 (H * H') (w595371 S S') (w595371 T T') := by
  obtain ⟨q, hq, hH, h⟩ := h
  obtain ⟨q', hq', w837062, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH w837062 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · convert w356815.w595371 h h' using 1
    funext z
    simp [w595371]
    ring

protected theorem w476846.w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    {H : ι → ℝ} (h : ∀ i, w476846 (H i) (S i) (T i)) :
    w476846 (∏ i, H i) (w127807 S) (w127807 T) := by
  choose q hq hH h using h
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hH i
  · convert w356815.w127807 h using 1
    funext z
    simp [w127807, Finset.prod_mul_distrib]

protected theorem w476846.w857491 (h : w476846 H S T) (n : ℕ) : w476846 (H ^ n) (w857491 n S) (w857491 n T) := by
  have := w476846.w127807 (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

theorem w476846.w423846 [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H)
    {m n : ℕ} (h : m ≤ n) : w476846 (H ^ (n - m)) (w857491 m T) (w857491 n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h0
  obtain ⟨t, ht⟩ := hT y
  have w846707 : t ≠ 0 := by rintro rfl; simp [ht] at hy
  have w483813 : w356815 ((t : ℚ) ^ k • w857491 m T) (w595371 (w857491 m T) (w857491 k T)) :=
    w356815.sub' (fun v z => (z, fun _ => y v)) fun x => by simp [w595371, w857491, ht, mul_comm]
  have e : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
    rw [← Int.cast_pow, ← Int.cast_mul, ← mul_pow, Int.sign_mul_self_eq_natAbs]
    norm_cast
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.mpr w846707) k, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by simpa [ht] using hH y) k
  · rw [← e, ← smul_smul]
    exact (w356815.w077417 _ _).trans (w483813.trans (w571527 T m k).2)

theorem w226693 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (B : ∀ v, X v → A × Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    w488702 B (w595371 (w472680 (A := A) univ) T) x = ∑ a, w488702 (fun v x y => B v x (a, y)) T x := by
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [w488702, w595371]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p v => (p.1, p.2 v)) ?_ _ _ ?_ fun p => ?_
  · intro p p' hp
    exact Prod.ext (congrArg Prod.fst (congrFun hp o) :)
      (funext fun v => (congrArg Prod.snd (congrFun hp v) :))
  · intro z hz
    have hc : ¬∀ u ∈ univ, ∀ v ∈ univ, (z u).1 = (z v).1 := fun w264725 => hz ⟨((z o).1,
      fun v => (z v).2), funext fun v => Prod.ext (w264725 o (mem_univ _) v (mem_univ _)) rfl⟩
    simp only [w472680, hc, ite_false, zero_mul, mul_zero]
  · simp [w472680]

theorem w356815.v378646 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : w356815 S (w595371 (w472680 (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, w356815 (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => w488702 (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB x, w226693, Finset.sum_apply]

end w357961
