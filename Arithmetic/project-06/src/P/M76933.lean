module

public import P.M22201

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def w476846 (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ w356815 ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem w356815.w462077 (h : w356815 S T) (c : ℚ) : w356815 (c • S) (c • T) := by
  obtain ⟨A, hA⟩ := h
  exact ⟨A, fun x => by rw [w524088, Pi.smul_apply, Pi.smul_apply, hA]⟩

theorem w356815.w077417 [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : w356815 ((c : ℚ) • S) S := by
  obtain ⟨u⟩ := ‹Nonempty V›
  refine w356815.v121055 (fun v _ => if v = u then c else 1) (fun _ x => x) fun x => ?_
  simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem w476846.v207317 (h : w476846 H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact (Nat.one_le_cast.2 hq).trans hH

theorem w356815.w273642 (h : w356815 S T) (hH : 1 ≤ H) : w476846 H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem v949032.w097677 [Nonempty V] (h : v949032 S T) : ∃ H, w476846 H S T := by
  obtain ⟨q, hq, h⟩ := h.w008011
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by simpa using h⟩

theorem w476846.mono (h : w476846 H S T) (hH : H ≤ H') : w476846 H' S T :=
  let ⟨q, hq, w006533, h⟩ := h
  ⟨q, hq, w006533.trans hH, h⟩

protected theorem w476846.trans (h : w476846 H S T) (h' : w476846 H' T U) : w476846 (H * H') S U := by
  obtain ⟨q, hq, w006533, h⟩ := h
  obtain ⟨q', hq', w406366, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul w006533 w406366 (by positivity) ((Nat.cast_nonneg q).trans w006533)
  · have := (h.w462077 q').trans h'
    rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this

theorem w476846.w125422 (h : w476846 H S T) (h' : w356815 T U) : w476846 H S U := by
  simpa using h.trans (h'.w273642 le_rfl)

theorem w356815.w214213 (h : w356815 S T) (h' : w476846 H T U) : w476846 H S U := by
  simpa using (h.w273642 le_rfl).trans h'

protected theorem w476846.w595371 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ}
    (h : w476846 H S T) (h' : w476846 H' S' T') : w476846 (H * H') (w595371 S S') (w595371 T T') := by
  obtain ⟨q, hq, w006533, h⟩ := h
  obtain ⟨q', hq', w406366, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul w006533 w406366 (by positivity) ((Nat.cast_nonneg q).trans w006533)
  · convert h.w595371 h' using 1
    funext z
    simp only [w595371, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    ring

protected theorem w476846.w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type} [∀ i v, Fintype (Y i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ} {H : ι → ℝ} (h : ∀ i, w476846 (H i) (S i) (T i)) :
    w476846 (∏ i, H i) (w127807 S) (w127807 T) := by
  choose q hq w006533 h using h
  refine ⟨∏ i, q i, prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => w006533 i
  · convert w356815.w127807 h using 1
    funext z
    simp [w127807, prod_mul_distrib]

protected theorem w476846.w857491 (h : w476846 H S T) (n : ℕ) : w476846 (H ^ n) (w857491 n S) (w857491 n T) := by
  simpa [w591188] using w476846.w127807 (ι := Fin n) (X := fun _ => X) (Y := fun _ => Y) (H := fun _ => H) fun _ => h

theorem w476846.w423846 [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H) {m n : ℕ}
    (h : m ≤ n) : w476846 (H ^ (n - m)) (w857491 m T) (w857491 n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  obtain ⟨t, ht⟩ := hT y
  have w846707 : t ≠ 0 := by
    rintro rfl
    exact hy (by simpa using ht)
  have w175679 : (t.natAbs : ℝ) ≤ H := by simpa [ht] using hH y
  rw [Nat.add_sub_cancel_left]
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.2 w846707) k, ?_, ?_⟩
  · push_cast
    exact pow_le_pow_left₀ (by positivity) w175679 k
  · have h1 : w356815 ((t : ℚ) ^ k • w857491 m T) (w595371 (w857491 m T) (w857491 k T)) :=
      w356815.sub' (fun v x => (x, fun _ => y v)) fun x => by simp [w595371, w857491, ht, mul_comm]
    have h2 := ((w356815.w077417 (t.sign ^ k) _).trans h1).trans (w571527 T m k).2
    have h3 : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
      rw [Int.cast_pow, ← mul_pow, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, Nat.cast_pow]
    rwa [smul_smul, h3] at h2

theorem w226693 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] (B : ∀ v, X v → A × Y v → ℚ)
    (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    w488702 B (w595371 (w472680 (A := A) univ) T) x = ∑ a, w488702 (fun v x y => B v x (a, y)) T x := by
  obtain ⟨u⟩ := ‹Nonempty V›
  simp only [w488702]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p : A × ∀ v, Y v => fun v => (p.1, p.2 v)) ?_ _ _ ?_ ?_
  · rintro ⟨a, y⟩ ⟨a', y'⟩ h
    have h' : ∀ v, a = a' ∧ y v = y' v := fun v => Prod.ext_iff.1 (congrFun h v)
    exact Prod.ext (h' u).1 (funext fun v => (h' v).2)
  · intro z hz
    have : ¬∀ v w, (z v).1 = (z w).1 := fun h =>
      hz ⟨((z u).1, fun v => (z v).2), funext fun v => Prod.ext (h u v) rfl⟩
    simp [w595371, w472680, this]
  · intro p
    simp [w595371, w472680]

theorem w356815.v378646 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : w356815 S (w595371 (w472680 (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, w356815 (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => w488702 (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB, w226693, Finset.sum_apply]

end w357961
