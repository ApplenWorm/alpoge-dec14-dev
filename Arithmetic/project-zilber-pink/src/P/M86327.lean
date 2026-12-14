module

public import P.M00506
import P.M61983
import P.M52881

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem w119258.w521474 (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, w119258 A e S T → w857491 n S = ∑ j, w488702 (B j) (w857491 n T) := by
  refine ⟨w266676.v957260 A, fun n => ⟨fun j v a b => (if v = o then (w266676.w891608 j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (w266676.v272779 j), fun j v w573381 a ha x y => by simp [w573381, ha], fun S T h =>
        ?_⟩⟩
  funext x
  rw [Finset.sum_apply, w266676.w799113 h n x]
  exact Finset.sum_congr rfl fun j _ => (w266676.w476166 o _ _ _ x).symm

theorem v412880.w954380 {P : Type} (F : v412880 P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : w119258 A e S T) (y : V → P) : F.val (w156992 S y) ≤ F.val (w156992 T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.w995867 S y fun u => isEmptyElim u).le.trans (F.v479103 _)
  obtain ⟨D, hD⟩ := w119258.w521474 A e o
  refine w266676.w953935 D (F.v881741 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, w488702 (B j) (w857491 n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.v479103 _) (mul_nonneg (F.v881741 y)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.v812981 (fun j => w488702 (B j) (w857491 n T)) y (fun j _ => F.v163401 ⟨B j, fun _ => rfl⟩ y) h0

def w426217 {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

theorem w553637 [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        w119258 A e (w426217 S q c T)
          (w595371 T (w472680 (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨w266676.w394463 (insert q S) (w266676.w939384 _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v w573381 a b => by simp [w266676.w394463, w573381],
    fun T hT x i hi => ?_⟩
  rw [w266676.w130436 (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [w426217, h0]
  rw [w266676.w061046 hq hs c x (hT _ h0) rfl hi]
  simp only [w426217]
  split_ifs <;> simp_all

private def w374491 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem w722056 {P : Type} (F : v412880 P) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    {c : ∀ v, X v → M} (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V}
    (hq : q ∉ S) (h0 : w374491 S q c T ≠ 0) :
    F.val (w156992 (w374491 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (w156992 T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := w553637 (Fintype.card M) S hS q hq fun v x => e (c v x)
  have hd := F.w954380 (hA T fun x hx u hu v w573381 => congrArg e (hc x hx u hu v w573381)) y
  have hu : w472680 (A := Fin (Fintype.card M)) S ≠ 0 := fun h => by
    simpa [w472680] using congrFun h fun _ => 0
  have hq' : ∀ u ∈ S, u ≠ q := fun u hu h => hq (h ▸ hu)
  have hr : v949032 (w595371 (w374491 S q c T) (w472680 (A := Fin (Fintype.card M)) S))
      (w426217 S q (fun v x => e (c v x)) T) :=
    v949032.sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := fun u hu =>
        by simp [hq' u hu]
      simp +contextual only [w595371, w374491, w426217, w472680, e2, ite_true, EmbeddingLike.apply_eq_iff_eq]
      rw [ite_and]
      split_ifs <;> first | contradiction | simp
  have h1 := F.mul _ _ y h0 hu
  have h2 := F.v904578 T (w472680 (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.w463904, Fintype.card_fin] at h1 h2
  linarith [F.v163401 hr y]

private theorem w405144 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast hm.ne'))]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

private theorem w145383 {P : Type} (F : v412880 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
    (h0 : w374491 S q c T ≠ 0) :
    F.val (w156992 (w374491 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (w156992 T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  classical
  refine w266676.w043944
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have hp : w857491 n (w374491 S q c T) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨fun v _ => x v, Finset.prod_ne_zero_iff.2 fun _ _ => by simpa using hx⟩
  have hr : v949032 (w857491 n (w374491 S q c T))
      (w374491 S q (fun v (x : Fin n → X v) i => c v (x i)) (w857491 n T)) :=
    v949032.sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp only [w857491, w374491, Fintype.prod_ite_zero, funext_iff]
      congr 1
      exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  have h := w722056 F (w857491 n T) y hS (c := fun v (x : Fin n → X v) i => c v (x i))
    (fun x hx u hu v w573381 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v w573381)
    hq (hr.v915263 hp)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, F.pow] at h
  have h3 := F.v163401 hr y
  rw [F.pow] at h3
  have hl := mul_le_mul_of_nonneg_left (w405144 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.v881741 fun v : (insert q S : Finset V) => y v)
  linarith

theorem v412880.w542858 {P : Type} (F : v412880 P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (w156992 (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (w156992 T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (w156992 (w374491 S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.w665324 fun _ ⟨v, w573381⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, w573381⟩
  by_cases h0 : w374491 S q c T = 0
  · have := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
    rw [h0, F.zero]
    linarith [F.v479103 (w156992 T y)]
  obtain ⟨z, -⟩ := Function.ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.v163401 (v949032.v121055 (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [w374491, hT]
    have e : (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ c q (x q).1 = (x q).2 :=
      ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩
    simp [w374491, e]
  · linarith [w145383 F T y hS hc hq h0]

end w357961
