module

public import P.M00506
import P.M61983
import P.M52881

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem w119258.w521474 (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, w119258 A e S T → w857491 n S = ∑ j, w488702 (B j) (w857491 n T) := by
  refine ⟨w266676.v957260 A, fun n => ⟨fun j v a b => (if v = o then (w266676.w891608 j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (w266676.v272779 j), fun j v w573381 a ha x y => ?_, fun S T h => funext fun x => ?_⟩⟩
  · simp only [ite_eq_right w573381, ha, Polynomial.eval_C, one_mul]
  · simp only [w266676.w799113 h n x, Finset.sum_apply, w266676.w476166]

theorem v412880.w954380 {P : Type} (F : v412880 P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : w119258 A e S T) (y : V → P) : F.val (w156992 S y) ≤ F.val (w156992 T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · rw [F.w995867 S y fun u => hV.elim u, F.w995867 T y fun u => hV.elim u]
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.v479103 _
  obtain ⟨D, hD⟩ := w119258.w521474 A e o
  refine w266676.w953935 D (F.v881741 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  have hsum := F.v812981 (fun j => w488702 (B j) (w857491 n T)) y (s := F.val (w156992 (w857491 n T) y))
    (fun j _ => F.v163401 ⟨B j, fun _ => rfl⟩ y) (hB S T h ▸ w825182 hS n)
  rw [← hB S T h, F.pow, F.pow, Fintype.card_fin] at hsum
  exact_mod_cast hsum

def w426217 {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then T fun v => (z v).1 else 0

theorem w553637 [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty) (q : V)
    (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        w119258 A e (w426217 S q c T) (w595371 T (w472680 (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨w266676.w394463 (insert q S) (w266676.w939384 _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v w573381 a b => ite_eq_right w573381, fun T hT x i hi => ?_⟩
  rw [w266676.w130436 (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [w426217, h0]
  · rw [w266676.w061046 hq hs c x (hT _ h0) rfl hi]
    simp only [w426217, ite_mul, one_mul, zero_mul]

private def w374491 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem w722056 {P : Type} (F : v412880 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : w374491 S q c T ≠ 0) :
    F.val (w156992 (w374491 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (w156992 T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := w553637 (Fintype.card M) S hS q hq fun v a => e (c v a)
  have w795580 := F.w954380 (hA T fun x hx u hu v w573381 => congrArg e (hc x hx u hu v w573381)) y
  have hres : v949032 (w595371 (w374491 S q c T) (w472680 (A := M) S)) (w426217 S q (fun v a => e (c v a)) T) := by
    refine v949032.sub' (fun v z => (z.1.1, e (if v = q then z.1.2 else z.2))) fun z => ?_
    have hu : (∀ u ∈ S, ∀ v ∈ S, (if u = q then (z u).1.2 else (z u).2) = if v = q then (z v).1.2 else (z v).2) ↔
        ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
      forall₂_congr fun u hu => forall₂_congr fun v w573381 => by
        rw [ite_eq_right (ne_of_mem_of_not_mem hu hq), ite_eq_right (ne_of_mem_of_not_mem w573381 hq)]
    simp only [w595371, w374491, w472680, w426217, e.apply_eq_iff_eq, ite_true, hu, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl
  have h1 := F.v163401 hres y
  have h2 := F.v904578 T (w472680 (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.mul _ _ y h0 (w842208 S), F.w463904] at h1
  rw [F.w463904, Fintype.card_fin] at h2
  exact h1.trans (w795580.trans h2)

omit [∀ v, Fintype (X v)] in
private theorem w626032 {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (n : ℕ) (z : ∀ v, Fin n → X v × M) : w857491 n (w374491 S q c T) z =
      w374491 S q (fun v a i => c v (a i)) (w857491 n T) fun v => (fun i => (z v i).1, fun i => (z v i).2) := by
  have h : (∀ i, ∀ u ∈ S, c u (z u i).1 = (z q i).2) ↔ ∀ u ∈ S, ∀ i, c u (z u i).1 = (z q i).2 :=
    ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  simp only [w374491, w857491, Fintype.prod_ite_zero, funext_iff, h]

private theorem w405144 {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  linarith

private theorem w145383 {P : Type} (F : v412880 P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S) (h0 : w374491 S q c T ≠ 0) :
    F.val (w156992 (w374491 S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤ F.val (w156992 T y) +
      (F.g fun v : (insert q S : Finset V) => y v) * Real.log (Fintype.card M) := by
  refine w266676.w043944 (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1))
    fun n => ?_
  have hres : v949032 (w857491 n (w374491 S q c T)) (w374491 S q (fun v a i => c v (a i)) (w857491 n T)) :=
    v949032.sub' (fun v a => (fun i => (a i).1, fun i => (a i).2)) (w626032 S q c T n)
  have w621878 : ∀ x, w857491 n T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (fun i => c u (x u i)) = fun i => c v (x v i) :=
    fun x hx u hu v w573381 => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v w573381
  have h1 := w722056 F (w857491 n T) y hS w621878 hq (hres.v915263 (w825182 h0 n))
  have h2 := F.v163401 hres y
  have h3 := mul_le_mul_of_nonneg_left (w405144 (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.v881741 fun v : (insert q S : Finset V) => y v)
  rw [F.pow] at h2
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem v412880.w542858 {P : Type} (F : v412880 P) {M : Type} [Fintype M] [DecidableEq M] (T : (∀ v, X v) → ℚ)
    (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (w156992 (fun z : ∀ v, X v × M => if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (w156992 T y) +
        ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) * Real.log (Fintype.card M) := by
  change F.val (w156992 (w374491 S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.w665324 fun _ ⟨v, w573381⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, w573381⟩
  have w128125 := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
  by_cases h0 : w374491 S q c T = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.v479103 _) w128125
  by_cases hq : q ∈ S
  · refine (F.v163401 (v949032.v121055 (fun v a => if v = q then if c v a.1 = a.2 then 1 else 0 else 1) (fun _ a => a.1)
      fun z => ?_) y).trans (le_add_of_nonneg_right w128125)
    by_cases hz : T (fun v => (z v).1) = 0
    · simp [w374491, hz]
    · rw [prod_ite_eq', ite_eq_left (mem_univ q), ite_mul, one_mul, zero_mul]
      exact if_congr ⟨fun h => h q hq, fun h u hu => (hc _ hz u hu q hq).trans h⟩ rfl rfl
  · obtain ⟨z, -⟩ := Function.ne_iff.1 h0
    have : Nonempty M := ⟨(z q).2⟩
    have := w145383 F T y hS hc hq h0
    linarith

end w357961
