module

public import P.M86327
import P.M44361

@[expose] public section

open Finset

namespace w357961.v887503

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : v412880 P)

noncomputable def w160147 (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem w308838 (y : V → P) : w160147 F y univ = F.g y :=
  F.w147027 (Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩)

def w407266 (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem w569389 {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ)
    {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : w407266 S T z = T m fun v => (z v).1 := by
  obtain ⟨u₀, w407711⟩ := hS
  have e : ∀ m', (∀ u ∈ S, (z u).2 = m') ↔ m = m' := fun m' =>
    ⟨fun h' => (h u₀ w407711).symm.trans (h' u₀ w407711), fun e u hu => e ▸ h u hu⟩
  simp [w407266, e]

theorem w081396 {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V}
    (hu : u ∈ S) (w573381 : v ∈ S) (h : (z u).2 ≠ (z v).2) : w407266 S T z = 0 :=
  sum_eq_zero fun _ _ => if_neg fun h' => h ((h' u hu).trans (h' v w573381).symm)

theorem w708995 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (q : V) :
    F.val (w156992 (w407266 (insert q S) T) y) ≤
      F.val (w156992 (w407266 S T) y) +
        (w160147 F y (insert q S) - w160147 F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ x, w407266 S T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 :=
    fun x hx u hu v w573381 => by_contra fun h => hx (w081396 T hu w573381 h)
  refine le_trans ?_ (F.w542858 (w407266 S T) y S hS (fun _ a => a.2) hc q)
  refine F.v163401 (v949032.sub' (fun _ a => (a, a.2)) fun x => ?_) y
  dsimp only
  split_ifs with hq
  · unfold w407266
    refine sum_congr rfl fun m _ => if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu),
      fun h u hu => ?_⟩ rfl rfl
    obtain rfl | hu := mem_insert.1 hu
    · obtain ⟨u₀, h₀⟩ := hS
      exact (hq u₀ h₀).symm.trans (h u₀ h₀)
    · exact h u hu
  · exact sum_eq_zero fun _ _ => if_neg fun h => hq fun u hu =>
      (h u (mem_insert_of_mem hu)).trans (h q (mem_insert_self q S)).symm

theorem w179181 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    (B : Finset V) :
    F.val (w156992 (w407266 (B ∪ S) T) y) ≤
      F.val (w156992 (w407266 S T) y) +
        (w160147 F y (B ∪ S) - w160147 F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    rw [insert_union]
    have := w708995 F T y (S := B ∪ S) (hS.mono subset_union_right) q
    linarith

theorem w787827 [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    v949032 (w595371 (w472680 (A := Equiv.Perm M) univ) (w127807 (X := fun _ : M => X) T))
      (w127807 (X := fun (_ : M) v => X v × M) fun _ => w407266 univ T) := by
  refine v949032.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  dsimp only [w595371, w127807, w472680]
  split_ifs with h
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    rw [one_mul, ← Equiv.prod_comp (z v₀).1 fun m => T m fun v => (z v).2 m]
    refine prod_congr rfl fun i _ => ?_
    rw [w569389 univ_nonempty T (z := fun v => ((z v).2 ((z v).1 i), (z v).1 i))
      (m := (z v₀).1 i) fun u _ => by rw [h u (mem_univ _) v₀ (mem_univ _)]]
    exact congrArg _ (funext fun v => by dsimp only; rw [h v (mem_univ _) v₀ (mem_univ _)])
  · push_neg at h
    obtain ⟨u, -, v, -, huv⟩ := h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 huv
    rw [zero_mul]
    refine Eq.symm (prod_eq_zero (mem_univ i) (w081396 T (mem_univ u) (mem_univ v) ?_))
    exact hi

theorem w714431 (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h := Real.log_le_log (div_pos hp hf) (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg N) N)
  rw [Real.log_div hp.ne' hf.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem w793588 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (w156992 (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (w156992 (w407266 univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  obtain ⟨m⟩ := ‹Nonempty M›
  obtain ⟨x, hx⟩ := Function.ne_iff.1 (hT m)
  have hs : w407266 univ T ≠ 0 := fun h0 => hx (by
    simpa [h0] using (w569389 univ_nonempty T (z := fun v => (x v, m)) fun _ _ => rfl).symm)
  have key := F.v163401 (w787827 T) y
  rw [F.mul _ _ y (w842208 _) (w388647 hT), F.w463904, F.w127807 _ hT,
    F.w127807 _ fun _ => hs, Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul,
    show (F.g fun v : (univ : Finset V) => y v) = F.g y from w308838 F y] at key
  have hsum : (Fintype.card M : ℝ) * s ≤ ∑ m, F.val (w156992 (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (w156992 (T m) y)) s fun m _ => (h m).2
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hM
  linarith [mul_le_mul_of_nonneg_left (w714431 (Fintype.card M)) (F.v881741 y)]

theorem w315896 [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    v949032 (w407266 univ fun w : Fin n → M => w127807 (X := fun _ : Fin n => X) fun i => T (w i))
      (w857491 n (w407266 univ T)) := by
  refine v949032.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨v₀⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z v₀).2
  · rw [w569389 univ_nonempty _ fun u _ => h u]
    dsimp only [w127807, w857491]
    exact prod_congr rfl fun i _ =>
      (w569389 univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) (m := (z v₀).2 i)
        fun u _ => congrFun (h u) i).symm
  · push_neg at h
    obtain ⟨u, hu⟩ := h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [w081396 _ (mem_univ u) (mem_univ v₀) hu]
    dsimp only [w857491]
    refine Eq.symm (prod_eq_zero (mem_univ i) (w081396 T (mem_univ u) (mem_univ v₀) ?_))
    exact hi

theorem w904641 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (w156992 (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (w156992 (w407266 univ T) y) := by
  refine w266676.w043944 (c := F.g y) fun n => ?_
  have hw : ∀ w : Fin n → M, w127807 (X := fun _ : Fin n => X) (fun i => T (w i)) ≠ 0 ∧
      n * s ≤ F.val (w156992 (w127807 (X := fun _ : Fin n => X) fun i => T (w i)) y) := fun w => by
    refine ⟨w388647 fun i => (h (w i)).1, ?_⟩
    rw [F.w127807 _ fun i => (h (w i)).1]
    simpa using card_nsmul_le_sum univ (fun i => F.val (w156992 (T (w i)) y)) s fun i _ => (h (w i)).2
  have h1 := w793588 F _ y hw
  have h2 := F.v163401 (w315896 T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem w703698 [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V}
    (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (w156992 (T m) y)) :
    s + w160147 F y S * Real.log (Fintype.card M) ≤ F.val (w156992 (w407266 S T) y) := by
  haveI : Nonempty V := ⟨hS.choose⟩
  have h1 := w179181 F T y hS univ
  rw [union_eq_left.2 (subset_univ S), w308838] at h1
  linarith [w904641 F T y h]

end w357961.v887503
