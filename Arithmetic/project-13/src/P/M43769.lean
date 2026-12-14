module

public import P.M86327

@[expose] public section

open Finset

namespace w357961.v887503

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : v412880 P)

theorem w001816 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  have hpos : 0 < a - b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith

noncomputable def w160147 (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem w308838 (y : V → P) : w160147 F y univ = F.g y := by
  refine F.w147027 (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩

def w407266 (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem w569389 {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : w407266 S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [w407266, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm

theorem w081396 {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V} (hu : u ∈ S)
    (w573381 : v ∈ S) (h : (z u).2 ≠ (z v).2) : w407266 S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v w573381).symm)

theorem w708995 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (q : V) :
    F.val (w156992 (w407266 (insert q S) T) y) ≤
      F.val (w156992 (w407266 S T) y) + (w160147 F y (insert q S) - w160147 F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ z : ∀ v, X v × M, w407266 S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v w573381 => by_contra fun h => hz (w081396 T hu w573381 h)
  refine le_trans (F.v163401 (v949032.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.w542858 (w407266 S T) y S hS (fun _ a => a.2) hc q)
  by_cases h : ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, w569389 hS T h, w569389 (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, w713276⟩ : ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact w081396 T (mem_insert_of_mem hu) (mem_insert_self q S) w713276

theorem w179181 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (B : Finset V) :
    F.val (w156992 (w407266 (B ∪ S) T) y) ≤
      F.val (w156992 (w407266 S T) y) + (w160147 F y (B ∪ S) - w160147 F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := w708995 F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith

theorem w787827 [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    v949032 (w595371 (w472680 (A := Equiv.Perm M) univ) (w127807 (X := fun _ : M => X) T))
      (w127807 (X := fun (_ : M) v => X v × M) fun _ => w407266 univ T) := by
  refine v949032.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [w595371, w127807, w472680]
  by_cases h : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hσ : ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [w569389 univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, w713276⟩ : ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (w081396 T (mem_univ u) (mem_univ v) w713276)).symm

theorem w714431 (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N : ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem w793588 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (w156992 (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (w156992 (w407266 univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD : w407266 univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (v949032.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (w569389 univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).v915263 (hT m)
  have h1 := F.v163401 (w787827 T) y
  rw [F.mul _ _ y (w842208 _) (w388647 hT), F.v791575, F.w127807 _ hT, F.w127807 _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card M * s ≤ ∑ m, F.val (w156992 (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (w156992 (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (w714431 (Fintype.card M)) (F.v881741 y)
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem w315896 [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    v949032 (w407266 univ fun w : Fin n → M => w127807 (X := fun _ : Fin n => X) fun i => T (w i))
      (w857491 n (w407266 univ T)) := by
  refine v949032.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z o).2
  · rw [w569389 univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (w569389 univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [w081396 _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (w081396 T (mem_univ u) (mem_univ o) hi)).symm

theorem w904641 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (w156992 (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (w156992 (w407266 univ T) y) := by
  refine w001816 (c := F.g y) fun n => ?_
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := w793588 F (fun w : Fin n → M => w127807 (X := fun _ : Fin n => X) fun i => T (w i)) y
    (s := n * s) fun w => ⟨w388647 fun i => hT (w i), by
      rw [F.w127807 _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (w156992 (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.v163401 (w315896 T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem w703698 [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (w156992 (T m) y)) :
    s + w160147 F y S * Real.log (Fintype.card M) ≤ F.val (w156992 (w407266 S T) y) := by
  have : Nonempty V := ⟨hS.choose⟩
  have h1 := w904641 F T y h
  have h2 := w179181 F T y hS univ
  rw [union_eq_left.2 (subset_univ S), w308838] at h2
  linarith

end w357961.v887503
