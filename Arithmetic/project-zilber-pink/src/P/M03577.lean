module

public import P.M51174
public import P.M01043

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem w187381 : ConvexOn ℝ Set.univ fun y : V → v297605 => F.g y := by
  convert (F.v851777 (w472680 (A := Bool) (univ : Finset V))).smul
    (inv_nonneg.2 (Real.log_nonneg one_le_two)) using 2 with y
  simp [v412880.g, div_eq_inv_mul]

private theorem w176015 (y : V → v297605) (c : v297605) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.v414582 (w156992 (w472680 (A := Bool) (univ : Finset V)) y) c)

private theorem w129048 {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z]
    [Nonempty Z] {y : V → v297605} {y' : V' → v297605} {w : W → v297605} {z : Z → v297605}
    (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u := Sum.elim y y'
  let S := univ.filter fun a => u a ∈ Set.range y
  let T := univ.filter fun a => u a ∈ Set.range y'
  obtain ⟨i⟩ := ‹Nonempty Z›
  obtain ⟨⟨v, w573381⟩, hv'⟩ := hz (Set.mem_range_self i)
  refine le_trans (add_le_add (F.w665324 ?_) (F.w665324 ?_))
    ((F.w084597 u S T ⟨Sum.inl v, ?_⟩).trans (add_le_add (F.w665324 ?_) (F.w665324 ?_)))
  · rintro _ ⟨j, rfl⟩
    rcases hw (Set.mem_range_self j) with ⟨v, w573381⟩ | ⟨v, w573381⟩
    · exact ⟨⟨Sum.inl v, by simp [S, T, u]⟩, w573381⟩
    · exact ⟨⟨Sum.inr v, by simp [S, T, u]⟩, w573381⟩
  · rintro _ ⟨j, rfl⟩
    obtain ⟨⟨v, w573381⟩, hv'⟩ := hz (Set.mem_range_self j)
    refine ⟨⟨Sum.inl v, ?_⟩, w573381⟩
    simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, w573381 ▸ hv'⟩
  · simp only [S, T, u, mem_inter, mem_filter, mem_univ, true_and, Sum.elim_inl]
    exact ⟨Set.mem_range_self v, w573381 ▸ hv'⟩
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2
  · rintro _ ⟨⟨a, ha⟩, rfl⟩
    exact (mem_filter.1 ha).2

theorem w927622 {y : V → v297605} {y' : V' → v297605} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  refine (convexHull_min (s := Set.univ.pi fun _ : V => Set.range y') (fun x hx => ?_)
    ((F.w187381).convex_le (F.g y')) (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2
  exact ⟨trivial, F.w665324 (Set.range_subset_iff.2 fun v => hx v trivial)⟩

theorem w469744 (n : ℕ) (v : ℕ → v297605) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤
      ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.w665324 (by rintro _ ⟨i, rfl⟩; exact ⟨0, by fin_cases i; rfl⟩)
    rw [F.w471543] at h
    simp only [range_zero, sum_empty, dist_self, zero_add]
    linarith
  | succ n ih =>
    have h3 := F.w682330 (v 0) (v n) (v (n + 1))
    have hz : F.g ![v 0, v n] = dist (v 0) (v n) := F.w749239 _ _
    rw [F.w749239, F.w749239, F.w749239] at h3
    have hs : F.g (fun i : Fin (n + 1 + 1) => v i) + F.g ![v 0, v n] ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.w129048 ?_ ?_
      · rintro _ ⟨i, rfl⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr ⟨2, by simp⟩
        | cast j => exact Or.inl ⟨j, by simp⟩
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨⟨0, by simp⟩, 0, by simp⟩
        · exact ⟨⟨Fin.last n, by simp⟩, 1, by simp⟩
    rw [sum_range_succ]
    linarith [dist_comm (v n) (v 0)]

private noncomputable def w078492 (y : V → v297605) (s : v297605) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem w117080 [Nonempty V] (y : V → v297605) (s : v297605) (n : ℕ) :
    F.w078492 y s (n + 2) + F.w078492 y s n ≤ 2 * F.w078492 y s (n + 1) := by
  have h : F.w078492 y s (n + 2) + F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) ≤
      F.w078492 y s (n + 1) + F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) := by
    refine F.w129048 (y := fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s)
      (w := fun p : V × Fin (n + 2 + 1) => y p.1 + (p.2 : ℝ) • s) ?_ ?_
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨(v, 0), by simp⟩
      | succ k => exact Or.inr ⟨(v, k), by simp [add_smul, add_assoc]⟩
    · rintro _ ⟨⟨v, j⟩, rfl⟩
      exact ⟨⟨(v, j.succ), by simp [add_smul, add_assoc]⟩, (v, j.castSucc), by simp⟩
  have e1 : F.g (fun p : V × Fin (n + 1 + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.w078492 y s (n + 1) :=
    F.w176015 _ s
  have e2 : F.g (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s) = F.w078492 y s n :=
    F.w176015 _ s
  linarith

private theorem w928131 [Nonempty V] (y : V → v297605) (s : v297605) (n : ℕ) :
    F.w078492 y s n ≤ F.w078492 y s 0 + n * (F.w078492 y s 1 - F.w078492 y s 0) := by
  suffices h : F.w078492 y s (n + 1) - F.w078492 y s n ≤ F.w078492 y s 1 - F.w078492 y s 0 ∧
      F.w078492 y s n ≤ F.w078492 y s 0 + n * (F.w078492 y s 1 - F.w078492 y s 0) from h.2
  induction n with
  | zero => simp
  | succ n ih =>
    have h := F.w117080 y s n
    push_cast
    constructor <;> linarith [ih.1, ih.2]

private theorem w206980 [Nonempty V] (y : V → v297605) (s : v297605) (n : ℕ) :
    n * ‖s‖ ≤ F.w078492 y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.w657617 (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.w749239] at h
  simp [dist_eq_norm, norm_smul] at h
  exact h

theorem w838416 [Nonempty V] (y : V → v297605) (s : v297605) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.w078492 y s 0 := F.w665324 (by rintro _ ⟨v, rfl⟩; exact ⟨(v, 0), by simp⟩)
  have h1 : F.w078492 y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
    refine F.w665324 ?_
    rintro _ ⟨⟨v, j⟩, rfl⟩
    fin_cases j
    · exact ⟨(v, false), by simp⟩
    · exact ⟨(v, true), by simp⟩
  have hs : ‖s‖ ≤ F.w078492 y s 1 - F.w078492 y s 0 := by
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.w078492 y s 0 / (‖s‖ - (F.w078492 y s 1 - F.w078492 y s 0)))
    rw [div_lt_iff₀ (by linarith)] at hn
    nlinarith [F.w206980 y s n, F.w928131 y s n]
  linarith

theorem w130093 {n : ℕ} (c : v297605) (s : Fin n → v297605) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => rw [univ_eq_empty, sum_empty]; exact F.v881741 _
  | succ n ih =>
    calc ∑ i, ‖s i‖ = ‖s 0‖ + ∑ i : Fin n, ‖s i.succ‖ := Fin.sum_univ_succ _
      _ ≤ F.g (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) + ‖s 0‖ := by
        linarith [ih fun i => s i.succ]
      _ ≤ _ := F.w838416 _ (s 0)
      _ ≤ _ := F.w665324 (by
        rintro _ ⟨⟨b, t⟩, rfl⟩
        refine ⟨(Fin.cons t b : Fin (n + 1) → Bool), ?_⟩
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        abel)

theorem w808415 [Nonempty V] [Nonempty V'] (y : V → v297605) (y' : V' → v297605) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := (F.w187381 (V := V × V')).2 (Set.mem_univ fun p => y p.1)
    (Set.mem_univ fun p => y' p.2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : ((1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2) =
      fun p => midpoint ℝ (y p.1) (y' p.2) := by
    funext p
    simp [midpoint_eq_smul_add, smul_add]
  have h1 : F.g (fun p : V × V' => y p.1) ≤ F.g y :=
    F.w665324 (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : F.g (fun p : V × V' => y' p.2) ≤ F.g y' :=
    F.w665324 (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [e, smul_eq_mul] at h
  linarith

theorem w171576 [Nonempty V] (y : V → v297605) : F.g y ≤ w844658 y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, hy, w573381⟩ := w330497 y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    simp [Fin.exists_iff, Nat.lt_succ_iff]
  rw [e] at hy
  linarith [F.w927622 hy, F.w469744 n v]

theorem w385255 [Nonempty V] (y : V → v297605) : F.g y = w844658 y := by
  refine le_antisymm (F.w171576 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, hs, hV⟩ := w751588 y (half_pos hε)
  have h2 := F.w927622 (Set.range_subset_iff.2 hs)
  have h4 := F.w171576 fun v => -y v
  rw [w975064] at h4
  linarith [F.w130093 c s, F.w808415 y fun v => -y v]

end Flat

end w357961
