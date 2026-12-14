module

public import P.M51174
public import P.M01043

@[expose] public section

open Finset Filter Topology

namespace w357961

namespace Flat
variable (F : Flat) {V V' : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

private theorem w187381 : ConvexOn ℝ Set.univ fun y : V → v297605 => F.g y := by
  have h := (F.v851777 (w472680 (A := Bool) (univ : Finset V))).smul (inv_nonneg.2 (Real.log_nonneg one_le_two))
  simpa only [v412880.g, div_eq_inv_mul, smul_eq_mul] using h

private theorem w176015 (y : V → v297605) (c : v297605) : F.g (fun v => y v + c) = F.g y :=
  congrArg (· / Real.log 2) (F.v414582 (w156992 (w472680 (A := Bool) (univ : Finset V)) y) c)

private theorem w129048 {W Z : Type} [Fintype W] [DecidableEq W] [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {y : V → v297605} {y' : V' → v297605} {w : W → v297605} {z : Z → v297605} (hw : Set.range w ⊆ Set.range y ∪ Set.range y')
    (hz : Set.range z ⊆ Set.range y ∩ Set.range y') : F.g w + F.g z ≤ F.g y + F.g y' := by
  classical
  let u : V ⊕ V' → v297605 := Sum.elim y y'
  let S : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y
  let T : Finset (V ⊕ V') := univ.filter fun a => u a ∈ Set.range y'
  have hS : ∀ a, a ∈ S ↔ u a ∈ Set.range y := fun a => mem_filter_univ a
  have hT : ∀ a, a ∈ T ↔ u a ∈ Set.range y' := fun a => mem_filter_univ a
  have w133056 : ∀ c, ∃ a ∈ S ∩ T, u a = z c := fun c => by
    obtain ⟨⟨v, w573381⟩, h'⟩ := hz (Set.mem_range_self c)
    exact ⟨.inl v, mem_inter.2 ⟨(hS _).2 ⟨v, rfl⟩, (hT _).2 (w573381 ▸ h' :)⟩, w573381⟩
  have w713276 : (S ∩ T).Nonempty := (w133056 (Classical.arbitrary Z)).imp fun _ h => h.1
  have h1 : F.g w ≤ F.g fun a : (S ∪ T : Finset _) => u a := F.w665324 fun p hp => by
    obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := hw hp
    · exact ⟨⟨.inl v, mem_union_left _ ((hS _).2 ⟨v, rfl⟩)⟩, rfl⟩
    · exact ⟨⟨.inr v, mem_union_right _ ((hT _).2 ⟨v, rfl⟩)⟩, rfl⟩
  have h2 : F.g z ≤ F.g fun a : (S ∩ T : Finset _) => u a := F.w665324 <| Set.range_subset_iff.2 fun c => by
    obtain ⟨a, ha, h⟩ := w133056 c
    exact ⟨⟨a, ha⟩, h⟩
  have h3 : (F.g fun a : S => u a) ≤ F.g y := F.w665324 <| Set.range_subset_iff.2 fun a => (hS _).1 a.2
  have h4 : (F.g fun a : T => u a) ≤ F.g y' := F.w665324 <| Set.range_subset_iff.2 fun a => (hT _).1 a.2
  linarith [F.w084597 u S T w713276]

theorem w927622 {y : V → v297605} {y' : V' → v297605} (h : Set.range y ⊆ convexHull ℝ (Set.range y')) :
    F.g y ≤ F.g y' := by
  have hconv : Convex ℝ {z ∈ (Set.univ : Set (V → v297605)) | F.g z ≤ F.g y'} := F.w187381.convex_le _
  have hsub : (Set.univ.pi fun _ : V => Set.range y') ⊆ {z ∈ (Set.univ : Set (V → v297605)) | F.g z ≤ F.g y'} :=
    fun z hz => ⟨trivial, F.w665324 (Set.range_subset_iff.2 fun v => hz v trivial)⟩
  exact (convexHull_min hsub hconv (mem_convexHull_pi fun v _ => h (Set.mem_range_self v))).2

theorem w469744 (n : ℕ) (v : ℕ → v297605) :
    2 * F.g (fun i : Fin (n + 1) => v i) ≤ ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) := by
  induction n with
  | zero =>
    have h : F.g (fun i : Fin (0 + 1) => v i) ≤ F.d (v 0) (v 0) :=
      F.w665324 (Set.range_subset_iff.2 fun i => ⟨0, by rw [Fin.fin_one_eq_zero i]; rfl⟩)
    rw [F.w471543] at h
    rw [sum_range_zero, dist_self]
    linarith
  | succ n ih =>
    have w066773 : F.g (fun i : Fin (n + 1 + 1) => v i) + F.d (v 0) (v n) ≤
        F.g (fun i : Fin (n + 1) => v i) + F.g ![v 0, v n, v (n + 1)] := by
      refine F.w129048 (Set.range_subset_iff.2 fun i => ?_) (Set.range_subset_iff.2 fun i => ?_)
      · induction i using Fin.lastCases with
        | last => exact .inr ⟨2, rfl⟩
        | cast i => exact .inl ⟨i, rfl⟩
      · fin_cases i
        · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨Fin.last n, rfl⟩, ⟨1, rfl⟩⟩
    have w631905 := F.w682330 (v 0) (v n) (v (n + 1))
    simp only [F.w749239] at w066773 w631905
    rw [sum_range_succ]
    linarith [dist_comm (v 0) (v n)]

private noncomputable def w078492 (y : V → v297605) (s : v297605) (n : ℕ) : ℝ :=
  F.g fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s

private theorem w117080 [Nonempty V] (y : V → v297605) (s : v297605) (n : ℕ) :
    F.w078492 y s (n + 2) + F.w078492 y s n ≤ 2 * F.w078492 y s (n + 1) := by
  have w424931 : ∀ (v : V) (j : ℕ), y v + (j : ℝ) • s + s = y v + ((j + 1 : ℕ) : ℝ) • s := fun v j => by
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  have h := F.w129048 (y := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s)
    (y' := fun p : V × Fin (n + 2) => y p.1 + (p.2 : ℝ) • s + s)
    (w := fun p : V × Fin (n + 3) => y p.1 + (p.2 : ℝ) • s)
    (z := fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s + s)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      induction j using Fin.cases with
      | zero => exact .inl ⟨(v, 0), rfl⟩
      | succ j => exact .inr ⟨(v, j), w424931 v j⟩)
    (Set.range_subset_iff.2 fun ⟨v, j⟩ => ⟨⟨(v, j.succ), (w424931 v j).symm⟩, ⟨(v, j.castSucc), rfl⟩⟩)
  rw [F.w176015, F.w176015] at h
  rw [two_mul]
  exact h

private theorem w928131 [Nonempty V] (y : V → v297605) (s : v297605) (n : ℕ) :
    F.w078492 y s n ≤ F.w078492 y s 0 + n * (F.w078492 y s 1 - F.w078492 y s 0) := by
  have w059894 : ∀ k, F.w078492 y s (k + 1) - F.w078492 y s k ≤ F.w078492 y s 1 - F.w078492 y s 0 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith [F.w117080 y s k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith [w059894 n]

private theorem w206980 [Nonempty V] (y : V → v297605) (s : v297605) (n : ℕ) : n * ‖s‖ ≤ F.w078492 y s n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := F.w657617 (fun p : V × Fin (n + 1) => y p.1 + (p.2 : ℝ) • s) (v, Fin.last n) (v, 0)
  rw [F.w749239] at h
  simpa [norm_smul, w078492] using h

theorem w838416 [Nonempty V] (y : V → v297605) (s : v297605) :
    F.g y + ‖s‖ ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 := by
  have h0 : F.g y ≤ F.w078492 y s 0 := F.w665324 (Set.range_subset_iff.2 fun v => ⟨(v, 0), by simp⟩)
  have h1 : F.w078492 y s 1 ≤ F.g fun p : V × Bool => y p.1 + if p.2 then s else 0 :=
    F.w665324 <| Set.range_subset_iff.2 fun ⟨v, j⟩ => by
      fin_cases j
      · exact ⟨(v, false), by simp⟩
      · exact ⟨(v, true), by simp⟩
  have w784412 : ‖s‖ ≤ F.w078492 y s 1 - F.w078492 y s 0 := by
    by_contra hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (F.w078492 y s 0 / (‖s‖ - (F.w078492 y s 1 - F.w078492 y s 0)))
    rw [div_lt_iff₀ (sub_pos.2 (not_le.1 hlt))] at hn
    linarith [F.w206980 y s n, F.w928131 y s n]
  linarith

theorem w130093 {n : ℕ} (c : v297605) (s : Fin n → v297605) :
    ∑ i, ‖s i‖ ≤ F.g fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0) := by
  induction n with
  | zero => simpa using F.v881741 _
  | succ n ih =>
    have w081924 := F.w838416 (fun b : Fin n → Bool => c + ∑ i, (if b i then s i.succ else 0)) (s 0)
    rw [Fin.sum_univ_succ, add_comm]
    refine (add_le_add_left (ih fun i => s i.succ) _).trans (w081924.trans (F.w665324 ?_))
    rintro _ ⟨⟨b, b₀⟩, rfl⟩
    refine ⟨Fin.cons b₀ b, ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    abel

theorem w808415 [Nonempty V] [Nonempty V'] (y : V → v297605) (y' : V' → v297605) :
    F.g (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) ≤ (F.g y + F.g y') / 2 := by
  have h := F.w187381.2 (Set.mem_univ fun p : V × V' => y p.1) (Set.mem_univ fun p : V × V' => y' p.2)
    one_half_pos.le one_half_pos.le (add_halves 1)
  have e : (fun p : V × V' => midpoint ℝ (y p.1) (y' p.2)) =
      (1 / 2 : ℝ) • (fun p : V × V' => y p.1) + (1 / 2 : ℝ) • fun p : V × V' => y' p.2 := by
    funext p
    simp [midpoint_eq_smul_add]
  have h1 : (F.g fun p : V × V' => y p.1) ≤ F.g y := F.w665324 (Set.range_subset_iff.2 fun p => ⟨p.1, rfl⟩)
  have h2 : (F.g fun p : V × V' => y' p.2) ≤ F.g y' := F.w665324 (Set.range_subset_iff.2 fun p => ⟨p.2, rfl⟩)
  simp only [smul_eq_mul] at h
  rw [e]
  linarith

theorem w171576 [Nonempty V] (y : V → v297605) : F.g y ≤ w844658 y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, v, h1, h2⟩ := w330497 y hε
  have e : v '' Set.Iic n = Set.range fun i : Fin (n + 1) => v i := by
    ext p
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, Nat.lt_succ_of_le hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, Nat.le_of_lt_succ i.2, h⟩⟩
  linarith [F.w927622 (e ▸ h1), F.w469744 n v]

theorem w385255 [Nonempty V] (y : V → v297605) : F.g y = w844658 y := by
  refine le_antisymm (F.w171576 y) (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨n, c, s, h1, h2⟩ := w751588 y (half_pos hε)
  have h3 := F.w927622 (y := fun b : Fin n → Bool => c + ∑ i, (if b i then s i else 0))
    (Set.range_subset_iff.2 h1)
  linarith [F.w130093 c s, F.w808415 y fun v => -y v, F.w171576 fun v => -y v, w975064 y]

end Flat

end w357961
