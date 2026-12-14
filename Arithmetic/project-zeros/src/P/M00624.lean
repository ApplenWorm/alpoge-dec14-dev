module

public import P.M86327
public import P.M19270
import P.M43769
import P.M29854
import P.M44361

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace v412880
variable {P : Type} (F : v412880 P)

theorem v113546 {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P)
    (S : Finset V) (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (w156992 (T m) y))
    (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (w156992 (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (v887503.w703698 F T y hS h).trans (F.mono _ _ y
    (v949032.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) fun h0 => ?_)
  · simp +contextual [v887503.w407266]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (h m₀).1
    have := congrFun h0 fun v => (x v, m₀)
    rw [v887503.w569389 hS T (z := fun v => (x v, m₀)) (m := m₀) fun _ _ => rfl] at this
    exact hx this

private theorem w661806 (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (q : V) :
    v887503.w160147 F y (insert q A) - v887503.w160147 F y A ≤
      v887503.w160147 F y (insert q S) - v887503.w160147 F y S := by
  have h1 := F.w542858 (M := Bool) (w472680 (A := Bool) A) y S hS (fun _ b => b)
    (fun x hx u hu v w573381 => by
      unfold w472680 at hx
      split_ifs at hx with H
      · exact H u (hSA hu) v (hSA w573381)
      · exact absurd rfl hx) q
  have h2 : F.val (w156992 (w472680 (A := Bool) (insert q A)) y) ≤ F.val (w156992 (fun z : V → Bool × Bool =>
      if ∀ u ∈ S, (z u).1 = (z q).2 then w472680 (A := Bool) A (fun v => (z v).1) else 0) y) := by
    refine F.mono _ _ y (v949032.sub' (fun _ b => (b, b)) fun x => ?_) (w842208 _)
    obtain ⟨s, hs⟩ := hS
    have hA := fun u (hu : u ∈ S) => hSA hu
    simp only [w472680]
    split_ifs <;> first | rfl | grind
  rw [F.w463904] at h2
  have h3 := h2.trans h1
  rw [F.w463904] at h3
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  unfold v887503.w160147
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

theorem w084597 (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, v887503.w160147 F y (B ∪ S) - v887503.w160147 F y S ≤
      v887503.w160147 F y (B ∪ (S ∩ T)) - v887503.w160147 F y (S ∩ T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [insert_union, insert_union]
      have := F.w661806 y (A := B ∪ S) (h.mono subset_union_right)
        (union_subset_union_right inter_subset_left) q
      linarith
  have := key T
  rw [union_eq_left.2 inter_subset_right, union_comm] at this
  unfold v887503.w160147 at this
  linarith

theorem w682330 (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine w266676.w043944 (c := F.d a b + F.d b c + F.d c a) fun n => ?_
  have h := v887503.w458088 F ![a, b, c] (2 ^ n - 1)
  change F.g ![a, b, c] * _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hl : Real.log (2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1) ≤ (n + 1) * Real.log 2 := by
    have e : Real.log ((2 : ℝ) ^ (n + 1)) = (n + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← e, pow_succ]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [hk, Real.log_pow] at h
  have hP := add_nonneg (add_nonneg (F.w147118 a b) (F.w147118 b c)) (F.w147118 c a)
  have := mul_le_mul_of_nonneg_left hl hP
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end v412880

end w357961
