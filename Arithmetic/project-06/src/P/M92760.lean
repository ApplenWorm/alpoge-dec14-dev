module

public import P.M33708

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w647763
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]

theorem w288494 {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    v949032 S fun z : W → Y × M => if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := v949032.w216074 (X := fun _ : W => Y) q (fun _ _ => 1) fun (t : M) x => if j x = t then S x else 0
  convert h using 2 with z z
  · simp
  · rfl

theorem w531588 {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p) (z : W → M) :
    w472680 (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  have key : (∀ a ∈ univ.erase p, ∀ b ∈ univ.erase p, z a = z b) ↔ ∀ a, a ≠ p → z a = z u := by
    refine ⟨fun h a ha => h a (by simpa) u (by simpa), fun h a ha b hb => ?_⟩
    rw [h a (ne_of_mem_erase ha), h b (ne_of_mem_erase hb)]
  simp only [w472680, key]

variable (F : v412880 P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem w788612 (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => w166104 q p y v) = Set.range (w935739 b y)) :
    F.val (w156992 (w595371 (v224196 T u c) (w472680 (A := J) (univ.erase o))) (w166104 q p y)) ≤
      F.val (w156992 (v224196 T u c) (w166104 q p y)) + F.g (w935739 b y) * Real.log (Fintype.card J) := by
  refine (F.v904578 ..).trans (le_of_eq ?_)
  rw [F.w463904, F.w147027 h]

theorem w066829 :
    F.val (w156992 (v224228 w T u c) (w166104 q p y)) ≤
      F.val (w156992 (v224196 T u c) (w166104 q p y)) + F.g (w935739 q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.v163401 ((w288494 _ (fun z => (z (some (some u))).2) none).trans ?_) _)
    (w788612 F T u c y q p (some none) ?_)
  · refine v949032.sub' (fun o a => o.elim ((a.1.1.1, (w a.2)⁻¹ • a.1.1.2), a.2) fun _ => a.1) fun z => ?_
    simp only [w595371, v224228, v224196, w531588 (u := some (some u)) (p := some none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, Option.some.injEq, eq_inv_smul_iff]
    by_cases h : (z (some (some u))).1.2 = (z none).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

theorem w880274 (hG : w492574 G T u c) :
    F.val (w156992 (v224228 w T u c) (w166104 q p y)) ≤
      F.val (w156992 (v224196 T u c) (w166104 q p y)) + F.g (w935739 p y) * Real.log (Fintype.card J) := by
  choose r hT hc using hG
  refine le_trans (F.v163401 ((w288494 _ (fun z => (z (some (some u))).2) (some none)).trans ?_) _)
    (w788612 F T u c y q p none ?_)
  · refine v949032.sub' (fun o a => o.elim a.1 fun o' => o'.elim ((a.1.1.1, w a.2 • a.1.1.2), a.2)
      fun v => ((r (w a.1.2) v a.1.1.1, a.1.1.2), a.1.2)) fun z => ?_
    simp only [w595371, v224228, v224196, w531588 (u := some (some u)) (p := none) (by simp), Option.elim,
      Option.forall, ne_eq, reduceCtorEq, not_false_eq_true, forall_const, not_true_eq_false, IsEmpty.forall_iff,
      true_and, hc]
    by_cases h : (z (some (some u))).1.2 = (z (some none)).2
    · by_cases hj : ∀ v, (z (some (some v))).1.2 = (z (some (some u))).1.2
      · simp only [← h, hj, hT, smul_left_cancel_iff, implies_true, and_self, ite_true, true_and, mul_one]
      · simp [hj]
    · simp [h, Ne.symm h]
  · ext b
    simp [Option.exists]

end w357961.v174784.w647763
