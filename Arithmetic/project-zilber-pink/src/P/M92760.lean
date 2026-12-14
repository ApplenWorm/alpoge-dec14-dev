module

public import P.M33708

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w647763
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]

theorem w288494 {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    v949032 S fun z : W → Y × M =>
      if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := v949032.w216074 (X := fun _ : W => Y) q (fun _ (_ : M) => (1 : ℚ))
    fun m x => if j x = m then S x else 0
  simp only [one_mul, sum_ite_eq, mem_univ, ite_true] at h
  exact h

theorem w531588 {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p)
    (z : W → M) :
    w472680 (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  simp only [w472680, mem_erase, mem_univ, and_true]
  congr 1
  exact propext ⟨fun h a ha => h a ha u hu, fun h a ha b hb => (h a ha).trans (h b hb).symm⟩

variable (F : v412880 P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem w788612 (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => w166104 q p y v) = Set.range (w935739 b y)) :
    F.val (w156992 (w595371 (v224196 T u c) (w472680 (A := J) (univ.erase o))) (w166104 q p y)) ≤
      F.val (w156992 (v224196 T u c) (w166104 q p y)) + F.g (w935739 b y) * Real.log (Fintype.card J) := by
  exact (F.v904578 _ _ _).trans (by rw [F.w463904, F.w147027 h])

theorem w066829 :
    F.val (w156992 (v224228 w T u c) (w166104 q p y)) ≤
      F.val (w156992 (v224196 T u c) (w166104 q p y)) + F.g (w935739 q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.v163401 (w288494 _ (fun z => (z (some (some u))).2) none) _) <| le_trans
    (F.v163401 (v949032.sub' (fun a z => a.elim ((z.1.1.1, (w z.2)⁻¹ • z.1.1.2), z.2) fun _ => z.1) ?_) _)
    (w788612 F T u c y q p (some none) ?_)
  · intro z
    simp only [v224228, v224196, w595371, w531588 (u := some (some u)) (p := some none) (by simp),
      Option.forall, Option.elim, eq_inv_smul_iff, mul_ite, mul_one, mul_zero, ← ite_and]
    congr 1
    grind
  · ext; simp [Option.exists]

theorem w880274 (hG : w492574 G T u c) :
    F.val (w156992 (v224228 w T u c) (w166104 q p y)) ≤
      F.val (w156992 (v224196 T u c) (w166104 q p y)) + F.g (w935739 p y) * Real.log (Fintype.card J) := by
  choose r hr hc using hG
  refine le_trans (F.v163401 (w288494 _ (fun z => (z (some (some u))).2) (some none)) _) <| le_trans
    (F.v163401 (v949032.sub' (fun a z => a.elim z.1 fun b => b.elim ((z.1.1.1, w z.2 • z.1.1.2), z.2)
      fun v => ((r (w z.1.2) v z.1.1.1, z.1.1.2), z.1.2)) ?_) _)
    (w788612 F T u c y q p none ?_)
  · intro z
    simp only [v224228, v224196, w595371, w531588 (u := some (some u)) (p := none) (by simp),
      Option.forall, Option.elim, hc, mul_ite, mul_one, mul_zero, ← ite_and]
    split_ifs with h1 h2 h2
    · exact (hr (w (z (some (some u))).1.2) _).symm.trans
        (congrArg T (funext fun v => by rw [h1.2.1 v]))
    all_goals grind [smul_left_cancel_iff]
  · ext; simp [Option.exists]

end w357961.v174784.w647763
