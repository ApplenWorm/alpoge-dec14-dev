module

public import P.M33708
import P.M65373

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w647763
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] [Group G] [MulAction G I]
variable (F : v412880 P) (w : J → G) {T : (V → X) → ℚ} (u : V) (c : X → I) (y : V → P) (p : P)

omit [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] in
theorem w466058 (h0 : T ≠ 0) : w128327 T u c ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun o => (o.elim (x u) x, c (x u)), ?_⟩
  simpa [w128327] using hx

theorem w402220 [Nonempty J] (A : J → Finset I)
    (hinj : ∀ j j' i, i ∈ A j → i ∈ A j' → w j • i = w j' • i → j = j') {s : ℝ}
    (h : ∀ j, w128327 (v959090 (A j) T u c) u c ≠ 0 ∧
      s ≤ F.val (w156992 (w128327 (v959090 (A j) T u c) u c) (w935739 p y))) :
    s + F.g (w935739 p y) * Real.log (Fintype.card J) ≤ F.val (w156992 (v224228 w T u c) (w166104 p p y)) := by
  have chain := F.v113546 (X := fun _ => X × I) (fun j => w128327 (v959090 (A j) T u c) u c) (w935739 p y) univ
    univ_nonempty h (Classical.arbitrary J)
  have hg : (F.g fun v : (univ : Finset (Option V)) => w935739 p y v) = F.g (w935739 p y) :=
    F.w147027 (by ext b; simp)
  have hy : w166104 p p y = w935739 p y ∘ Option.join := by
    ext (_ | _ | v) <;> rfl
  rw [hg] at chain
  rw [hy]
  refine chain.trans (F.w493881 (X := fun _ => (X × I) × J) Option.join _ _
    (fun o a => o.elim (if a.1.2 ∈ A a.2 then 1 else 0) fun v => if v = u ∧ c a.1.1 ∉ A a.2 then 0 else 1)
    (fun o a => o.elim ((a.1.1, w a.2 • a.1.2), a.2) fun _ => a) (fun z => ?_) _)
  have prod : (∏ v : V, if v = u ∧ c (z (some v)).1.1 ∉ A (z (some v)).2 then (0 : ℚ) else 1) =
      if c (z (some u)).1.1 ∈ A (z (some u)).2 then 1 else 0 := by
    rw [prod_eq_single u (fun v _ w573381 => by simp [w573381]) (by simp)]
    simp
  rw [sum_eq_single (z (some u)).2 (fun j _ hj => ite_eq_right fun hz => hj (hz.1 _ (mem_univ _)).symm) (by simp)]
  simp only [Fintype.prod_option, Option.elim, prod, v224228, w128327, v959090, Option.join_some, Option.join_none,
    mem_univ, forall_const, Option.forall, not_true_eq_false, IsEmpty.forall_iff, and_true]
  by_cases hi : c (z (some u)).1.1 = (z none).1.2
  · by_cases hj : (z none).2 = (z (some u)).2
    · simp only [hi, hj, true_and, and_true, ite_true]
      split_ifs <;> simp
    · have := hinj (z (some u)).2 (z none).2 (z none).1.2
      simp only [hi, hj, false_and, ite_false, true_and]
      split_ifs with h₁ h₂ h₃ <;> first | exact absurd (this h₂ h₁ h₃.2).symm hj | simp
  · simp [hi]

theorem w721868 [Nonempty I] [MulAction.IsPretransitive G I] (hG : w492574 G T u c) (h0 : T ≠ 0) {A : Finset I}
    (hA : 2 * #Aᶜ ≤ Fintype.card I) {R : ℕ} (hR : Fintype.card I < 2 ^ R) (y' : Option V → P) :
    w128327 (v959090 A T u c) u c ≠ 0 ∧ F.val (w156992 (w128327 T u c) y') - F.g y' * Real.log R ≤
      F.val (w156992 (w128327 (v959090 A T u c) u c) y') := by
  obtain ⟨g, κ, hκ⟩ := w575774 G hA hR
  choose r hT hc using hG
  let part (k : Fin R) := w128327 (v959090 {i | κ i = k} T u c) u c
  have hsum : ∑ k, part k = w128327 T u c := by
    ext z
    simp only [part, w128327, v959090, Finset.sum_apply, mem_filter, mem_univ, true_and]
    split_ifs <;> simp
  have hres : ∀ k, v949032 (part k) (w128327 (v959090 A T u c) u c) := by
    intro k
    refine v949032.v121055 (fun o a => o.elim 1 fun v => if v = u ∧ κ (c a.1) ≠ k then 0 else 1)
      (fun o a => o.elim (a.1, g k • a.2) fun v => (r (g k) v a.1, a.2)) fun z => ?_
    have prod : (∏ v : V, if v = u ∧ κ (c (z (some v)).1) ≠ k then (0 : ℚ) else 1) =
        if κ (c (z (some u)).1) = k then 1 else 0 := by
      rw [prod_eq_single u (fun v _ w573381 => by simp [w573381]) (by simp)]
      simp
    simp only [Fintype.prod_option, Option.elim, prod, part, w128327, v959090, mem_filter, mem_univ, true_and, hc,
      hT, smul_left_cancel_iff, one_mul]
    by_cases hk : κ (c (z (some u)).1) = k
    · simp [hk, hk ▸ hκ (c (z (some u)).1)]
    · simp [hk]
  have w713276 : ∑ k, part k ≠ 0 := hsum ▸ w466058 u c h0
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero w713276
  refine ⟨(hres k).v915263 hk, ?_⟩
  have := F.v812981 part y' (fun k _ => F.v163401 (hres k) y') w713276
  rw [hsum, Fintype.card_fin] at this
  linarith

end w357961.v174784.w647763
