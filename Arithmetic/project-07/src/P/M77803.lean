module

public import P.M72910
import P.M69398

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w495053
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → v297605)

private theorem w464124 (q : V → Fin m) (v : V) :
    w510113 y (w306939 q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h (u : V) : (((q u : ℕ) : ℝ) + 1) • y u = ((w306939 q v u : ℕ) : ℝ) • y u + if u = v then y u else 0 := by
    unfold w306939
    split_ifs <;> simp [add_smul]
  simp [w510113, h, sum_add_distrib]

private def v908082 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem w857902 (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (hG : ∀ t, G t ≠ 0) :
    F.val (w156992 (v908082 G) (w510113 y)) ≤ ∑ t, F.val (w156992 (G t) y) := by
  let B (t : V → Fin (m + 1)) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ := G t fun v => w (t, v)
  have hB (t) : B t ≠ 0 := by
    obtain ⟨w, hw⟩ := Function.ne_iff.1 (hG t)
    exact Function.ne_iff.2 ⟨fun s => w s.2, hw⟩
  refine (F.v163401 (T := w127807 B) (v949032.sub' (fun _ a _ => a) fun _ => rfl) _).trans ?_
  rw [F.w127807 B hB]
  refine sum_le_sum fun t _ => ?_
  refine le_trans (F.w493881 (fun v => (t, v)) (B t) (G t) (fun _ _ => 1) (fun _ a => a) (by simp [B]) _) ?_
  rw [← F.v414582 (w156992 (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u)]
  exact (congrArg (fun p => F.val (w156992 (G t) p)) (funext fun v => add_comm ..)).le

open Classical in
private def kernel (x : ∀ s : v810589 V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  (∏ s : v810589 V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (w306939 q v, v) = r q a v then 1 else 0

private theorem w847398 : w918413.Loc (fun s : v810589 V m => w510113 y s.1) (w510113 y) (kernel r θ) := by
  classical
  unfold kernel
  refine w918413.Loc.mul (w918413.Loc.v227210 _ fun s _ => w918413.w509897.v807956 (p := w510113 y s.1) fun x x' w w' hx hw => ?_)
    (w918413.Loc.v227210 _ fun q _ => w918413.w509897.v807956 (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) fun x x' w w' _ hw => ?_)
  · rw [hx s rfl, hw s.1 rfl]
  · refine sum_congr rfl fun a _ => congrArg _ (if_congr (forall_congr' fun v => ?_) rfl rfl)
    rw [hw (w306939 q v, v) (w464124 y q v)]

private theorem w299507 (z : (V → Fin m) → A) (x : ∀ s : v810589 V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : (w = fun s : _ × V => w851395 r z x s.1 s.2) ↔
      (∀ s : v810589 V m, w s.1 = x s) ∧ ∀ q v, w (w306939 q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨w915283 r z x, w430223 r z x⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases ht : ∃ q : V → Fin m, w306939 q v = t
    · obtain ⟨q, rfl⟩ := ht
      rw [h2, w430223]
    · exact (h1 ⟨(t, v), ht⟩).trans (w915283 r z x ⟨(t, v), ht⟩).symm

private theorem w964568 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    w982834 r θ G = w918413.w142603 (kernel r θ) (v908082 G) := by
  classical
  have hK (x w) : kernel r θ x w =
      ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * if w = fun s : _ × V => w851395 r z x s.1 s.2 then 1 else 0 := by
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_mul_distrib, mul_left_comm]
    simp only [w299507, prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_zero_mul_ite_zero, mul_one]
  funext x
  simp only [w918413.w142603, hK, sum_mul]
  rw [sum_comm]
  simp [w982834, v908082]

theorem w040804 (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : w982834 r θ G ≠ 0) :
    F.val (w156992 (w982834 r θ G) fun s => w510113 y s.1) ≤ ∑ t, F.val (w156992 (G t) y) := by
  refine le_trans ?_ (w857902 y F G (w113555 r θ h))
  rw [w964568]
  exact w918413.w003257 F.tov412880 (w847398 r θ y) _

end w357961.v174784.w495053
