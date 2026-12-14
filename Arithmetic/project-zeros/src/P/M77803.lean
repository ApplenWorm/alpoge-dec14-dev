module

public import P.M72910
import P.M69398

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w495053
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] [∀ v, Fintype (Ξ v)]
  {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ) (y : V → v297605)

private theorem w464124 (q : V → Fin m) (v : V) :
    w510113 y (w306939 q v, v) = ∑ u, (((q u : ℕ) : ℝ) + 1) • y u := by
  have h : ∀ u, ((w306939 q v u : ℕ) : ℝ) • y u = (((q u : ℕ) : ℝ) + 1) • y u -
      if u = v then y u else 0 := by
    intro u
    by_cases hu : u = v <;> simp [w306939, hu, add_smul]
  simp [w510113, h, sum_sub_distrib]

private def v908082 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) : ℚ :=
  ∏ t, G t fun v => w (t, v)

private theorem w857902 (F : Flat) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (hG : ∀ t, G t ≠ 0) :
    F.val (w156992 (v908082 G) (w510113 y)) ≤ ∑ t, F.val (w156992 (G t) y) := by
  have hr : v949032 (v908082 G)
      (w127807 fun t (z : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) => G t fun v => z (t, v)) :=
    v949032.sub' (fun _ a _ => a) fun _ => rfl
  refine (F.v163401 hr _).trans ?_
  rw [F.tov412880.w127807 _ (fun t e => hG t (funext fun x => by simpa using congrFun e fun s => x s.2))]
  refine sum_le_sum fun t _ =>
    (F.w493881 (fun v => (t, v)) _ (G t) (fun _ _ => 1) (fun _ a => a) (fun _ => by simp)
      _).trans_eq ?_
  convert F.v414582 (w156992 (G t) y) (∑ u, ((t u : ℕ) : ℝ) • y u) using 3
  funext v
  simp [w510113, add_comm]

open Classical in
private def kernel (x : ∀ s : v810589 V m, Ξ s.1.2) (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    ℚ :=
  (∏ s : v810589 V m, if w s.1 = x s then 1 else 0) *
    ∏ q, ∑ a, θ q a * if ∀ v, w (w306939 q v, v) = r q a v then 1 else 0

private theorem w847398 :
    w918413.Loc (fun s : v810589 V m => w510113 y s.1) (w510113 y) (kernel r θ) := by
  classical
  refine (w918413.Loc.mul (w918413.Loc.v227210 univ fun s _ =>
    w918413.w509897.v807956 (p := w510113 y s.1) ?_) (w918413.Loc.v227210 univ fun q _ =>
    w918413.w509897.v807956 (p := ∑ u, (((q u : ℕ) : ℝ) + 1) • y u) ?_)).congr fun _ _ => rfl
  · exact fun a a' b b' ha hb => by rw [ha s rfl, hb s.1 rfl]
  · intro a a' b b' _ hb
    have e : ∀ v, b (w306939 q v, v) = b' (w306939 q v, v) := fun v => hb _ (w464124 y q v)
    simp only [e]

private theorem w299507 (z : (V → Fin m) → A) (x : ∀ s : v810589 V m, Ξ s.1.2)
    (w : ∀ s : (V → Fin (m + 1)) × V, Ξ s.2) :
    (w = fun s : _ × V => w851395 r z x s.1 s.2) ↔
      (∀ s : v810589 V m, w s.1 = x s) ∧ ∀ q v, w (w306939 q v, v) = r q (z q) v := by
  constructor
  · rintro rfl
    exact ⟨w915283 r z x, fun q v => w430223 r z x q v⟩
  · rintro ⟨h1, h2⟩
    funext ⟨t, v⟩
    by_cases h : ∃ q, w306939 q v = t
    · obtain ⟨q, rfl⟩ := h
      rw [h2, w430223]
    · exact (h1 ⟨(t, v), h⟩).trans (w915283 r z x ⟨(t, v), h⟩).symm

private theorem w964568 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) :
    w982834 r θ G = w918413.w142603 (kernel r θ) (v908082 G) := by
  classical
  funext x
  have hk : ∀ w, kernel r θ x w = ∑ z : (V → Fin m) → A,
      (∏ q, θ q (z q)) * if w = (fun s : _ × V => w851395 r z x s.1 s.2) then 1 else 0 := by
    intro w
    rw [kernel, Fintype.prod_sum, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_mul_distrib, Fintype.prod_boole, w299507]
    split_ifs <;> simp_all
  simp only [w918413.w142603, hk, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero]
  rw [sum_comm]
  simp [w982834, v908082]

theorem w040804 (F : Flat) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    (h : w982834 r θ G ≠ 0) :
    F.val (w156992 (w982834 r θ G) fun s => w510113 y s.1) ≤ ∑ t, F.val (w156992 (G t) y) := by
  rw [w964568]
  exact (w918413.w003257 F.tov412880 (w847398 r θ y) _).trans
    (w857902 y F G (w113555 r θ h))

end w357961.v174784.w495053
