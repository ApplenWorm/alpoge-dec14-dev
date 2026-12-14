module

public import P.M46651

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def w507505 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ :=
  ⨆ e, if s ≤ ξ e then w539481 T (.inr e) else 0

theorem w783136 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ w539481 T v :=
  Real.log_natCast_nonneg _

private theorem w812788 (s : ℝ) : 0 ≤ w507505 T ξ s :=
  Real.iSup_nonneg fun _ => ite_nonneg (w783136 _ _) le_rfl

private theorem w764439 : Antitone (w507505 T ξ) := fun s s' h =>
  ciSup_mono (Set.finite_range _).bddAbove fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, w783136 _ _, le_rfl]

private theorem w652663 {s : ℝ} {e : E} (h : s ≤ ξ e) : w539481 T (.inr e) ≤ w507505 T ξ s :=
  le_ciSup_of_le (Set.finite_range _).bddAbove e (if_pos h).ge

private theorem w115363 (a b : ℝ) : IntervalIntegrable (w507505 T ξ) MeasureTheory.volume a b :=
  w764439.intervalIntegrable

private theorem w497664 {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, w507505 T ξ s) + (ξ e - m) * w539481 T (.inr e) ≤
      ∫ s in (0 : ℝ)..ξ e, w507505 T ξ s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (w115363 0 m) (w115363 m (ξ e))]
  gcongr
  simpa using intervalIntegral.integral_mono_on h intervalIntegrable_const (w115363 m _)
    fun s hs => w652663 (T := T) hs.2

private theorem w810864 (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, w507505 T ξ s) / 2 ≤ w740093 T ξ := by
  have hY : ∫ s in Set.Ioi (0 : ℝ), w507505 T ξ s = ∫ s in (0 : ℝ)..Y, w507505 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    exact (congrArg iSup (funext fun e => if_neg (not_le.2 ((hξ e).trans_lt hs')))).trans
      Real.iSup_const_zero
  show _ ≤ (∫ s in Set.Ioi (0 : ℝ), w507505 T ξ s) / 2
  rw [hY, ← intervalIntegral.integral_add_adjacent_intervals (w115363 0 m) (w115363 m Y)]
  linarith [intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hm fun s _ =>
    w812788 (T := T) (ξ := ξ) s]

theorem w673919 {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    w844658 ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [w078744]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq hL, Real.sqrt_sq_eq_abs,
    add_comm]
  ring

private theorem w311499 {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : v297605) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : v297605)]) := by
  convert (convex_convexHull ℝ _).smul_mem_of_zero_mem
    (subset_convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : v297605)]) ⟨0, rfl⟩)
    (subset_convexHull ℝ _ ⟨2, rfl⟩) (t := m / m')
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩ using 1
  ext i; fin_cases i <;>
    simp [div_mul_cancel_of_imp fun h' : m' = 0 => le_antisymm (h.trans h'.le) h0]

private def w011220 (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (w359708 T)
  | .inl false => w803705 T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then w803705 T (.inr e) else ⊤

private theorem w346836 (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    w255801 G (v493246 T) (w892039 ξ L) (w011220 T ∅) ≤ w539481 T (.inl false) * L := by
  set y := w892039 ξ L
  let κ : Bool ⊕ E → Setoid (w359708 T) := fun p => if p = .inl true then ⊥ else ⊤
  have ht := w561069 G (v493246 T) y (S := {.inl true}) (κ := κ) (σ := w803705 T (.inl false))
    (singleton_nonempty _) (fun u hu => by simp [mem_singleton.1 hu, κ]) {.inl false}
  have w573381 : w907786 y ({.inl false} ∪ {.inl true}) ≤ L := by
    refine (w500815 (y' := ![0, !₂[0, L], !₂[0, 0]]) fun p hp => ?_).trans
      (by rw [w673919 hL]; simp [Real.sqrt_sq hL])
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩]
  rw [show w907786 y {.inl true} = 0 by simp [w907786, w809100], sub_zero, ← w927832] at ht
  refine (w852201 G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e <;> simp [w860049, w011220, κ]
  · linarith [w349266 G (v493246 T) y (κ := κ) (.inl true) fun p hp => if_neg hp,
      mul_le_mul_of_nonneg_right w573381 (w783136 T (.inl false))]

private theorem w975703 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : w892039 ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (w039233 : w011220 T D u ≤ w803705 T (.inr e)) :
    w255801 G (v493246 T) (w892039 ξ L) (w011220 T (insert e D)) ≤
      w255801 G (v493246 T) (w892039 ξ L) (w011220 T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * w539481 T (.inr e) := by
  set y := w892039 ξ L
  set S : Finset (Bool ⊕ E) := {.inl false, .inl true, u}
  have ht := w561069 G (v493246 T) y (S := S) (κ := w011220 T D) (σ := w803705 T (.inr e))
    (insert_nonempty _ _) (fun v w573381 => by
      simp only [S, mem_insert, mem_singleton] at w573381
      rcases w573381 with rfl | rfl | rfl
      exacts [w732984 h e, bot_le, w039233]) {.inr e}
  have h1 : w844658 ![0, !₂[0, L], !₂[m, 0]] ≤ w907786 y S := w549803 fun i => by
    fin_cases i
    exacts [⟨.inl false, by simp [S], rfl⟩, ⟨.inl true, by simp [S], rfl⟩, ⟨u, by simp [S], hu⟩]
  have h2 : w907786 y ({.inr e} ∪ S) ≤ w844658 ![0, !₂[0, L], !₂[ξ e, 0]] := w500815 fun p hp => by
    simp only [S, mem_union, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩,
      subset_convexHull ℝ _ ⟨1, rfl⟩, hu ▸ w311499 h0 hm]
  rw [w673919 hL, abs_of_nonneg h0] at h1
  rw [w673919 hL, abs_of_nonneg (h0.trans hm)] at h2
  rw [← w927832] at ht
  refine (w852201 G _ y fun p => ?_).trans (ht.trans ?_)
  · rcases p with (_ | _) | e' <;> simp [w860049, w011220] <;> split_ifs <;> simp_all
  · nlinarith [w783136 T (.inr e)]

private theorem w371341 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L)
    (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), w892039 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ w011220 T D u ≤ w803705 T (.inr e)) ∧
      w255801 G (v493246 T) (w892039 ξ L) (w011220 T D) ≤
        w539481 T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 +
          (∫ s in (0 : ℝ)..m, w507505 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, ?_, le_rfl, h.w625194, fun e _ => ⟨(h.range e).1, w732984 h e⟩, ?_⟩
    · ext i; fin_cases i <;> simp [w892039]
    · have := w346836 (T := T) (ξ := ξ) G hL
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq hL,
        intervalIntegral.integral_same]
      linarith
  | insert a s _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, w264725, hs⟩ := ih
    obtain ⟨w960052, hk⟩ := w264725 a hmax
    refine ⟨.inr a, ξ a, rfl, (h.range a).1, (h.range a).2,
      fun e he => ⟨he a (mem_insert_self a s), ?_⟩, ?_⟩
    · simpa [w011220] using w291849 h (he a (mem_insert_self a s))
    · have w627888 := w975703 h G hL s a hu h0 w960052 hk
      have hint := w497664 (T := T) w960052
      have hla : w539481 T (.inr a) ≤ w539481 T (.inl false) := by
        rw [w927832, w927832]; exact w873228 (w732984 h a)
      have hsq : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ a ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      linarith [mul_le_mul_of_nonneg_left hla (sub_nonneg.2 hsq)]

theorem w431890 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (w156992 T (w892039 ξ L)) ≤
      L * w539481 T (.inl false) + w740093 T ξ + w539481 T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hm, -, hs⟩ := w371341 h G hL.le univ
  have hq : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) :=
    (w172147 hL).2.trans (by gcongr <;> assumption)
  have e : w539481 T (.inl false) * Y ^ 2 / (4 * L) =
      w539481 T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by field_simp; ring
  rw [w814000, e]
  refine (w852201 G _ _ fun p => ?_).trans (hs.trans ?_)
  · rcases p with (_ | _) | e <;> simp [w011220]
  · nlinarith [mul_le_mul_of_nonneg_left hq (w783136 T (.inl false)),
      w810864 (T := T) (fun e => (h.range e).2) h0 hm]

end w357961.v174784.v921000
