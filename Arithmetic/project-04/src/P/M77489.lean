module

public import P.M46651

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

private def w507505 (T : (∀ v, X v) → ℚ) (ξ : E → ℝ) (s : ℝ) : ℝ := ⨆ e, if s ≤ ξ e then w539481 T (.inr e) else 0

theorem w783136 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : 0 ≤ w539481 T v := Real.log_natCast_nonneg _

private theorem w812788 (s : ℝ) : 0 ≤ w507505 T ξ s :=
  Real.iSup_nonneg fun e => by split_ifs; exacts [w783136 T _, le_rfl]

private theorem w764439 : Antitone (w507505 T ξ) := fun s s' h =>
  ciSup_mono (Finite.bddAbove_range _) fun e => by
    split_ifs with h1 h2
    exacts [le_rfl, absurd (h.trans h1) h2, w783136 T _, le_rfl]

private theorem w652663 {s : ℝ} {e : E} (h : s ≤ ξ e) : w539481 T (.inr e) ≤ w507505 T ξ s :=
  le_trans (ite_eq_left h).ge (le_ciSup (f := fun e => if s ≤ ξ e then w539481 T (.inr e) else 0)
    (Finite.bddAbove_range _) e)

private theorem w497664 {m : ℝ} {e : E} (h : m ≤ ξ e) :
    (∫ s in (0 : ℝ)..m, w507505 T ξ s) + (ξ e - m) * w539481 T (.inr e) ≤ ∫ s in (0 : ℝ)..ξ e, w507505 T ξ s := by
  have h1 := intervalIntegral.integral_mono_on h (intervalIntegrable_const (μ := MeasureTheory.volume))
    (w764439 (T := T) (ξ := ξ)).intervalIntegrable fun s hs => w652663 hs.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) (c := ξ e) w764439.intervalIntegrable
    w764439.intervalIntegrable]
  linarith

private theorem w810864 (hξ : ∀ e, ξ e ≤ Y) {m : ℝ} (h0 : 0 ≤ m) (hm : m ≤ Y) :
    (∫ s in (0 : ℝ)..m, w507505 T ξ s) / 2 ≤ w740093 T ξ := by
  have h1 : ∫ s in Set.Ioi (0 : ℝ), w507505 T ξ s = ∫ s in (0 : ℝ)..Y, w507505 T ξ s := by
    rw [intervalIntegral.integral_of_le (h0.trans hm)]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self
      fun s hs => ?_
    have hs' : Y < s := lt_of_not_ge fun h => hs.2 ⟨hs.1, h⟩
    simp [w507505, fun e => ((hξ e).trans_lt hs').not_ge]
  have h2 : 0 ≤ ∫ s in m..Y, w507505 T ξ s := intervalIntegral.integral_nonneg hm fun s _ => w812788 s
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m) w764439.intervalIntegrable
    w764439.intervalIntegrable] at h1
  have h3 : w740093 T ξ = (∫ s in Set.Ioi (0 : ℝ), w507505 T ξ s) / 2 := rfl
  linarith

theorem w673919 {L : ℝ} (hL : 0 ≤ L) (m : ℝ) :
    w844658 ![0, !₂[0, L], !₂[m, 0]] = (L + |m| + √(L ^ 2 + m ^ 2)) / 2 := by
  rw [w078744]
  simp [EuclideanSpace.dist_eq, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_nonneg hL, add_comm, add_left_comm,
    add_assoc]

private theorem w311499 {L m m' : ℝ} (h0 : 0 ≤ m) (h : m ≤ m') :
    (!₂[m, 0] : v297605) ∈ convexHull ℝ (Set.range ![0, !₂[0, L], (!₂[m', 0] : v297605)]) := by
  have e : (!₂[m, 0] : v297605) = (m / m') • !₂[m', 0] := by
    have : m / m' * m' = m := div_mul_cancel_of_imp fun h' => le_antisymm (h' ▸ h) h0
    ext i
    fin_cases i <;> simp [this]
  rw [e]
  exact (convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ (Set.mem_range_self (0 : Fin 3)))
    (subset_convexHull ℝ _ (Set.mem_range_self (2 : Fin 3)))
    ⟨div_nonneg h0 (h0.trans h), div_le_one_of_le₀ h (h0.trans h)⟩

private def w011220 (T : (∀ v, X v) → ℚ) (D : Finset E) : Bool ⊕ E → Setoid (w359708 T)
  | .inl false => w803705 T (.inl false)
  | .inl true => ⊥
  | .inr e => if e ∈ D then w803705 T (.inr e) else ⊤

private theorem w346836 (G : Flat) {L : ℝ} (hL : 0 ≤ L) :
    w255801 G (v493246 T) (w892039 ξ L) (w011220 T ∅) ≤ w539481 T (.inl false) * L := by
  let κ : Bool ⊕ E → Setoid (w359708 T) := fun v => if v = .inl true then ⊥ else ⊤
  have h0 := w349266 G (v493246 T) (w892039 ξ L) (κ := κ) (.inl true) fun p hp => ite_eq_right hp
  have tell := w561069 G (v493246 T) (w892039 ξ L) (κ := κ) (σ := w803705 T (.inl false))
    (singleton_nonempty (.inl true)) (by simp [κ]) {.inl false}
  have w519636 := w852201 G (v493246 T) (w892039 ξ L) (κ := w860049 κ {.inl false} (w803705 T (.inl false)))
    (κ' := w011220 T ∅) (by rintro ((_ | _) | e) <;> simp [w860049, κ, w011220])
  have h1 : w907786 (w892039 ξ L) ({.inl false} ∪ {.inl true}) ≤ w844658 ![0, !₂[0, L], !₂[0, 0]] :=
    w500815 fun p hp => subset_convexHull ℝ _ <| by
      rcases mem_union.1 hp with hp | hp <;> rw [mem_singleton.1 hp]
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have h2 : 0 ≤ w907786 (w892039 ξ L) {.inl true} := w604035 _ _ ▸ w680041 _
  rw [w673919 hL, abs_zero, zero_pow two_ne_zero, add_zero, add_zero, Real.sqrt_sq hL] at h1
  rw [← w927832] at tell
  nlinarith [w783136 T (.inl false)]

private theorem w975703 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) (e : E)
    {u : Bool ⊕ E} {m : ℝ} (hu : w892039 ξ L u = !₂[m, 0]) (h0 : 0 ≤ m) (hm : m ≤ ξ e)
    (w039233 : w011220 T D u ≤ w803705 T (.inr e)) :
    w255801 G (v493246 T) (w892039 ξ L) (w011220 T (insert e D)) ≤ w255801 G (v493246 T) (w892039 ξ L) (w011220 T D) +
      ((ξ e - m) + (√(L ^ 2 + ξ e ^ 2) - √(L ^ 2 + m ^ 2))) / 2 * w539481 T (.inr e) := by
  have tell := w561069 G (v493246 T) (w892039 ξ L) (κ := w011220 T D) (σ := w803705 T (.inr e))
    (S := {.inl false, .inl true, u}) (insert_nonempty ..) (fun p hp => by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      exacts [w732984 h e, bot_le, w039233]) {.inr e}
  have w519636 := w852201 G (v493246 T) (w892039 ξ L) (κ := w860049 (w011220 T D) {.inr e} (w803705 T (.inr e)))
    (κ' := w011220 T (insert e D)) <| by
      rintro ((_ | _) | e')
      · simp [w860049, w011220]
      · simp [w860049, w011220]
      · by_cases he : e' = e <;> simp [w860049, w011220, he]
  have h1 : w907786 (w892039 ξ L) ({.inr e} ∪ {.inl false, .inl true, u}) ≤ w844658 ![0, !₂[0, L], !₂[ξ e, 0]] :=
    w500815 fun p hp => by
      simp only [mem_union, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      exacts [subset_convexHull ℝ _ ⟨2, rfl⟩, subset_convexHull ℝ _ ⟨0, rfl⟩, subset_convexHull ℝ _ ⟨1, rfl⟩,
        hu ▸ w311499 h0 hm]
  have h2 : w844658 ![0, !₂[0, L], !₂[m, 0]] ≤ w907786 (w892039 ξ L) {.inl false, .inl true, u} :=
    w549803 fun i => by
      fin_cases i
      exacts [⟨.inl false, by simp, rfl⟩, ⟨.inl true, by simp, rfl⟩, ⟨u, by simp, hu⟩]
  rw [w673919 hL, abs_of_nonneg (h0.trans hm)] at h1
  rw [w673919 hL, abs_of_nonneg h0] at h2
  rw [← w927832] at tell
  nlinarith [w783136 T (.inr e)]

theorem w113859 (h : w462933 T ξ Y Γ ρ) (e : E) : w539481 T (.inr e) ≤ w539481 T (.inl false) := by
  rw [w927832, w927832]
  exact w873228 (w732984 h e)

private theorem w371341 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 ≤ L) (D : Finset E) :
    ∃ (u : Bool ⊕ E) (m : ℝ), w892039 ξ L u = !₂[m, 0] ∧ 0 ≤ m ∧ m ≤ Y ∧
      (∀ e, (∀ e' ∈ D, ξ e' ≤ ξ e) → m ≤ ξ e ∧ w011220 T D u ≤ w803705 T (.inr e)) ∧
      w255801 G (v493246 T) (w892039 ξ L) (w011220 T D) ≤
        w539481 T (.inl false) * (L + √(L ^ 2 + m ^ 2)) / 2 + (∫ s in (0 : ℝ)..m, w507505 T ξ s) / 2 := by
  induction D using Finset.induction_on_max_value ξ with
  | empty =>
    refine ⟨.inl false, 0, by ext i; fin_cases i <;> rfl, le_rfl, h.w625194,
      fun e _ => ⟨(h.range e).1, w732984 h e⟩, ?_⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hL, intervalIntegral.integral_same]
    linarith [w346836 (T := T) (ξ := ξ) G hL]
  | insert e D _ hmax ih =>
    obtain ⟨u, m, hu, h0, -, hnext, ih⟩ := ih
    obtain ⟨hm, w039233⟩ := hnext e hmax
    refine ⟨.inr e, ξ e, rfl, (h.range e).1, (h.range e).2, fun e' w681963 => ?_, ?_⟩
    · have hee' := w681963 e (mem_insert_self ..)
      exact ⟨hee', by simpa [w011220] using w291849 h hee'⟩
    · have hs : √(L ^ 2 + m ^ 2) ≤ √(L ^ 2 + ξ e ^ 2) := by gcongr
      nlinarith [w975703 h G hL D e hu h0 hm w039233, w497664 (T := T) hm,
        mul_le_mul_of_nonneg_left (w113859 h e) (sub_nonneg.2 hs)]

theorem w431890 (h : w462933 T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 0 < L) :
    G.val (w156992 T (w892039 ξ L)) ≤
      L * w539481 T (.inl false) + w740093 T ξ + w539481 T (.inl false) * Y ^ 2 / (4 * L) := by
  obtain ⟨u, m, -, h0, hY, -, hle⟩ := w371341 h G hL.le univ
  have w519636 := w852201 G (v493246 T) (w892039 ξ L) (κ := w011220 T univ) (κ' := w803705 T)
    (by rintro ((_ | _) | e) <;> simp [w011220])
  have hs : √(L ^ 2 + m ^ 2) ≤ L + Y ^ 2 / (2 * L) := (w172147 hL).2.trans (by gcongr)
  have hmul := mul_le_mul_of_nonneg_left hs (w783136 T (.inl false))
  have e : w539481 T (.inl false) * Y ^ 2 / (4 * L) = w539481 T (.inl false) * (Y ^ 2 / (2 * L)) / 2 := by ring
  rw [w814000, e]
  linarith [w810864 (T := T) (fun e => (h.range e).2) h0 hY]

end w357961.v174784.v921000
