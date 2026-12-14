module
public import P.M31343
public import P.M12953

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace w357961.w226869
open w903466 w142571
set_option warn.classDefReducibility false

variable {N : Type} [w855532 N] [DecidableEq N] {I : Finset N} {x y w : w142571 N}

omit [DecidableEq N] in
theorem w845438 (h : x.w892331 I) {t : ℝ} (ht : 0 < t) : x.v377247 I t = x t := by
  rw [w142571.v377247]; exact sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem w922731 (hx : x.v887503) {t : ℝ} (ht : t ≤ 0) : x.v377247 I t = w253013 I := by
  rw [w142571.v377247, hx.2 t ht, bot_sup_eq]

theorem w918819 (I : Finset N) : w253013 I ⊓ v187697 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [w359708.w947243.1 e.1 n hn, w359708.w741378.1 e.2 n hn]

def v036057 (φ : ℝ → v973332 N) : w142571 N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem w187229 (φ : ℝ → v973332 N) {t : ℝ} (ht : 0 < t) : v036057 φ t = φ t := by simp [v036057, ht.not_ge]

theorem w353690 {φ : ℝ → v973332 N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).w662836 I) : (v036057 φ).v887503 ∧ (v036057 φ).w892331 I := by
  have neg : ∀ t, t ≤ 0 → v036057 φ t = ⊥ := fun t ht => by simp [v036057, ht]
  obtain ⟨T, hT⟩ := high
  have on : (v036057 φ).w892331 I :=
    { mono := fun s t hst => by
        unfold v036057
        split_ifs <;> first | exact bot_le | exact mono hst | linarith
      finite := (fin.insert ⊥).subset <| Set.range_subset_iff.2 fun t => by
        unfold v036057
        split_ifs
        exacts [.inl rfl, .inr ⟨t, rfl⟩]
      left := fun t => by
        obtain ⟨ε, hε, e⟩ := left t
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨ε, hε, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
        rw [w187229 φ (by linarith [hs.1, min_le_right ε t]), w187229 φ ht]
        exact e s ⟨by linarith [hs.1, min_le_left ε t], hs.2⟩
      low := ⟨0, neg 0 le_rfl⟩
      high := ⟨max T 1, by
        rw [w187229 φ (lt_max_of_lt_right one_pos), top_le_iff.1 (hT.symm.trans_le (mono (le_max_left T 1)))]⟩
      pos := fun t ht => by rw [w187229 φ ht]; exact pos t ht
      neg := fun t ht => by rw [w142571.v377247, neg t ht, bot_sup_eq, w918819] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

def v834982 (I : Finset N) (x : w142571 N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ w536605 I (x t)}

private theorem w605476 {r t : ℝ} : t ∈ v834982 I x r ↔ 0 < t ∧ r ≤ w536605 I (x t) := Iff.rfl

theorem w429418 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ v834982 I x r) : t ≤ T := by
  refine le_of_not_gt fun hlt => ?_
  have := (w605476.1 ht).2
  rw [top_le_iff.1 (hT.symm.trans_le (h hlt.le)), w844830] at this
  linarith

theorem w373457 (h : x.w892331 I) {r : ℝ} (hr : 0 < r) : BddAbove (v834982 I x r) :=
  let ⟨_, hT⟩ := h.high
  ⟨_, fun _ ht => w429418 h.mono hT hr ht⟩

theorem w803453 (r : ℝ) : 0 ≤ sSup (v834982 I x r) :=
  Real.sSup_nonneg fun _ ht => (w605476.1 ht).1.le

theorem w748756 (hx : x.v887503) (h : x.w892331 I) {r : ℝ} (hr : 0 < r) : x.v538031 I r = sSup (v834982 I x r) := by
  have mem : ∀ t, 0 < t → (r ≤ w536605 I (x.v377247 I t) ↔ t ∈ v834982 I x r) := fun t ht => by
    simp [w605476, w845438 h ht, ht]
  have ub : ∀ t, r ≤ w536605 I (x.v377247 I t) → t ≤ sSup (v834982 I x r) := fun t ht =>
    (le_or_gt t 0).elim (·.trans (w803453 r)) fun h0 => le_csSup (w373457 h hr) ((mem t h0).1 ht)
  have zero : 0 ≤ sSup {t | r ≤ w536605 I (x.v377247 I t)} := by
    by_cases e : r ≤ w536605 I (x.v377247 I 0)
    · exact le_csSup ⟨_, ub⟩ e
    refine Real.sSup_nonneg fun t ht => (le_or_gt 0 t).resolve_right fun h0 => e ?_
    rwa [w922731 hx le_rfl, ← w922731 (I := I) hx h0.le]
  exact le_antisymm (Real.sSup_le ub (w803453 r))
    (Real.sSup_le (fun t ht => le_csSup ⟨_, ub⟩ ((mem t (w605476.1 ht).1).2 ht)) zero)

theorem w261709 (x : w142571 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.v563462 ξ).v538031 I r = ξ * x.v538031 I r := by
  show sSup {t | r ≤ w536605 I (x.v377247 I (t / ξ))} = ξ * sSup {t | r ≤ w536605 I (x.v377247 I t)}
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    div_eq_inv_mul]

theorem w892687 (m : w915910 N) (hw : w.v887503) (hx : x.v887503) (hy : y.v887503) (w355409 : w882850 I w x)
    (w961203 : w882850 I w y) (w037897 : w882850 I x y)
    (h : ∀ r, 0 < r → w.v538031 I r = x.v538031 I r + y.v538031 I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, facts, pair⟩ := w159699.v075138 m.mass w348829 m.normal
  have w922021 : ∀ z : w142571 N, z.v887503 → w882850 I w z →
      (∀ r, 0 < r → (w.v538031 I r - 2 * z.v538031 I r) ^ 2 = (x.v538031 I r - y.v538031 I r) ^ 2) →
      dist (m.F w) ((2 : ℝ≥0) • m.F z) = dist (m.F x) (m.F y) := by
    intro z hz wz hl
    rw [← (facts z hz).2.2.2 2 two_ne_zero, (pair I x y hx hy w037897).2.1, (pair I w (z.v563462 ((2 : ℝ≥0) : ℝ)) hw
      (w348829.scale hz (by norm_num)) ⟨wz.1, wz.2.1.v563462 (by norm_num), fun s t => wz.2.2 s _⟩).2.1]
    unfold w142571.w368385
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (w482438 I _)] at hr
    show (w.v538031 I r - (z.v563462 ((2 : ℝ≥0) : ℝ)).v538031 I r) ^ 2 = (x.v538031 I r - y.v538031 I r) ^ 2
    rw [w261709 z (by norm_num) r]
    exact_mod_cast hl r hr.1
  exact w167761 (w922021 x hx w355409 fun r hr => by rw [h r hr]; ring)
    (w922021 y hy w961203 fun r hr => by rw [h r hr]; ring)

omit [DecidableEq N] in
theorem w827819 (hw : Monotone w) (hx : x.v887503) (hy : y.v887503) (w667871 : x.w892331 I) (w649853 : y.w892331 I)
    (w482496 : ∀ t, 0 < t → ∃ s, x t = w s) (w885804 : ∀ t, 0 < t → ∃ s, y t = w s) : w882850 I x y := by
  refine ⟨w667871, w649853, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · left; rw [w922731 hx hs]; exact le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · right; rw [w922731 hy ht]; exact le_sup_right
  obtain ⟨a, w986238⟩ := w482496 s hs
  obtain ⟨b, w779527⟩ := w885804 t ht
  rw [w845438 w667871 hs, w845438 w649853 ht, w986238, w779527]
  exact (le_total a b).imp (hw ·) (hw ·)

def w433116 (a : ℝ) (x : w142571 N) : w142571 N := v036057 fun t => x (t + a)

theorem w660696 (h : x.w892331 I) {a : ℝ} (ha : 0 ≤ a) : (w433116 a x).v887503 ∧ (w433116 a x).w892331 I := by
  obtain ⟨T, hT⟩ := h.high
  refine w353690 (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_)
    ⟨T - a, by rw [sub_add_cancel]; exact hT⟩ fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨t + a, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

omit [DecidableEq N] in
theorem w292471 (Y : v973332 N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (w142571.F Y).v563462 a t = if t ≤ a then Y else ⊤ := by
  show (if t / a ≤ 0 then ⊥ else if t / a ≤ 1 then Y else ⊤) = _
  simp [(div_pos ht ha).not_ge, div_le_one ha]

theorem w572101 (h : x.w892331 I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (v834982 I x r) = sSup (v834982 I ((w142571.F (x a)).v563462 a) r) + sSup (v834982 I (w433116 a x) r) := by
  have w141508 : ∀ t, t ∈ v834982 I (w433116 a x) r ↔ 0 < t ∧ r ≤ w536605 I (x (t + a)) := fun t =>
    w605476.trans (and_congr_right fun ht => by simp [w433116, w187229 _ ht])
  have w747386 : ∀ t, t ∈ v834982 I ((w142571.F (x a)).v563462 a) r ↔ t ∈ Set.Ioc 0 a ∧ r ≤ w536605 I (x a) :=
    fun t => by
    rw [w605476]
    by_cases ht : 0 < t
    · rw [w292471 _ ha ht]
      split_ifs with w630299 <;> simp [ht, w630299, w844830, hr.not_ge]
    · simp [ht]
  have low : ∀ t, 0 < t → w536605 I (x t) ≤ w536605 I (x a) := fun t ht => by
    rcases le_total t a with w630299 | w630299
    · rw [first t ht w630299]
    · exact w757052 I (h.mono w630299)
  by_cases hY : r ≤ w536605 I (x a)
  swap
  · have none (S : Set ℝ) (hS : ∀ t ∈ S, r ≤ w536605 I (x a)) : sSup S = 0 := by
      rw [Set.eq_empty_of_forall_notMem fun t ht => hY (hS t ht), Real.sSup_empty]
    rw [none (v834982 I x r) fun t ht => (w605476.1 ht).2.trans (low t (w605476.1 ht).1),
      none _ fun t ht => ((w747386 t).1 ht).2,
      none _ fun t ht => ((w141508 t).1 ht).2.trans (low _ (by linarith [((w141508 t).1 ht).1])), add_zero]
  rw [show v834982 I ((w142571.F (x a)).v563462 a) r = Set.Ioc 0 a from
    Set.ext fun t => (w747386 t).trans (and_iff_left hY), csSup_Ioc ha]
  have w035550 : ∀ t, 0 < t → t ≤ a → t ∈ v834982 I x r := fun t ht w630299 => ⟨ht, by rwa [first t ht w630299]⟩
  have shift : ∀ t, a < t → t ∈ v834982 I x r → t - a ∈ v834982 I (w433116 a x) r := fun t w630299 ht =>
    (w141508 _).2 ⟨by linarith, by simpa using (w605476.1 ht).2⟩
  have w137818 := w373457 h hr
  have w158012 := le_csSup w137818 (w035550 a ha le_rfl)
  have nn := w803453 (I := I) (x := w433116 a x) r
  refine le_antisymm (Real.sSup_le (fun t ht => ?_) (by linarith)) ?_
  · rcases le_or_gt t a with w630299 | w630299
    · linarith
    · linarith [le_csSup (w373457 (w660696 h ha.le).2 hr) (shift t w630299 ht)]
  have : sSup (v834982 I (w433116 a x) r) ≤ sSup (v834982 I x r) - a := Real.sSup_le (fun c hc => by
    obtain ⟨hc, e⟩ := (w141508 c).1 hc
    linarith [le_csSup w137818 (show c + a ∈ v834982 I x r from ⟨by linarith, e⟩)]) (by linarith)
  linarith

theorem w660813 (m : w915910 N) (hx : x.v887503) (h : x.w892331 I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (w142571.F (x a))) ⊞₂ m.F (w433116 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY : v973332.w662836 (x a) I := h.pos a ha'
  have step : ((w142571.F (x a)).v563462 a).v887503 := w348829.scale (w687185 hY) ha'
  have w817401 : ((w142571.F (x a)).v563462 a).w892331 I := (w861120 hY).v563462 ha'
  obtain ⟨w398820, w784909⟩ := w660696 h ha'.le
  obtain ⟨-, facts, -⟩ := w159699.v075138 m.mass w348829 m.normal
  obtain ⟨T, hT⟩ := h.high
  have w785823 : ∀ t, 0 < t → ∃ s, (w142571.F (x a)).v563462 a t = x s := fun t ht => by
    rw [w292471 _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, ⟨T, hT.symm⟩]
  have w397499 : ∀ t, 0 < t → ∃ s, w433116 a x t = x s := fun t ht => ⟨t + a, w187229 _ ht⟩
  rw [← (facts _ (w687185 hY)).2.2.2 a ha.ne']
  refine w892687 m hx step w398820
    (w827819 h.mono hx step h w817401 (fun t _ => ⟨t, rfl⟩) w785823)
    (w827819 h.mono hx w398820 h w784909 (fun t _ => ⟨t, rfl⟩) w397499)
    (w827819 h.mono step w398820 w817401 w784909 w785823 w397499) fun r hr => ?_
  rw [w748756 hx h hr, w748756 step w817401 hr, w748756 w398820 w784909 hr]
  exact w572101 h ha' first hr

end w357961.w226869
