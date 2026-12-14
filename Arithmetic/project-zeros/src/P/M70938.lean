module

public import P.M76592
public import P.M70545
import P.M12953

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace w357961.v174784.w011344
variable {I : Finset w656522}

theorem w673864 (I : Finset w656522) : w536605 I (⊤ : v973332 w656522) = 0 := by
  unfold w536605
  exact expect_eq_zero fun a _ => by simp [Setoid.top_def]

open Classical in
private theorem w933749 (Y : v973332 w656522) (a : v176951 I) :
    (0 : ℝ) < dens (univ.filter fun b : v176951 I => Y (v973109 I a) (v973109 I b)) := by
  exact_mod_cast Nonempty.dens_pos ⟨a, mem_filter.2 ⟨mem_univ _, Y.iseqv.refl _⟩⟩

private theorem w976547 (ω : v257026 w656522) : w253013 I ω (v973109 I fun n => ω n) :=
  w359708.w947243.2 fun n hn => by simp [v973109, hn]

theorem w167044 {Y Y' : v973332 w656522} (hY : Y.w662836 I) (h : Y < Y') : w536605 I Y' < w536605 I Y := by
  classical
  obtain ⟨hle, hn⟩ := lt_iff_le_not_ge.1 h
  obtain ⟨ω, ω', h1, h2⟩ : ∃ ω ω', Y' ω ω' ∧ ¬ Y ω ω' := by
    by_contra! H
    exact hn fun a b hab => H a b hab
  have F : ∀ {ω}, Y' ω (v973109 I fun n => ω n) := (hY.trans hle) (w976547 _)
  have sub (a : v176951 I) : (univ.filter fun b : v176951 I => Y (v973109 I a) (v973109 I b)) ⊆
      univ.filter fun b => Y' (v973109 I a) (v973109 I b) :=
    fun b hb => mem_filter.2 ⟨mem_univ _, hle (mem_filter.1 hb).2⟩
  have w833695 := (ssubset_iff_of_subset (sub fun n => ω n)).2 ⟨fun n => ω' n,
    mem_filter.2 ⟨mem_univ _, Y'.iseqv.trans (Y'.iseqv.symm F) (Y'.iseqv.trans h1 F)⟩,
    fun hb => h2 <| Y.iseqv.trans (hY (w976547 ω)) <|
      Y.iseqv.trans (mem_filter.1 hb).2 (Y.iseqv.symm (hY (w976547 ω')))⟩
  unfold w536605
  exact expect_lt_expect (fun a _ => neg_le_neg (Real.log_le_log (w933749 Y a)
    (by exact_mod_cast dens_le_dens (sub a)))) ⟨fun n => ω n, mem_univ _, neg_lt_neg
    (Real.log_lt_log (w933749 Y _) (by exact_mod_cast dens_lt_dens w833695))⟩

private theorem v791119 {a b k : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ∀ h ∈ Set.Ioc a b, f h = k) :
    IntervalIntegrable f volume a b ∧ ∫ h in a..b, f h = k * (b - a) := by
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((integrableOn_const (C := k) measure_Ioc_lt_top.ne).congr_fun (fun h hh => (hf h hh).symm)
      measurableSet_Ioc), ?_⟩
  rw [intervalIntegral.integral_congr_ae (g := fun _ => k) (.of_forall fun h hh =>
    hf h (by rwa [Set.uIoc_of_le hab] at hh)), intervalIntegral.integral_const, smul_eq_mul,
    mul_comm]

theorem w172204 {q : ℕ} (E : Fin (q + 1) → ℝ) (hE : Antitone E) (f : ℝ → ℝ)
    (c : Fin q → ℝ) (hf : ∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) :
    ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) := by
  suffices ∀ q (E : Fin (q + 1) → ℝ), Antitone E → ∀ c : Fin q → ℝ,
      (∀ i : Fin q, ∀ h ∈ Set.Ioc (E i.succ) (E i.castSucc), f h = c i) →
      IntervalIntegrable f volume (E (Fin.last q)) (E 0) ∧
        ∫ h in E (Fin.last q)..E 0, f h = ∑ i, c i * (E i.castSucc - E i.succ) from
    (this q E hE c hf).2
  intro q
  induction q with
  | zero =>
    intro E _ c _
    exact ⟨.refl, by rw [Fin.sum_univ_zero]; exact intervalIntegral.integral_same⟩
  | succ q ih =>
    intro E hE c hf
    obtain ⟨w674330, h1⟩ := ih (E ∘ Fin.succ) (hE.comp_monotone (Fin.strictMono_succ.monotone))
      (c ∘ Fin.succ) fun i h hh => hf i.succ h
        (by simpa only [Function.comp_apply, Fin.succ_castSucc] using hh)
    obtain ⟨i0, h0⟩ := v791119 (hE (Fin.castSucc_lt_succ (i := (0 : Fin (q + 1)))).le) (hf 0)
    simp only [Function.comp_apply, Fin.succ_last, Nat.succ_eq_add_one, Fin.castSucc_zero]
      at w674330 h1 i0 h0
    refine ⟨w674330.trans i0, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals w674330 i0, h1, h0, Fin.sum_univ_succ]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc]
    ring

structure w150768 (I : Finset w656522) where
  q : ℕ
  Y : Fin (q + 1) → v973332 w656522
  mono : StrictMono Y
  bot : Y 0 = w253013 I
  top : Y (Fin.last q) = ⊤

theorem w589340 {S : Set (v973332 w656522)} (hS : S.Finite) (hc : IsChain (· ≤ ·) S)
    (hI : ∀ Y ∈ S, v973332.w662836 Y I) : ∃ c : w150768 I, ∀ Y ∈ S, ∃ m, c.Y m = Y := by
  classical
  have hT := (hS.insert ⊤).insert (w253013 I)
  have lo : ∀ Y ∈ insert (w253013 I) (insert ⊤ S), w253013 I ≤ Y := by
    rintro Y (rfl | rfl | hY)
    exacts [le_rfl, le_top, hI Y hY]
  have ch : IsChain (· ≤ ·) (insert (w253013 I) (insert ⊤ S)) :=
    (hc.insert fun _ _ _ => .inr le_top).insert fun b hb _ => .inl (lo b (.inr hb))
  let F := hT.toFinset
  let _ : LinearOrder F := { (inferInstance : PartialOrder F) with
    le_total := fun a b => ch.total (hT.mem_toFinset.1 a.2) (hT.mem_toFinset.1 b.2)
    toDecidableLE := Classical.decRel _ }
  have mem {Y} (h : Y ∈ insert (w253013 I) (insert ⊤ S)) : Y ∈ F := hT.mem_toFinset.2 h
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card F = q + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨⟨_, mem (.inl rfl)⟩⟩)).symm⟩
  let e := monoEquivOfFin F hq
  refine ⟨⟨q, fun m => (e m).1, Subtype.strictMono_coe _ |>.comp e.strictMono, ?_, ?_⟩,
    fun Y hY => ⟨e.symm ⟨Y, mem (.inr (.inr hY))⟩, by simp⟩⟩
  · exact le_antisymm ((e.monotone (Fin.zero_le _)).trans_eq
      (e.apply_symm_apply ⟨_, mem (.inl rfl)⟩)) (lo _ (hT.mem_toFinset.1 (e 0).2))
  · exact le_antisymm le_top
      ((e.apply_symm_apply ⟨⊤, mem (.inr (.inl rfl))⟩).symm.trans_le (e.monotone (Fin.le_last _)))

namespace w150768
variable (c : w150768 I)

theorem on (m : Fin (c.q + 1)) : (c.Y m).w662836 I := by
  rw [v973332.w662836, ← c.bot]
  exact c.mono.monotone (Fin.zero_le m)

def e (i : Fin c.q) : ℝ := w536605 I (c.Y i.castSucc) - w536605 I (c.Y i.succ)

theorem w643486 : StrictAnti fun m => w536605 I (c.Y m) :=
  fun _ _ h => w167044 (c.on _) (c.mono h)

theorem w126749 (i : Fin c.q) : 0 < c.e i :=
  sub_pos.2 (c.w643486 (Fin.castSucc_lt_succ (i := i)))

structure w143928 (x : w142571 w656522) (ξ : Fin c.q → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ ξ i
  eq : ∀ t, 0 < t → ∃ m, x t = c.Y m ∧ ∀ i : Fin c.q, m ≤ i.castSucc ↔ t ≤ ξ i

variable {c} {x x' : w142571 w656522} {ξ w005195 : Fin c.q → ℝ}

private theorem w056754 (hx : w338030 I x) {t : ℝ} (ht : 0 < t) : x.v377247 I t = x t :=
  sup_eq_left.2 (hx.2.pos t ht)

private theorem w973127 (hx : w338030 I x) {t : ℝ} (ht : t ≤ 0) : x.v377247 I t = w253013 I := by
  rw [w142571.v377247, hx.1.2 t ht, bot_sup_eq]

theorem w772661 (hx : w338030 I x) (h : ∀ t, ∃ m, c.Y m = x.v377247 I t) : ∃ ξ, c.w143928 x ξ := by
  obtain ⟨t₀, ht₀⟩ := hx.2.high
  have zero (i : Fin c.q) : (0 : ℝ) ∈ {t | x t ≤ c.Y i.castSucc} :=
    (hx.1.2 0 le_rfl).trans_le bot_le
  have bdd (i : Fin c.q) : BddAbove {t | x t ≤ c.Y i.castSucc} := by
    refine ⟨t₀, fun t (ht : x t ≤ _) => le_of_not_gt fun hlt => ?_⟩
    have h1 := (hx.2.mono hlt.le).trans ht
    rw [ht₀, ← c.top] at h1
    exact (c.mono (Fin.castSucc_lt_last i)).not_ge h1
  refine ⟨fun i => sSup {t | x t ≤ c.Y i.castSucc}, fun i => le_csSup (bdd i) (zero i),
    fun t ht => ?_⟩
  obtain ⟨m, hm⟩ := h t
  rw [w056754 hx ht] at hm
  refine ⟨m, hm.symm, fun i => ⟨fun hmi => le_csSup (bdd i) ?_, fun hti => ?_⟩⟩
  · exact hm.symm.trans_le (c.mono.monotone hmi)
  by_contra hmi
  obtain ⟨ε, hε, hl⟩ := hx.2.left t
  obtain ⟨s, hs : x s ≤ _, w082701⟩ :=
    exists_lt_of_lt_csSup ⟨0, zero i⟩ ((sub_lt_self t hε).trans_le hti)
  have : x t ≤ c.Y i.castSucc := by
    rcases le_or_gt t s with h1 | h1
    · exact (hx.2.mono h1).trans hs
    · exact (hl s ⟨w082701, h1.le⟩).symm.trans_le hs
  exact (c.mono (not_le.1 hmi)).not_ge (hm.trans_le this)

theorem w020489 : c.w143928 w142571.v665726 0 :=
  ⟨fun _ => le_rfl, fun t ht => ⟨Fin.last _, by simp [w142571.v665726, w142571.F, ht.not_ge, c.top],
    fun i => by simp [(Fin.castSucc_lt_last i).not_ge, ht.not_ge]⟩⟩

theorem w143928.w745815 (h : c.w143928 x ξ) {y : ℝ} (hy : 0 ≤ y) : c.w143928 (w745815 x y) (y • ξ) := by
  rcases hy.eq_or_lt with rfl | hy
  · simpa [v174784.w745815] using w020489
  refine ⟨fun i => mul_nonneg hy.le (h.nonneg i), fun t ht => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq (t / y) (div_pos ht hy)
  exact ⟨m, by simp [v174784.w745815, hy.not_ge, w142571.v563462, hm], fun i => by
    rw [hi, div_le_iff₀' hy]; rfl⟩

theorem w143928.v538031 (h : c.w143928 x ξ) (hx : w338030 I x) (i : Fin c.q) {s : ℝ}
    (hs : s ∈ Set.Ioc (w536605 I (c.Y i.succ)) (w536605 I (c.Y i.castSucc))) : x.v538031 I s = ξ i := by
  have key (m) : s ≤ w536605 I (c.Y m) ↔ m ≤ i.castSucc := by
    refine ⟨fun hm => not_lt.1 fun H => ?_, fun hm => hs.2.trans (c.w643486.antitone hm)⟩
    exact (hs.1.trans_le hm).not_ge (c.w643486.antitone (Fin.castSucc_lt_iff_succ_le.1 H))
  have : {t | s ≤ w536605 I (x.v377247 I t)} = Set.Iic (ξ i) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · simp [w973127 hx ht, ← c.bot, key, ht.trans (h.nonneg i)]
    · obtain ⟨m, hm, hi⟩ := h.eq t ht
      simp [w056754 hx ht, hm, key, hi]
  rw [w142571.v538031, this, csSup_Iic]

theorem w143928.w401833 (h : c.w143928 x ξ) (h' : c.w143928 x' w005195) (hx : w338030 I x) (hx' : w338030 I x') :
    w142571.w401833 I x x' = ∑ i, ξ i * w005195 i * c.e i := by
  have := w172204 (fun m => w536605 I (c.Y m)) c.w643486.antitone
    (fun s => x.v538031 I s * x'.v538031 I s) (fun i => ξ i * w005195 i)
    fun i s hs => by rw [h.v538031 hx i hs, h'.v538031 hx' i hs]
  simp only [c.top, c.bot, w673864] at this
  exact this

private theorem w914736 {n : ℕ} (a b : Fin (n + 1))
    (H : ∀ i : Fin n, b ≤ i.castSucc → a ≤ i.castSucc) : a ≤ b := by
  rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  exacts [H j le_rfl, Fin.le_last a]

open Classical in
theorem w143928.w062555 (h : c.w143928 x ξ) : w947874 x ((univ.image ξ).filter (0 < ·)) := by
  refine ⟨fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  obtain ⟨m, hm, hi⟩ := h.eq s hs
  obtain ⟨m', hm', hi'⟩ := h.eq t (hs.trans_le hst)
  have iff (i : Fin c.q) : m ≤ i.castSucc ↔ m' ≤ i.castSucc := by
    rw [hi, hi']
    exact ⟨fun hsi => (hE _ (mem_filter.2 ⟨mem_image_of_mem _ (mem_univ i),
      hs.trans_le hsi⟩)).resolve_left hsi.not_gt, hst.trans⟩
  rw [hm, hm', le_antisymm (w914736 _ _ fun i => (iff i).2)
    (w914736 _ _ fun i => (iff i).1)]

theorem w143928.w211324 (h : c.w143928 x ξ) {E : Finset ℝ} (hE : w947874 x E) {i : Fin c.q}
    (hi : 0 < ξ i) : ξ i ∈ E := by
  by_contra hn
  have ev : ∀ᶠ t in 𝓝[>] ξ i, ξ i < t ∧ ∀ e ∈ E, e < ξ i ∨ t ≤ e := by
    refine (eventually_mem_nhdsWithin (a := ξ i) (s := Set.Ioi _)).and
      ((eventually_all_finset E).2 fun e he => ?_)
    rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem he hn) with hl | hl
    · exact .of_forall fun _ => .inl hl
    · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hl)).mono
        fun _ => .inr
  obtain ⟨t, ht, w021880⟩ := ev.exists
  obtain ⟨m, hm, hmi⟩ := h.eq _ hi
  obtain ⟨m', hm', w356344⟩ := h.eq t (hi.trans ht)
  have := hE.2 _ _ hi ht.le w021880
  rw [hm, hm'] at this
  exact ht.not_ge ((w356344 i).1 (c.mono.injective this ▸ (hmi i).2 le_rfl))

end w150768

theorem w777249 {x x' : w142571 w656522} (hx : w338030 I x) (hx' : w338030 I x')
    (hc : w142571.w882850 I x x') :
    ∃ (c : w150768 I) (ξ w005195 : Fin c.q → ℝ), c.w143928 x ξ ∧ c.w143928 x' w005195 := by
  have mono {z : w142571 w656522} (hz : w338030 I z) : Monotone (z.v377247 I) :=
    fun _ _ hst => sup_le_sup_right (hz.2.mono hst) _
  have fin {z : w142571 w656522} (hz : w338030 I z) : (Set.range (z.v377247 I)).Finite :=
    (hz.2.finite.image (· ⊔ w253013 I)).subset (Set.range_subset_iff.2 fun t => ⟨z t, ⟨t, rfl⟩, rfl⟩)
  obtain ⟨c, w234599⟩ := w589340 (S := Set.range (x.v377247 I) ∪ Set.range (x'.v377247 I))
    ((fin hx).union (fin hx'))
    (by
      rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩) _ (⟨t, rfl⟩ | ⟨t, rfl⟩) -
      · exact (le_total s t).imp (fun h => mono hx h) (fun h => mono hx h)
      · exact hc.2.2 s t
      · exact (hc.2.2 t s).symm
      · exact (le_total s t).imp (fun h => mono hx' h) (fun h => mono hx' h))
    (by rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact le_sup_right)
  obtain ⟨ξ, h⟩ := w150768.w772661 hx fun t => w234599 _ (.inl ⟨t, rfl⟩)
  obtain ⟨w005195, h'⟩ := w150768.w772661 hx' fun t => w234599 _ (.inr ⟨t, rfl⟩)
  exact ⟨c, ξ, w005195, h, h'⟩

end w357961.v174784.w011344
