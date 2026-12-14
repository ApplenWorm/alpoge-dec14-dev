module
public import P.M30832
import P.M91774

@[expose] public section
open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388
open w080701
variable {p m : ℕ}

def low (p m d : ℕ) : w943200 p m := Finsupp.supported _ _ (Set.Iio d)

def w820074 (a : w617383 p m) : Prop := ∃ g : w234091 p m, w080701.v099498 g 0 = a

variable [Fact p.Prime] {A A' N N' C C' : w943200 p m} {g g' : w234091 p m} {d : ℕ} {j : Fin d → ℕ}

theorem w738029 : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem w049001 : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => ?_⟩
  · refine ⟨s.sup (fun a => a.support.sup id) + 1, hs ▸ Submodule.span_le.2 fun a ha l hl => ?_⟩
    exact Nat.lt_succ_of_le ((Finset.le_sup (f := id) hl).trans (Finset.le_sup (f := fun a => a.support.sup id) ha))
  · have : Finite (low p m d) := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp (Set.Iio d)).symm.toEquiv
    exact w738029.2 (Finite.of_injective _ (Submodule.inclusion_injective le))

theorem w415338.w333862 (h : w415338 N) : ¬ N.FG := fun fg => by
  obtain ⟨d, le⟩ := w049001.1 fg
  obtain ⟨l, mem, w641148⟩ := (Eventually.and h (eventually_ge_atTop d)).exists
  have : l ∈ (v663444 l : w617383 p m).support := by simpa using w389867.one_ne_zero'
  exact absurd (le mem this) (not_lt.2 w641148)

theorem w415338.mono (h : w415338 N) (le : N ≤ N') : w415338 N' := Eventually.mono h fun _ hl => le hl
theorem w415338.v467638 (h : w415338 N) (h' : w415338 N') : w415338 (N ⊓ N') := h.and h'
theorem w529565 : w415338 (⊤ : w943200 p m) := .of_forall fun _ => trivial
theorem w810339 (g : w234091 p m) (d : ℕ) : w415338 (w278090 g d) := by
  filter_upwards [g.2, eventually_ge_atTop d] with l fixed w641148
  exact Submodule.subset_span ⟨l, w641148, fixed⟩

theorem w995239 (g : w234091 p m) (l : ℕ) : w415338 (hyp g l) := by
  filter_upwards [g.2, eventually_ne_atTop l] with k fixed ne
  exact Submodule.subset_span ⟨k, ne, fixed⟩

theorem w616680 (a : w617383 p m) (i : ℕ) : (v642264 a i).FG := Submodule.fg_span_singleton _
theorem w656289 (g : w234091 p m) (j : Fin d → ℕ) : (v930599 g j).FG := Submodule.fg_iSup _ fun _ => w616680 _ _
theorem w458535 (d : ℕ) : (low p m d).FG := w049001.2 ⟨d, le_rfl⟩
theorem w938530 (h : N'.FG) (le : N ≤ N') : N.FG := by
  obtain ⟨d, le'⟩ := w049001.1 h
  exact w049001.2 ⟨d, le.trans le'⟩

theorem w480725.v479243 (h : w480725 N) (h' : w480725 N') : w480725 (N ⊔ N') := by
  rcases h with h | h
  · exact h'.imp h.sup fun h' => h'.mono le_sup_right
  · exact .inr (h.mono le_sup_left)

theorem w480725.v467638 (h : w480725 N) (h' : w480725 N') : w480725 (N ⊓ N') := by
  rcases h with h | h
  · exact .inl (w938530 h inf_le_left)
  · exact h'.imp (fun h' => w938530 h' inf_le_right) h.v467638

theorem v265048.w207211 (h : v265048 g N) : w480725 N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact .inl (w656289 g j)
  · exact .inr ((w810339 g d).mono le_sup_right)

theorem w858603.w207211 {l : ℕ} (h : w858603 g l N) : w480725 N := h.imp And.left And.left
private theorem w707779 (d : ℕ) : low p m d = v930599 1 fun _ : Fin d => m + 1 := by
  rw [w389867.w719597, low, Finsupp.supported_eq_span_single]
  rfl

private theorem w003388 (g : w234091 p m) (d : ℕ) : IsCompl (v930599 g fun _ : Fin d => m + 1) (w278090 g d) := by
  simpa only [w389867.w719597, w278090, Set.compl_Iio] using w389867.w975285 g (Set.Iio d)

private theorem w370996 (d : ℕ) : IsCompl (low p m d) (w278090 1 d) := w707779 (p := p) (m := m) d ▸ w003388 1 d

theorem w024065 (h : ∀ l, d ≤ l → v663444 l ∈ C) : C = C ⊓ low p m d ⊔ w278090 1 d := by
  have le : w278090 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  rw [inf_sup_assoc_of_le _ le, (w370996 d).sup_eq_top, inf_top_eq]

theorem w402691 (d : ℕ) : IsCompl (low p m d) (w278090 1 d) :=
  w370996 d

theorem w546812 (g : w234091 p m) (l : ℕ) : IsCompl (.span _ {w080701.v099498 g l}) (hyp g l) := by
  simpa only [hyp, Set.image_singleton] using w389867.w975285 g {l}

theorem w483624 (g : w234091 p m) (d : ℕ) : IsCompl (v930599 g fun _ : Fin d => m + 1) (w278090 g d) :=
  w003388 g d

theorem w129485 (N : w943200 p m) : v481252 1 N = N :=
  Submodule.map_id N

theorem w873907 (g g' : w234091 p m) (N : w943200 p m) : v481252 (g * g') N = v481252 g (v481252 g' N) :=
  Submodule.map_comp _ _ N

theorem w426864 : v481252 g (N ⊔ N') = v481252 g N ⊔ v481252 g N' := Submodule.map_sup _ _ _
theorem w333718 : v481252 g (N ⊓ N') = v481252 g N ⊓ v481252 g N' := Submodule.map_inf _ g.1.injective
theorem w232185 : v481252 g (⊥ : w943200 p m) = ⊥ := Submodule.map_bot _

theorem w002690 (s : Set (w617383 p m)) : v481252 g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ s

theorem w295315 (a : w617383 p m) (i : ℕ) : v481252 g (v642264 a i) = v642264 (g.1 a) i := by
  rw [v642264, w002690, Set.image_singleton, map_smul, v642264]

theorem w251338 : v481252 g (v930599 g' j) = v930599 (g * g') j := by
  rw [v930599, v481252, Submodule.map_iSup]
  exact iSup_congr fun l => w295315 _ _

theorem w035008 (l : ℕ) : v481252 g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, w002690, ← Set.image_comp]
  rfl

theorem w491067 : (v481252 g N).FG ↔ N.FG := by
  refine ⟨fun h => ?_, fun h => h.map _⟩
  rw [← w129485 N, ← inv_mul_cancel g, w873907]
  exact h.map _

theorem w936807 : w415338 (v481252 g N) ↔ w415338 N := by
  refine eventually_congr (Eventually.mono g.2 fun l fixed => ⟨?_, fun h => ⟨_, h, fixed⟩⟩)
  rintro ⟨a, ha, e⟩
  obtain rfl : a = v663444 l := g.1.injective (e.trans fixed.symm)
  exact ha

theorem w480725.v481252 (h : w480725 N) (g : w234091 p m) : w480725 (v481252 g N) := h.imp w491067.2 w936807.2

theorem w858603.v481252 {l : ℕ} (h : w858603 g' l N) (g : w234091 p m) : w858603 (g * g') l (v481252 g N) := by
  refine h.imp (fun h => ⟨w491067.2 h.1, ?_⟩) fun h => ⟨w936807.2 h.1, _, h.2, rfl⟩
  rw [← w035008]
  exact Submodule.map_mono h.2

private theorem w200879 (h : w666990.w231743 g d) : v481252 g (low p m d) ≤ low p m d := by
  conv_lhs => rw [low, Finsupp.supported_eq_span_single, w002690]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ k hk
  exact Finset.mem_range.1 (h.2 l hl hk)

theorem w952789 (g : w234091 p m) : ∀ᶠ d in atTop,
    v481252 g (low p m d) = low p m d ∧ w278090 g d = w278090 1 d ∧ (v930599 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [w666990.w902114 g, w666990.w902114 g⁻¹] with d h h'
  have w990904 : v481252 g (low p m d) = low p m d := by
    refine le_antisymm (w200879 h) ?_
    conv_lhs => rw [← w129485 (low p m d), ← mul_inv_cancel g, w873907]
    exact Submodule.map_mono (w200879 h')
  refine ⟨w990904, congrArg (Submodule.span _) (Set.image_congr h.1), ?_⟩
  rw [← w990904, w707779, w251338, mul_one]

theorem w103036 (a : w617383 p m) : v642264 a (m + 1) = .span _ {a} := by simp [v642264]
theorem w232462 (a : w617383 p m) : v642264 a 0 = ⊥ := by
  rw [v642264, w389867.v534788 (Nat.sub_zero _).ge, zero_smul, Submodule.span_zero_singleton]

theorem w582036 (a : w617383 p m) {i i' : ℕ} (h : i ≤ i') : v642264 a i ≤ v642264 a i' := by
  obtain ⟨c, hc⟩ := pow_dvd_pow (p : ZMod (p ^ (m + 1))) (Nat.sub_le_sub_left h (m + 1))
  rw [v642264, Submodule.span_singleton_le_iff_mem, hc, mul_comm, mul_smul]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

private theorem w713904 (g : w234091 p m) (l : ℕ) : w135277 (w080701.v099498 g l) ≠ 0 := fun zero => by
  have w174628 : (p : ZMod (p ^ (m + 1))) ^ m • w080701.v099498 g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := w389867.w230817.1 (DFunLike.congr_fun zero k)
    rw [Finsupp.smul_apply, hc, smul_eq_mul, ← mul_assoc, ← pow_succ, w389867.v534788 le_rfl, zero_mul]
    rfl
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at w174628
  exact w389867.w267035 le_rfl w174628

theorem w201716 {a : w617383 p m} : w820074 a ↔ w135277 a ≠ 0 := by
  refine ⟨fun ⟨g, e⟩ => e ▸ w713904 g 0, fun h => ?_⟩
  obtain ⟨g, hg⟩ := w911203 (fun _ : Fin 1 => a) (linearIndependent_unique_iff.2 h) Fin.valEmbedding
  exact ⟨g, hg 0⟩

theorem w601781 (g : w234091 p m) (l : ℕ) : w820074 (w080701.v099498 g l) :=
  w201716.2 (w713904 g l)

set_option linter.unusedVariables false in
theorem w384319 (hj : ∀ l, j l ≤ m + 1) {a : w617383 p m} : a ∈ v930599 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧ ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [w389867.w941024, w389867.v936090]
  refine ⟨fun h => ⟨fun l => ?_, fun l hl => ?_⟩, fun h l => ?_⟩
  · simpa only [dite_eq_left l.2] using h l
  · simpa only [dite_eq_right (not_lt.2 hl), w389867.w541646] using h l
  · by_cases hl : l < d
    · simpa only [dite_eq_left hl] using h.1 ⟨l, hl⟩
    · simpa only [dite_eq_right hl, w389867.w541646] using h.2 l (not_lt.1 hl)

theorem w105346 (hj : ∀ l, j l ≤ m + 1) {a : w617383 p m} {i : ℕ} (hi : i ≤ m + 1) : v642264 a i ≤ v930599 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [v642264, Submodule.span_singleton_le_iff_mem, w384319 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · have := hj l
    rw [w389867.w011503 (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by omega]
  · rw [← w389867.w541646, w389867.w011503 le_rfl, Nat.sub_sub_self hi]

theorem w359324 {d' : ℕ} (h : d ≤ d') :
    v930599 g j = v930599 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [w389867.w941024, w389867.w941024]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · simp [hl]

theorem w292403 {d' : ℕ} (h : d ≤ d') : v930599 g j ⊔ w278090 g d =
    (v930599 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ w278090 g d' := by
  rw [w389867.w941024, w389867.w941024, w389867.w342276, w389867.w342276, w389867.w426821, w389867.w426821]
  refine congrArg _ (funext fun l => ?_)
  by_cases hl : l < d
  · simp [hl, hl.trans_le h]
  · by_cases hl' : l < d' <;> simp [hl, hl']

theorem w530420 (hj : ∀ l, j l ≤ m + 1) :
    (v930599 g j ⊔ w278090 g d) ⊓ (v930599 g fun _ : Fin d => m + 1) = v930599 g j := by
  have le : v930599 g j ≤ v930599 g fun _ : Fin d => m + 1 := iSup_mono fun l => w582036 _ (hj l)
  rw [sup_inf_assoc_of_le _ le, (w003388 g d).symm.inf_eq_bot, sup_bot_eq]

private theorem w845551 (j : Fin (d + 1) → ℕ) :
    v930599 g j = (v930599 g fun l : Fin d => j l.castSucc) ⊔ v642264 (w080701.v099498 g d) (j (Fin.last d)) := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (iSup_le fun l => ?_) ?_)
  · induction l using Fin.lastCases with
    | last => exact le_sup_right
    | cast l => exact le_sup_of_le_left (le_iSup (fun l : Fin d => v642264 (w080701.v099498 g l) (j l.castSucc)) l)
  · exact le_iSup (fun l : Fin (d + 1) => v642264 (w080701.v099498 g l) (j l)) l.castSucc
  · exact le_iSup (fun l : Fin (d + 1) => v642264 (w080701.v099498 g l) (j l)) (Fin.last d)

private theorem w679061 (i i' : ℕ) : v930599 g ![i, i'] = v642264 (w080701.v099498 g 0) i ⊔ v642264 (w080701.v099498 g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_) (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  induction l using Fin.cases with
  | zero => exact le_sup_left
  | succ l => exact Subsingleton.elim 0 l ▸ le_sup_right

theorem w849368 (g : w234091 p m) (s) : ∃ g' : w234091 p m, w080701.v099498 g' 0 = w080701.v099498 g 0 + s • w080701.v099498 g 1 ∧
    (∀ l, l ≠ 0 → w080701.v099498 g' l = w080701.v099498 g l) ∧ w788448 g s = v930599 g' ![m + 1, m] := by
  obtain ⟨t, zero, off⟩ := w389867.w484661 (p := p) (m := m) s
  have zero' : w080701.v099498 (g * t) 0 = w080701.v099498 g 0 + s • w080701.v099498 g 1 := by
    rw [← map_smul, ← map_add, ← zero]
    rfl
  have w566051 : ∀ l, l ≠ 0 → w080701.v099498 (g * t) l = w080701.v099498 g l := fun l hl => congrArg g.1 (off l hl)
  refine ⟨g * t, zero', w566051, ?_⟩
  rw [w679061, w103036, zero', w566051 1 one_ne_zero, v642264, Nat.add_sub_cancel_left, pow_one, w788448, Submodule.span_insert]

theorem w623541 (g : w234091 p m) : (.span _ {w080701.v099498 g 0, w080701.v099498 g 1} : w943200 p m) = v930599 g ![m + 1, m + 1] := by
  rw [w679061, w103036, w103036, Submodule.span_insert]

theorem v941511 (h : A.FG ∨ w415338 N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have fin : ∀ A : w943200 p m, A.FG → N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := fun A hA =>
    have : Finite A.toAddSubgroup := w738029.1 hA
    AddSubgroup.index_ne_zero_of_finite
  rcases h with h | h
  · exact fin A h
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    have le : w278090 1 d ≤ N := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hd l hl)
    have top : low p m d ⊔ N = ⊤ := top_unique ((w370996 d).sup_eq_top.ge.trans (sup_le_sup_left le _))
    refine fun zero => fin _ (w458535 d) ?_
    rw [← AddSubgroup.relIndex_sup_right, ← Submodule.sup_toAddSubgroup, top]
    exact AddSubgroup.relIndex_eq_zero_of_le_right le_top zero

theorem w424097 (h : A ≤ N) : w339841 A N = 0 := by
  rw [w339841, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem w836639 (A N : w943200 p m) : w339841 A (A ⊓ N) = w339841 A N := by
  rw [w339841, w339841, ← AddSubgroup.inf_relIndex_left A.toAddSubgroup N.toAddSubgroup]
  rfl

theorem w874460 (A N : w943200 p m) : w339841 (A ⊔ N) N = w339841 A N := by
  rw [w339841, w339841, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_right]

theorem w069449 {N'' : w943200 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ w415338 N'') :
    w339841 N N'' = w339841 N N' + w339841 N' N'' := by
  have mul := AddSubgroup.relIndex_mul_relIndex N''.toAddSubgroup N'.toAddSubgroup N.toAddSubgroup h₁ h₂
  have ne := v941511 h
  rw [← mul, mul_ne_zero_iff] at ne
  rw [w339841, ← mul, Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.2 ne.1) (Nat.cast_ne_zero.2 ne.2), add_comm]
  rfl

theorem w125596 (h : N.FG) (h' : N'.FG) : w339841 (N ⊔ N') ⊥ + w339841 (N ⊓ N') ⊥ = w339841 N ⊥ + w339841 N' ⊥ := by
  rw [w069449 bot_le le_sup_right (.inl (h.sup h')), w069449 (N := N) bot_le inf_le_left (.inl h), w874460,
    w836639]
  ring

private theorem w553034 (g : w234091 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) : w339841 (v642264 (w080701.v099498 g l) i) ⊥ = i := by
  have w264994 : ∀ x : w617383 p m, (Submodule.span (ZMod (p ^ (m + 1))) {x}).toAddSubgroup = .zmultiples x := fun x => by
    refine le_antisymm (fun y hy => ?_) (AddSubgroup.zmultiples_le_of_mem (Submodule.mem_span_singleton_self x))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]
    exact AddSubgroup.nsmul_mem_zmultiples x k
  have inj : Function.Injective (LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) _ (w080701.v099498 g l)) := fun c c' e => by
    have : g.1 (c • v663444 l) = g.1 (c' • v663444 l) := by simpa only [map_smul, LinearMap.toSpanSingleton_apply] using e
    simpa using DFunLike.congr_fun (g.1.injective this) l
  have order := addOrderOf_injective (LinearMap.toSpanSingleton _ _ (w080701.v099498 g l)).toAddMonoidHom inj
    ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))
  rw [w389867.w382320 hi] at order
  have one_lt : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  rw [w339841, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left, v642264, w264994, Nat.card_zmultiples]
  erw [order]
  rw [Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one one_lt, mul_one]

theorem w832138 (hj : ∀ l, j l ≤ m + 1) : w339841 (v930599 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [w424097 (A := v930599 g j) (iSup_le fun l : Fin 0 => l.elim0), Finset.univ_eq_empty, Finset.sum_empty]
  | succ d ih =>
    have low : (v930599 g fun l : Fin d => j l.castSucc) ≤ v930599 g fun _ : Fin d => m + 1 :=
      iSup_mono fun l => w582036 _ (hj _)
    have high : v642264 (w080701.v099498 g d) (j (Fin.last d)) ≤ w278090 g d :=
      ((w582036 _ (hj _)).trans (w103036 _).le).trans (Submodule.span_mono (by simpa using ⟨d, le_rfl, rfl⟩))
    have w391512 := w125596 (w656289 g fun l : Fin d => j l.castSucc) (w616680 (w080701.v099498 g d) (j (Fin.last d)))
    rw [((w003388 g d).disjoint.mono low high).eq_bot, w424097 le_rfl, add_zero, ← w845551,
      ih fun l => hj _, w553034 g d (hj _)] at w391512
    rw [w391512, Fin.sum_univ_castSucc]

theorem w573973 {a : w617383 p m} (ha : w820074 a) {i : ℕ} (hi : i ≤ m + 1) : w339841 (v642264 a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact w553034 g 0 hi

theorem w679818 (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    w339841 N A' = w339841 (N ⊓ A) ⊥ ∧ w339841 ⊤ (N ⊔ A') = w339841 A N := by
  constructor
  · have w821279 : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
    rw [← w836639 N A']
    conv_lhs => enter [1]; rw [hN]
    rw [w874460, ← w836639, w821279]
  · have top : A ⊔ (N ⊔ A') = ⊤ := top_unique (h.sup_eq_top.ge.trans (sup_le_sup_left le_sup_right _))
    have part : N ⊔ A' = N ⊓ A ⊔ A' := by
      conv_lhs => rw [hN]
      rw [sup_assoc, sup_eq_right.2 (inf_le_right : N ⊓ A' ≤ A')]
    have meet : A ⊓ (N ⊔ A') = A ⊓ N := by
      rw [part, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
    rw [← top, w874460, ← w836639, meet, w836639]

end w357961.w560388
