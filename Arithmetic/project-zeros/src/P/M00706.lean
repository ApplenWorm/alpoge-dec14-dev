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

private theorem w601763 (d : ℕ) : low p m d = .span _ (v663444 '' Set.Iio d) :=
  Finsupp.supported_eq_span_single (ZMod (p ^ (m + 1))) (Set.Iio d)

private theorem w707779 (d : ℕ) : low p m d = v930599 1 fun _ : Fin d => m + 1 := by
  rw [w389867.w719597, w601763]
  rfl

theorem w458535 (d : ℕ) : (low p m d).FG := by
  rw [w601763]
  exact Submodule.fg_span ((Set.finite_Iio d).image _)

theorem w938530 (h : N'.FG) (le : N ≤ N') : N.FG := h.of_le le

theorem w738029 : N.FG ↔ Finite N := by
  rw [← Module.Finite.iff_fg]
  exact ⟨fun _ => Module.finite_of_finite (ZMod (p ^ (m + 1))), fun _ => Module.Finite.of_finite⟩

theorem w049001 : N.FG ↔ ∃ d, N ≤ low p m d := by
  refine ⟨fun ⟨s, hs⟩ => ?_, fun ⟨d, le⟩ => w938530 (w458535 d) le⟩
  refine ⟨(s.biUnion fun a => a.support).sup id + 1, hs ▸ Submodule.span_le.2 fun a ha => ?_⟩
  refine (Finsupp.mem_supported _ _).2 fun l hl => Set.mem_Iio.2 (Nat.lt_succ_of_le ?_)
  exact Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨a, ha, hl⟩)

theorem w415338.w333862 (h : w415338 N) : ¬ N.FG := fun hN => by
  obtain ⟨d, le⟩ := w049001.1 hN
  obtain ⟨l, hl, hd⟩ := (h.and (eventually_ge_atTop d)).exists
  have := (Finsupp.mem_supported _ _).1 (le hl)
    (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 (show (v663444 l : w617383 p m) l ≠ 0 by
      simpa using w389867.one_ne_zero' (p := p) (m := m))))
  exact absurd this (by simpa using hd)

theorem w415338.mono (h : w415338 N) (le : N ≤ N') : w415338 N' := Eventually.mono h fun _ hl => le hl

theorem w415338.v467638 (h : w415338 N) (h' : w415338 N') : w415338 (N ⊓ N') := (h.and h').mono fun _ hl => hl

theorem w529565 : w415338 (⊤ : w943200 p m) := Eventually.of_forall fun _ => Submodule.mem_top

private theorem w456940 (g : w234091 p m) : ∀ᶠ l in atTop, w080701.v099498 g l = v663444 l := g.2

theorem w810339 (g : w234091 p m) (d : ℕ) : w415338 (w278090 g d) := by
  filter_upwards [w456940 g, eventually_ge_atTop d] with l h hl
  exact h ▸ Submodule.subset_span ⟨l, hl, rfl⟩

theorem w995239 (g : w234091 p m) (l : ℕ) : w415338 (hyp g l) := by
  filter_upwards [w456940 g, eventually_ne_atTop l] with k h hk
  exact h ▸ Submodule.subset_span ⟨k, hk, rfl⟩

theorem w616680 (a : w617383 p m) (i : ℕ) : (v642264 a i).FG := Submodule.fg_span_singleton _

theorem w656289 (g : w234091 p m) (j : Fin d → ℕ) : (v930599 g j).FG :=
  Submodule.fg_iSup _ fun _ => w616680 _ _

theorem w480725.v479243 (h : w480725 N) (h' : w480725 N') : w480725 (N ⊔ N') := by
  rcases h with h | h
  · rcases h' with h' | h'
    · exact Or.inl (h.sup h')
    · exact Or.inr (h'.mono le_sup_right)
  · exact Or.inr (h.mono le_sup_left)

theorem w480725.v467638 (h : w480725 N) (h' : w480725 N') : w480725 (N ⊓ N') := by
  rcases h with h | h
  · exact Or.inl (w938530 h inf_le_left)
  · rcases h' with h' | h'
    · exact Or.inl (w938530 h' inf_le_right)
    · exact Or.inr (h.v467638 h')

theorem v265048.w207211 (h : v265048 g N) : w480725 N := by
  obtain ⟨d, j, -, rfl | rfl⟩ := h
  · exact Or.inl (w656289 g j)
  · exact Or.inr ((w810339 g d).mono le_sup_right)

theorem w858603.w207211 {l : ℕ} (h : w858603 g l N) : w480725 N := h.imp And.left And.left

theorem w483624 (g : w234091 p m) (d : ℕ) :
    IsCompl (v930599 g fun _ : Fin d => m + 1) (w278090 g d) := by
  rw [w389867.w719597, w278090, ← Set.compl_Iio]
  exact w389867.w975285 g _

theorem w402691 (d : ℕ) : IsCompl (low p m d) (w278090 1 d) := by
  rw [w707779]
  exact w483624 1 d

theorem w024065 (h : ∀ l, d ≤ l → v663444 l ∈ C) : C = C ⊓ low p m d ⊔ w278090 1 d := by
  have le : w278090 1 d ≤ C := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl
  rw [inf_sup_assoc_of_le _ le, (w402691 d).sup_eq_top, inf_top_eq]

theorem w546812 (g : w234091 p m) (l : ℕ) :
    IsCompl (.span _ {w080701.v099498 g l}) (hyp g l) := by
  simpa [Set.image_singleton, hyp] using w389867.w975285 g {l}

theorem w129485 (N : w943200 p m) : v481252 1 N = N := Submodule.map_id N

theorem w873907 (g g' : w234091 p m) (N : w943200 p m) : v481252 (g * g') N = v481252 g (v481252 g' N) :=
  Submodule.map_comp _ _ N

theorem w426864 : v481252 g (N ⊔ N') = v481252 g N ⊔ v481252 g N' := Submodule.map_sup _ _ _

theorem w333718 : v481252 g (N ⊓ N') = v481252 g N ⊓ v481252 g N' := Submodule.map_inf _ g.1.injective

theorem w232185 : v481252 g (⊥ : w943200 p m) = ⊥ := Submodule.map_bot _

theorem w002690 (s : Set (w617383 p m)) : v481252 g (.span _ s) = .span _ (g.1 '' s) :=
  Submodule.map_span _ _

theorem w295315 (a : w617383 p m) (i : ℕ) : v481252 g (v642264 a i) = v642264 (g.1 a) i := by
  rw [v642264, w002690, Set.image_singleton, v642264, map_smul]

theorem w251338 : v481252 g (v930599 g' j) = v930599 (g * g') j := by
  rw [v481252, v930599, Submodule.map_iSup]
  exact iSup_congr fun l => w295315 _ _

theorem w035008 (l : ℕ) : v481252 g (hyp g' l) = hyp (g * g') l := by
  rw [hyp, w002690, Set.image_image]
  rfl

private theorem w764554 (N : w943200 p m) : v481252 g⁻¹ (v481252 g N) = N := by
  rw [← w873907, inv_mul_cancel, w129485]

theorem w491067 : (v481252 g N).FG ↔ N.FG :=
  ⟨fun h => w764554 (g := g) N ▸ h.map _, fun h => h.map _⟩

theorem w936807 : w415338 (v481252 g N) ↔ w415338 N := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [h, w456940 g] with l hl hg
    have := (Submodule.mem_map_equiv _).1 hl
    rwa [g.1.symm_apply_eq.2 hg.symm] at this
  · filter_upwards [h, w456940 g] with l hl hg
    exact hg ▸ Submodule.mem_map_of_mem hl

theorem w480725.v481252 (h : w480725 N) (g : w234091 p m) : w480725 (v481252 g N) := h.imp w491067.2 w936807.2

theorem w858603.v481252 {l : ℕ} (h : w858603 g' l N) (g : w234091 p m) : w858603 (g * g') l (v481252 g N) := by
  rcases h with ⟨hf, le⟩ | ⟨hc, mem⟩
  · exact Or.inl ⟨w491067.2 hf, w035008 (g := g) l ▸ Submodule.map_mono le⟩
  · exact Or.inr ⟨w936807.2 hc, Submodule.mem_map_of_mem mem⟩

private theorem w200879 (h : w666990.w231743 g d) : v481252 g (low p m d) ≤ low p m d := by
  rw [w601763, w002690, Submodule.span_le, Set.image_image, ← w601763]
  rintro _ ⟨l, hl, rfl⟩
  exact (Finsupp.mem_supported (ZMod (p ^ (m + 1))) _).2 fun k hk =>
    Set.mem_Iio.2 (Finset.mem_range.1 (h.2 l hl (by simpa using hk)))

theorem w952789 (g : w234091 p m) : ∀ᶠ d in atTop,
    v481252 g (low p m d) = low p m d ∧ w278090 g d = w278090 1 d ∧
      (v930599 g fun _ : Fin d => m + 1) = low p m d := by
  filter_upwards [w666990.w902114 g, w666990.w902114 g⁻¹] with d h h'
  have keep : v481252 g (low p m d) = low p m d := le_antisymm (w200879 h) <| calc
    low p m d = v481252 g (v481252 g⁻¹ (low p m d)) := by rw [← w873907, mul_inv_cancel, w129485]
    _ ≤ v481252 g (low p m d) := Submodule.map_mono (w200879 h')
  refine ⟨keep, ?_, ?_⟩
  · rw [w278090, w278090]
    refine congrArg _ (Set.image_congr fun l hl => ?_)
    exact (h.1 l hl).trans rfl
  · rw [w389867.w719597, ← keep, w601763, w002690, Set.image_image]

theorem w103036 (a : w617383 p m) : v642264 a (m + 1) = .span _ {a} := by simp [v642264]

theorem w232462 (a : w617383 p m) : v642264 a 0 = ⊥ := by
  rw [v642264, Nat.sub_zero, w389867.v534788 le_rfl, zero_smul, Submodule.span_singleton_eq_bot.2 rfl]

theorem w582036 (a : w617383 p m) {i i' : ℕ} (h : i ≤ i') : v642264 a i ≤ v642264 a i' := by
  rw [v642264, v642264, Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
  exact ⟨(p : ZMod (p ^ (m + 1))) ^ (m + 1 - i - (m + 1 - i')), by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel (by omega)]⟩

private theorem w713904 (g : w234091 p m) (l : ℕ) : w135277 (w080701.v099498 g l) ≠ 0 := fun h => by
  have hz : (p : ZMod (p ^ (m + 1))) ^ m • w080701.v099498 g l = 0 := Finsupp.ext fun k => by
    obtain ⟨c, hc⟩ := w389867.w230817.1 (by simpa [w135277] using congrArg (· k) h)
    rw [Finsupp.smul_apply, smul_eq_mul, hc, ← mul_assoc, ← pow_succ, w389867.v534788 le_rfl,
      zero_mul, Finsupp.zero_apply]
  rw [← map_smul, map_eq_zero_iff _ g.1.injective, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_zero] at hz
  exact w389867.w267035 le_rfl hz

theorem w201716 {a : w617383 p m} : w820074 a ↔ w135277 a ≠ 0 :=
  ⟨fun ⟨g, e⟩ => e ▸ w713904 g 0, fun ha => (w911203 ![a]
    (linearIndependent_unique_iff.2 (by simpa using ha)) Fin.valEmbedding).imp fun _ h => h 0⟩

theorem w601781 (g : w234091 p m) (l : ℕ) : w820074 (w080701.v099498 g l) := w201716.2 (w713904 g l)

set_option linter.unusedVariables false in
theorem w384319 (hj : ∀ l, j l ≤ m + 1) {a : w617383 p m} : a ∈ v930599 g j ↔
    (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j l) ∣ g.1.symm a l) ∧
      ∀ l, d ≤ l → g.1.symm a l = 0 := by
  rw [w389867.w941024, w389867.v936090]
  refine ⟨fun h => ⟨fun l => by simpa [l.2] using h l, fun l hl => ?_⟩, fun ⟨h, h'⟩ l => ?_⟩
  · exact w389867.w541646.1 (by simpa [not_lt.2 hl] using h l)
  · by_cases hl : l < d
    · simpa [hl] using h ⟨l, hl⟩
    · simp [hl, h' l (not_lt.1 hl)]

theorem w105346 (hj : ∀ l, j l ≤ m + 1) {a : w617383 p m} {i : ℕ} (hi : i ≤ m + 1) :
    v642264 a i ≤ v930599 g j ↔
      (∀ l : Fin d, (p : ZMod (p ^ (m + 1))) ^ (i - j l) ∣ g.1.symm a l) ∧
        ∀ l, d ≤ l → (p : ZMod (p ^ (m + 1))) ^ i ∣ g.1.symm a l := by
  rw [v642264, Submodule.span_singleton_le_iff_mem, w384319 hj]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine and_congr (forall_congr' fun l => ?_) (forall₂_congr fun l _ => ?_)
  · rw [w389867.w011503 (Nat.sub_le _ _), show m + 1 - j l - (m + 1 - i) = i - j l by
      have := hj l; omega]
  · rw [← w389867.w541646, w389867.w011503 le_rfl, show m + 1 - (m + 1 - i) = i by omega]

theorem w359324 {d' : ℕ} (h : d ≤ d') :
    v930599 g j = v930599 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else 0 := by
  rw [w389867.w941024, w389867.w941024]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

theorem w292403 {d' : ℕ} (h : d ≤ d') : v930599 g j ⊔ w278090 g d =
    (v930599 g fun l : Fin d' => if hl : (l : ℕ) < d then j ⟨l, hl⟩ else m + 1) ⊔ w278090 g d' := by
  rw [w389867.w941024, w389867.w941024, w389867.w342276, w389867.w342276,
    w389867.w426821, w389867.w426821]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d
  · simp [h1, show l < d' by omega]
  · by_cases h2 : l < d' <;> simp [h1, h2]

set_option linter.unusedVariables false in
theorem w530420 (hj : ∀ l, j l ≤ m + 1) :
    (v930599 g j ⊔ w278090 g d) ⊓ (v930599 g fun _ : Fin d => m + 1) = v930599 g j := by
  rw [w389867.w941024, w389867.w941024, w389867.w342276, w389867.w426821, w389867.w208476]
  refine congrArg _ (funext fun l => ?_)
  by_cases h1 : l < d <;> simp [h1]

private theorem w679061 (i i' : ℕ) :
    v930599 g ![i, i'] = v642264 (w080701.v099498 g 0) i ⊔ v642264 (w080701.v099498 g 1) i' := by
  refine le_antisymm (iSup_le fun l => ?_)
    (sup_le (le_iSup_of_le 0 le_rfl) (le_iSup_of_le 1 le_rfl))
  fin_cases l
  · exact le_sup_left
  · exact le_sup_right

theorem w849368 (g : w234091 p m) (s) : ∃ g' : w234091 p m,
    w080701.v099498 g' 0 = w080701.v099498 g 0 + s • w080701.v099498 g 1 ∧
      (∀ l, l ≠ 0 → w080701.v099498 g' l = w080701.v099498 g l) ∧ w788448 g s = v930599 g' ![m + 1, m] := by
  obtain ⟨t, h0, ht⟩ := w389867.w484661 (p := p) (m := m) s
  have e0 : w080701.v099498 (g * t) 0 = w080701.v099498 g 0 + s • w080701.v099498 g 1 := by
    change g.1 (w080701.v099498 t 0) = _
    rw [h0, map_add, map_smul]
  refine ⟨g * t, e0, fun l hl => congrArg g.1 (ht l hl), ?_⟩
  rw [w679061, w103036, v642264, e0,
    show w080701.v099498 (g * t) 1 = _ from congrArg g.1 (ht 1 one_ne_zero),
    w788448, Submodule.span_insert,
    show m + 1 - m = 1 by omega, pow_one]

theorem w623541 (g : w234091 p m) :
    (.span _ {w080701.v099498 g 0, w080701.v099498 g 1} : w943200 p m) = v930599 g ![m + 1, m + 1] := by
  rw [w679061, w103036, w103036, Submodule.span_insert]

private theorem w827383 (A N : w943200 p m) :
    (A ⊓ N).toAddSubgroup = A.toAddSubgroup ⊓ N.toAddSubgroup := rfl

private theorem w386001 (h : A.FG) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  have : Finite A.toAddSubgroup := w738029.1 h
  exact AddSubgroup.index_ne_zero_of_finite (H := N.toAddSubgroup.addSubgroupOf A.toAddSubgroup)

theorem v941511 (h : A.FG ∨ w415338 N) : N.toAddSubgroup.relIndex A.toAddSubgroup ≠ 0 := by
  rcases h with h | h
  · exact w386001 h
  obtain ⟨d, hd⟩ := eventually_atTop.1 h
  have le : w278090 (1 : w234091 p m) d ≤ N := Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ hd l hl
  have top : ⊤ ≤ N ⊔ low p m d := by
    rw [← (w402691 d).sup_eq_top, sup_comm N]
    exact sup_le_sup_left le _
  have : N.toAddSubgroup.IsFiniteRelIndex (N ⊔ low p m d).toAddSubgroup := ⟨by
    rw [Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
    exact w386001 (w458535 d)⟩
  exact (AddSubgroup.isFiniteRelIndex_of_le_right _ (K := A.toAddSubgroup)
    (L := (N ⊔ low p m d).toAddSubgroup) (le_top.trans top)).relIndex_ne_zero

theorem w424097 (h : A ≤ N) : w339841 A N = 0 := by
  rw [w339841, AddSubgroup.relIndex_eq_one.2 h, Nat.cast_one, Real.logb_one]

theorem w836639 (A N : w943200 p m) : w339841 A (A ⊓ N) = w339841 A N := by
  rw [w339841, w339841, w827383, AddSubgroup.inf_relIndex_left]

theorem w874460 (A N : w943200 p m) : w339841 (A ⊔ N) N = w339841 A N := by
  rw [w339841, w339841, Submodule.sup_toAddSubgroup, sup_comm, AddSubgroup.relIndex_sup_left]

private theorem w134549 {n : ℕ} (h : n ≠ 0) : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h

theorem w069449 {N'' : w943200 p m} (h₁ : N'' ≤ N') (h₂ : N' ≤ N) (h : N.FG ∨ w415338 N'') :
    w339841 N N'' = w339841 N N' + w339841 N' N'' := by
  have a := v941511 (A := N') (N := N'') (h.imp (w938530 · h₂) id)
  have b := v941511 (A := N) (N := N') (h.imp id (·.mono h₁))
  have e := AddSubgroup.relIndex_mul_relIndex (H := N''.toAddSubgroup) (K := N'.toAddSubgroup)
    (L := N.toAddSubgroup) h₁ h₂
  rw [w339841, w339841, w339841, ← e, Nat.cast_mul,
    Real.logb_mul (w134549 a) (w134549 b), add_comm]

private theorem w005679 (A : w943200 p m) : w339841 A ⊥ = Real.logb p (Nat.card A) := by
  rw [w339841, Submodule.bot_toAddSubgroup, AddSubgroup.relIndex_bot_left]
  rfl

theorem w125596 (h : N.FG) (h' : N'.FG) :
    w339841 (N ⊔ N') ⊥ + w339841 (N ⊓ N') ⊥ = w339841 N ⊥ + w339841 N' ⊥ := by
  rw [w069449 (N := N ⊔ N') bot_le le_sup_left (Or.inl (h.sup h')),
    w069449 (N := N') (N' := N ⊓ N') bot_le inf_le_right (Or.inl h'), sup_comm N N', w874460,
    inf_comm N N', w836639]
  ring

private theorem w553034 (g : w234091 p m) (l : ℕ) {i : ℕ} (hi : i ≤ m + 1) :
    w339841 (v642264 (w080701.v099498 g l) i) ⊥ = i := by
  have e : (v642264 (w080701.v099498 g l) i).toAddSubgroup =
      AddSubgroup.zmultiples ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • w080701.v099498 g l) := by
    refine le_antisymm (fun y hy => ?_)
      (AddSubgroup.zmultiples_le.2 (Submodule.mem_span_singleton_self _))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine ⟨r.val, ?_⟩
    change ((r.val : ℕ) : ℤ) • _ = r • _
    rw [natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (m + 1))), ZMod.natCast_zmod_val]
  have o : addOrderOf ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • w080701.v099498 g l) = p ^ i := by
    rw [← w389867.w382320 (p := p) hi]
    have ex : (p : ZMod (p ^ (m + 1))) ^ (m + 1 - i) • w080701.v099498 g l =
        g.1.toLinearMap.toAddMonoidHom
          (Finsupp.singleAddHom l ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - i))) := by
      change _ = g.1 (Finsupp.single l _)
      rw [← Finsupp.smul_single_one, map_smul]
    rw [ex, addOrderOf_injective _ g.1.injective,
      addOrderOf_injective _ (Finsupp.single_injective l)]
  rw [w005679]
  change Real.logb p (Nat.card (v642264 _ i).toAddSubgroup) = _
  rw [e, Nat.card_zmultiples, o, Nat.cast_pow,
    Real.logb_pow, Real.logb_self_eq_one (by exact_mod_cast (Fact.out : p.Prime).one_lt), mul_one]

theorem w832138 (hj : ∀ l, j l ≤ m + 1) : w339841 (v930599 g j) ⊥ = ∑ l, (j l : ℝ) := by
  induction d with
  | zero => rw [show v930599 g j = ⊥ from iSup_of_empty _, w424097 le_rfl]; simp
  | succ d ih =>
    set A := v930599 g fun l : Fin d => j l.castSucc
    set B := v642264 (w080701.v099498 g d) (j (Fin.last d))
    have e : v930599 g j = A ⊔ B := by
      refine le_antisymm (iSup_le fun l => ?_)
        (sup_le (iSup_le fun l => le_iSup_of_le l.castSucc le_rfl)
          (le_iSup_of_le (Fin.last d) le_rfl))
      refine Fin.lastCases le_sup_right (fun l => le_sup_left.trans' (le_iSup_of_le l le_rfl)) l
    have hA : A ≤ v930599 g fun _ : Fin d => m + 1 := by
      change v930599 g (fun l : Fin d => j l.castSucc) ≤ _
      rw [w389867.w941024, w389867.w941024]
      exact w389867.w957646 fun l => by split_ifs <;> omega
    have w821279 : A ⊓ B = ⊥ := eq_bot_iff.2 <| (w483624 g d).inf_eq_bot ▸ inf_le_inf hA
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨d, Set.mem_Ici.2 le_rfl, rfl⟩)))
    have := w125596 (N := A) (N' := B) (w656289 g _) (w616680 _ _)
    rw [← e, w821279, w424097 le_rfl, add_zero] at this
    rw [this, Fin.sum_univ_castSucc, ← ih fun l => hj _, ← w553034 g d (hj _)]

theorem w573973 {a : w617383 p m} (ha : w820074 a) {i : ℕ} (hi : i ≤ m + 1) : w339841 (v642264 a i) ⊥ = i := by
  obtain ⟨g, rfl⟩ := ha
  exact w553034 g 0 hi

theorem w679818 (h : IsCompl A A') (hN : N = N ⊓ A ⊔ N ⊓ A') :
    w339841 N A' = w339841 (N ⊓ A) ⊥ ∧ w339841 ⊤ (N ⊔ A') = w339841 A N := by
  have w821279 : N ⊓ A ⊓ (N ⊓ A') = ⊥ := (h.disjoint.mono inf_le_right inf_le_right).eq_bot
  have key : A ⊓ (N ⊔ A') = A ⊓ N := by
    have e : N ⊔ A' = N ⊓ A ⊔ A' := le_antisymm
      (sup_le (hN.le.trans (sup_le_sup_left inf_le_right _)) le_sup_right)
      (sup_le_sup_right inf_le_left _)
    rw [e, inf_comm, sup_inf_assoc_of_le _ inf_le_right, h.symm.inf_eq_bot, sup_bot_eq, inf_comm]
  refine ⟨?_, ?_⟩
  · rw [← w836639 N A']
    nth_rw 1 [hN]
    rw [w874460, ← w836639, w821279]
  · rw [← show A ⊔ (N ⊔ A') = ⊤ from top_unique (h.sup_eq_top ▸ sup_le_sup_left le_sup_right A),
      w874460, ← w836639, key, w836639]

end w357961.w560388
