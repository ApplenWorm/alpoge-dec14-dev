module

public import P.M94311
public import P.M56375
import P.M14511
import P.M49463
import P.M58294

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {K : Type} [Field K] {M M' : w322504.{0} K} {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y]

structure w481656 {β : Type} (f : X → β) : Prop where
  w766448 : ∀ k, MeasurableSet (f ⁻¹' {k})
  w361913 : (Set.range f).Countable
namespace w481656
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem v499985 (hf : w481656 f) (T : Set β) : MeasurableSet (f ⁻¹' T) := by
  exact w043537.v267083 hf.w766448 hf.w361913 T
theorem const (k : β) : w481656 fun _ : X => k := by
  exact ⟨fun k' => by by_cases h : k = k' <;> simp [Set.preimage, h],
    (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : w481656 f) {h : Y → X} (hh : Measurable h) : w481656 (f ∘ h) := by
  exact ⟨fun k => hh (hf.w766448 k), hf.w361913.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : w481656 f) (φ : β → γ) : w481656 fun x => φ (f x) := by
  exact ⟨fun k => hf.v499985 (φ ⁻¹' {k}), (hf.w361913.image φ).mono (Set.range_comp φ f).le⟩
private theorem v908891 (hf : w481656 f) (hg : w481656 g) : w481656 fun x => (f x, g x) := by
  refine ⟨fun k => ?_, (hf.w361913.prod hg.w361913).mono (Set.range_pair_subset f g)⟩
  rw [← Prod.mk.eta (p := k), ← Set.singleton_prod_singleton, Set.mk_preimage_prod]
  exact (hf.w766448 _).inter (hg.w766448 _)
private theorem v712382 {g : X → β} (hf : w481656 f) (h : f = g) : w481656 g := h ▸ hf
theorem map₂ (hf : w481656 f) (hg : w481656 g) (φ : β → γ → δ) : w481656 fun x => φ (f x) (g x) := by
  exact (hf.v908891 hg).map fun p => φ p.1 p.2
theorem v902640 {h : X → ℤ} (hh : Measurable h) : w481656 h := by
  exact ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem v371112 {E : Set X} (hE : MeasurableSet E) : w481656 (E.indicator (1 : X → K)) := by
  exact ((v902640 (measurable_one.indicator hE)).map (Int.cast : ℤ → K)).v712382
    (funext fun x => by by_cases hx : x ∈ E <;> simp [hx])
end w481656

section Cell
variable (C : w420018 X (M.Sub Unit))
private theorem w645728 {e : Set X → v879065 M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → v825352 (e E) = C.cell E) {f : X → K} (hf : w481656 f) :
    ∃ u : v879065 M, (∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E) ∧
      Tendsto (fun s : Finset K => w322504.v857391 (∑ k ∈ s, k • e (f ⁻¹' {k}) - u)) atTop (𝓝 0) := by
  obtain ⟨u, hu⟩ := w322504.w509447 (fun k => k • e (f ⁻¹' {k}))
    ((w043537.w253046 C.ν hf.w766448).of_nonneg_of_le (fun _ => w322504.w445682 _) fun k =>
      (w322504.w168669 (v747052.Sub.w245241 k _ ⊤)).trans_eq
        ((congrArg w322504.w553964 (image _ (hf.w766448 k))).trans (C.w950659 _ (hf.w766448 k))))
  refine ⟨u, fun k E hE hk => sub_eq_zero.1 (w521557 hu ((eventually_ge_atTop {k}).mono
      fun s hs => ?_)),
    hu⟩
  have fib : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (hs (Finset.mem_singleton_self k)) fun j _
        hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.w766448 k) hE, (Set.inter_eq_right (s := f ⁻¹' {k})).2 hk]
    rw [smul_mul_assoc, ← inter _ _ (hf.w766448 j) hE, Set.eq_empty_of_forall_notMem (s := f ⁻¹' {j}
        ∩ E) fun x hx =>
      hj ((show f x = j from hx.1).symm.trans (hk x hx.2)), w305339.1 ((image ∅ .empty).trans
          C.w476128),
      _root_.smul_zero]
  rw [← fib, ← sub_mul]
  exact (w322504.w606456 _ _).1.trans (le_of_eq (by rw [← neg_sub, w322504.w561639]))
theorem w932676 : ∃ F : (X → K) → v879065 M, F 1 = 1 ∧
    (∀ f g, w481656 f → w481656 g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, w481656 f → F (a • f) = a • F f) ∧
    (∀ f, w481656 f → v825352 (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ w481656 f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := w322504.w074632 C
  let F : (X → K) → v879065 M := fun f => if hf : w481656 f then (w645728 C inter image hf).choose
      else 0
  have sp : ∀ {β : Type} {q : X → β} (hq : w481656 q) (φ : β → K) b,
      F (fun x => φ (q x)) * e (q ⁻¹' {b}) = φ b • e (q ⁻¹' {b}) := @fun _ q hq φ b => by
    simp only [F, dif_pos (hq.map φ)]
    exact (w645728 C inter image (hq.map φ)).choose_spec.1 _ _ (hq.w766448 b) fun x hx => congrArg
        φ (show q x = b from hx)
  have top : ∀ {β : Type} {q : X → β}, w481656 q → ⨆ k, v825352 (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.w766448 k)).trans (w043537.w589904 C hq.w766448 hq.w361913)
  refine ⟨F, by simpa [univ, Pi.one_def] using sp (w481656.const (X := X) ()) (fun _ => (1 : K)) (),
    fun f g hf hg => ⟨w043537.w568678 (top (hf.v908891 hg)) fun k => ?_,
        w043537.w568678 (top (hf.v908891 hg)) fun k => ?_⟩,
    fun a f hf => w043537.w568678 (top hf) fun k => ?_, fun f hf => ?_, fun f hf =>
        dif_neg hf⟩
  · erw [sp (hf.v908891 hg) fun p => p.1 * p.2, mul_assoc, sp (hf.v908891 hg) Prod.snd, mul_smul_comm,
      sp (hf.v908891 hg) Prod.fst, smul_smul, mul_comm k.2]
  · erw [sp (hf.v908891 hg) fun p => p.1 + p.2, add_mul, sp (hf.v908891 hg) Prod.fst, sp (hf.v908891 hg)
      Prod.snd, add_smul]
  · erw [sp hf (a • ·), smul_mul_assoc, sp hf fun c => c, smul_smul, smul_eq_mul]
  have hN := (hf.w766448 0).compl
  have cut : ∀ k, e (f ⁻¹' {0})ᶜ * e (f ⁻¹' {k}) = if k = 0 then 0 else e (f ⁻¹' {k}) := fun k => by
    rw [← inter _ _ hN (hf.w766448 k)]
    split_ifs with h
    · rw [h, Set.compl_inter_self]
      exact w305339.1 ((image _ .empty).trans C.w476128)
    · rw [Set.inter_eq_right.2 ((Set.disjoint_singleton.2 h).preimage f).subset_compl_right]
  have s := sp hf fun c => c
  have h1 : F f = e (f ⁻¹' {0})ᶜ * F f := w043537.w568678 (top hf) fun k => by
    rw [s, mul_assoc, s, mul_smul_comm, cut]
    split_ifs with h <;> simp [h]
  have h2 : e (f ⁻¹' {0})ᶜ = F f * F fun x => (f x)⁻¹ := w043537.w568678 (top hf) fun k
      => by
    rw [cut, mul_assoc, sp hf fun c => c⁻¹, mul_smul_comm, s, smul_smul]
    split_ifs with h <;> simp [h]
  exact le_antisymm (h1 ▸ (w675749 _ _).trans (image _ hN).le) ((image _ hN).ge.trans (h2 ▸
      w675749 _ _))
def w571012 (f : X → K) : v879065 M := (w932676 C).choose f
variable {C} {f g : X → K}
theorem w165171 : w571012 C 1 = 1 := by
  exact (w932676 C).choose_spec.1
theorem w409202 (hf : w481656 f) (hg : w481656 g) : w571012 C (f * g) = w571012 C f * w571012 C g := by
  exact ((w932676 C).choose_spec.2.1 f g hf hg).1
theorem w086005 (hf : w481656 f) (hg : w481656 g) : w571012 C (f + g) = w571012 C f + w571012 C g := by
  exact ((w932676 C).choose_spec.2.1 f g hf hg).2
theorem w148283 (a : K) (hf : w481656 f) : w571012 C (a • f) = a • w571012 C f := by
  exact (w932676 C).choose_spec.2.2.1 a f hf
theorem w999259 (hf : w481656 f) : v825352 (w571012 C f) = C.cell {x | f x ≠ 0} := by
  exact (w932676 C).choose_spec.2.2.2.1 f hf
private theorem w481402 (hf : ¬ w481656 f) : w571012 C f = 0 := by
  exact (w932676 C).choose_spec.2.2.2.2 f hf
private theorem w332373 {p q : v879065 M} (hq : q * q = q) (h₁ : v825352 p = v825352 q) (h₂ : v825352 (1 - p) = v825352 (1
    - q)) :
    p = q := by
  have a := (w210015 hq).1 h₁.le
  have b := (w210015 (IsIdempotentElem.one_sub hq)).1 h₂.le
  rw [sub_mul, one_mul, mul_sub, mul_one, a] at b
  exact (sub_eq_zero.1 (sub_eq_self.1 b)).symm
theorem w908007 (hf : w481656 f) (hg : w481656 g) : w322504.v857391 (w571012 C f - w571012 C g) = C.ν.real {x | f
    x ≠ g x} := by
  have hfg : w481656 (f - g) := (hf.map₂ hg (· - ·)).v712382 rfl
  rw [show w571012 C f - w571012 C g = w571012 C (f - g) by rw [sub_eq_iff_eq_add, ← w086005 hfg hg,
                                                             sub_add_cancel], ← w832570,
    w999259 hfg, ← w322504.w230914, C.w950659 {x | (f - g) x ≠ 0} (hfg.v499985 {0}ᶜ)]
  simp [sub_eq_zero]
section w562478
variable {E E' : Set X}
private theorem w289628 (hE : MeasurableSet E) (w745764 : MeasurableSet E') :
    w571012 C (E.indicator (1 : X → K)) * w571012 C (E'.indicator 1) = w571012 C ((E ∩ E').indicator 1) := by
  rw [← w409202 (.v371112 hE) (.v371112 w745764), Set.inter_indicator_one]
private theorem w873044 (hE : MeasurableSet E) :
    w571012 C (E.indicator (1 : X → K)) * w571012 C (E.indicator 1) = w571012 C (E.indicator 1) := by
  rw [w289628 hE hE, Set.inter_self]
private theorem w533913 (hE : MeasurableSet E) :
    1 - w571012 C (E.indicator (1 : X → K)) = w571012 C (Eᶜ.indicator 1) := by
  rw [sub_eq_iff_eq_add, ← w086005 (.v371112 hE.compl) (.v371112 hE),
      Set.indicator_compl_add_self, w165171]
private theorem w312334 (hE : MeasurableSet E) : v825352 (w571012 C (E.indicator (1 : X → K))) = C.cell E
    := by
  rw [w999259 (.v371112 hE)]
  congr 1; ext x
  by_cases hx : x ∈ E <;> simp [hx]
private theorem w630465 (hf : w481656 f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    w571012 C f * w571012 C (E.indicator 1) = k • w571012 C (E.indicator 1) := by
  rw [← w409202 hf (.v371112 hE), ← w148283 _ (.v371112 hE)]
  congr 1; funext x
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem w698746 {β : Type} {q : X → β} (hq : w481656 q) {u v : v879065 M}
    (h : ∀ k, u * w571012 C ((q ⁻¹' {k}).indicator 1) = v * w571012 C ((q ⁻¹' {k}).indicator 1)) : u = v
        := by
  exact w043537.w568678 ((iSup_congr fun k => w312334 (hq.w766448 k)).trans
    (w043537.w589904 C hq.w766448 hq.w361913)) h
end w562478

private theorem w546364 (hf : w481656 f) {S T : M.Sub Unit}
    (h : ∀ k, S.v945542 (w571012 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.v945542 (w571012 C f) ≤ T := by
  obtain ⟨u, hu, lim⟩ := w645728 C (fun E F hE hF => (w289628 hE hF).symm) (fun _ h => w312334
      h) hf
  obtain rfl : u = w571012 C f := w698746 hf fun k => by
    rw [hu k _ (hf.w766448 k) fun _ => id, w630465 hf (hf.w766448 k) fun _ => id]
  exact w043537.w211116 (lim.congr fun s => by rw [← w322504.w561639, neg_sub]) fun s =>
    v747052.Sub.w962122 fun k _ => (v747052.Sub.w245241 k _ S).trans (h k)
private theorem w538317 {S : M.Sub Unit} :
    C.w911999 S ↔ ∀ E, MeasurableSet E → Stab (w571012 C (E.indicator 1)) S := by
  obtain ⟨e, univ, -, union, image, w990904⟩ := w322504.w074632 C
  rw [w990904 S]
  refine forall₂_congr fun E hE => iff_of_eq (congrArg (fun φ => v747052.Sub.v945542 φ S ≤ S) (w332373
      (w873044 hE) ?_ ?_))
  · rw [w312334 hE]
    exact image E hE
  · rw [w533913 hE, w312334 hE.compl, ← univ, ← Set.union_compl_self E, union _ _ hE hE.compl
      disjoint_compl_right,
      add_sub_cancel_left]
    exact image _ hE.compl
theorem w737917 {S : M.Sub Unit} (hS : C.w911999 S) (f : X → K) : Stab (w571012 C f) S := by
  by_cases hf : w481656 f
  · exact w546364 hf fun k => w538317.1 hS _ (hf.w766448 k)
  · exact w481402 hf ▸ Stab.v665726 S
theorem w926188 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (w571012 C (E.indicator 1))
    S) : C.w911999 S := by
  exact w538317.2 h
private theorem w303348 {φ : v879065 M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (w571012 C f) φ := by
  by_cases hf : w481656 f
  · refine w698746 (C := C) hf fun k => ?_
    have hk := hf.w766448 k
    have c : Commute (w571012 C ((f ⁻¹' {k}).indicator 1)) φ := w043537.w839227
        (w873044 hk)
      (by rw [w312334 hk]; exact h _ hk) (by rw [w533913 hk, w312334 hk.compl]; exact h _
                                              hk.compl)
    rw [mul_assoc, ← c.eq, ← mul_assoc, w630465 hf hk fun _ => id, mul_assoc φ,
      w630465 hf hk fun _ => id, smul_mul_assoc, mul_smul_comm, c.eq]
  · exact w481402 hf ▸ Commute.zero_left φ
private theorem w573352 (ψ : v879065 M →ₐ[K] v879065 M') {C' : w420018 Y (M'.Sub Unit)} {h : Y → X} (hh :
    Measurable h)
    (cell : ∀ E, MeasurableSet E → v825352 (ψ (w571012 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf :
        w481656 f) :
    ψ (w571012 C f) = w571012 C' (f ∘ h) := by
  have ind : ∀ E, MeasurableSet E → ψ (w571012 C (E.indicator 1)) = w571012 C' ((h ⁻¹' E).indicator 1) :=
      fun E hE =>
    w332373 (w873044 (hh hE)) (by rw [cell E hE, w312334 (hh hE)]) (by
      rw [w533913 (hh hE), w312334 (hh hE).compl, ← Set.preimage_compl, ← cell _ hE.compl, ←
          w533913 hE,
        map_sub, map_one])
  refine w698746 (C := C') (hf.comp hh) fun k => ?_
  erw [← ind _ (hf.w766448 k)]
  rw [← map_mul,
    w630465 hf (hf.w766448 k) fun _ => id, map_smul, ind _ (hf.w766448 k),
    w630465 (hf.comp hh) (hh (hf.w766448 k)) fun _ => id]
theorem w099887 {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (w766448 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, w633124 (w571012 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : w633124 (w571012 C f) x y c := by
  have hle := MeasurableSpace.generateFrom_le w766448
  refine fun a => w546364 ⟨fun k => hle _ (hf' k), hf⟩ fun k => ?_
  choose A hA lt using fun n : ℕ => exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα :=
      .generateFrom 𝒜)
    (μ := C.ν.trim hle) ring ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2
        univ, by simp⟩ rfl
    (hf' k) (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))
  refine w043537.w211116 (squeeze_zero
    (fun _ => w322504.w445682 _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat) fun n => h
        _ (hA n) a
  rw [w908007 (.v371112 (hle _ (hf' k))) (.v371112 (w766448 _ (hA n)))]
  refine (measureReal_mono (μ := C.ν) (show _ ⊆ symmDiff (A n) _ from fun z hz => ?_)).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ((trim_measurableSet_eq hle
      ((MeasurableSpace.measurableSet_generateFrom (hA n)).symmDiff (hf' k))).symm.trans_lt (lt
          n)).le)
  by_cases h1 : z ∈ f ⁻¹' {k} <;> by_cases h2 : z ∈ A n <;> simp [Set.mem_symmDiff, h1, h2] at hz ⊢
end Cell

@[ext] structure w816164 (M : w322504.{0} K) where
  up : M.F
  w807418 : M.F
  w224517 : w560912.w880964 up w807418

namespace w816164
variable (n m : w816164 M)
def v480196 : w816164 M := ⟨n.w807418, n.up, n.w224517.symm⟩
abbrev w911999 (S : M.Sub Unit) : Prop := w560912.w911999 n.up n.w807418 S
abbrev w746031 (x : M.F) : Prop := w560912.w746031 n.up n.w807418 x
theorem w957648 : ∃ C : w420018 ℝ (M.Sub Unit), C.ν = n.up.v008408 ∧
    (∀ a, C.cell (Set.Ici a) = n.up.step a ∧ C.cell (Set.Iic (-a)) = n.w807418.step a) ∧
    ∀ S, C.w911999 S ↔ n.w911999 S := by
  have comm : w560912.w469112 (fun _ : Unit => n.up) fun _ => n.w807418 :=
    ⟨fun _ => n.w224517, fun _ _ => ⟨n.w224517.w472739, n.w224517.w190929⟩⟩
  obtain ⟨C₀, cell, w990904⟩ := comm.w957648
  let C := C₀.v663963 (fun p => p ()) (measurable_pi_apply ())
  have law : C.ν = n.up.v008408 :=
    (w560912.w556583 n.up fun a => by rw [← (cell () a).1]; exact (C.w950659 _
                                       measurableSet_Ici).symm).symm
  have mem : MemLp (fun a : ℝ => a) 2 C.ν := by rw [law]; exact w560912.w292617 n.up
  refine ⟨C, law, fun a => ⟨(cell () a).1, (congrArg C₀.cell (Set.ext fun _ => le_neg.symm)).trans
      (cell () a).2⟩,
    fun S => ⟨fun h => ?_, fun h E hE => w990904 S (fun _ => h) _ (measurable_pi_apply () hE)⟩⟩
  have k := (C.w023243 S).1 h (mem.toLp _)
  rwa [w560912.ext (funext fun a => (C.w871590 _ measurable_id mem.coeFn_toLp a).trans (cell () a).1),
    w560912.ext (funext fun a => (C.w871590 _ measurable_id.neg ((Lp.coeFn_neg _).trans
        mem.coeFn_toLp.neg) a).trans
      (cell () a).2)] at k
def v205952 : w420018 ℝ (M.Sub Unit) := n.w957648.choose
private theorem w654965 (a : ℝ) : n.v205952.cell (Set.Ici a) = n.up.step a := by
  exact (n.w957648.choose_spec.2.1 a).1
private theorem w757835 (a : ℝ) : n.v205952.cell (Set.Iic (-a)) = n.w807418.step a := by
  exact (n.w957648.choose_spec.2.1 a).2
private theorem w917099 (a : ℝ) : n.v205952.cell (Set.Iic a) = n.w807418.step (-a) := by
  simpa using n.w757835 (-a)
private theorem w386315 {S : M.Sub Unit} : n.v205952.w911999 S ↔ n.w911999 S := by
  exact n.w957648.choose_spec.2.2 S
private theorem w905591 {C : w420018 ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (w807418 : ∀ a, C.cell (Set.Iic a) = n.w807418.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) :
             n.v205952.cell E = C.cell E := by
  exact w043537.w721708 (fun a => (n.w654965 a).trans (up a).symm)
    (fun a => (n.w917099 a).trans (w807418 a).symm) hE
def v688623 (f : ℝ → K) : v879065 M := w571012 n.v205952 f
def w697109 (φ : v879065 M) : Prop := ∀ f, Commute (n.v688623 f) φ
def map {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (n : w816164 M) : w816164 M' :=
  ⟨w169362 h n.up, w169362 h n.w807418, w322504.w253856 _ _ n.w224517⟩
theorem w196339 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (f : ℝ → K) :
    w520144 Φ (n.v688623 f) = (n.map h).v688623 f := by
  by_cases hf : w481656 f
  · refine w573352 (w520144 Φ) measurable_id (fun E hE => ?_) hf
    rw [v825352, ← Φ.w922136, ← w147806, ← v825352, w312334 hE]
    exact ((n.map h).w905591 (C := n.v205952.v878620 (Φ.app Unit) (h Unit)) (fun a => congrArg _
        (n.w654965 a))
      (fun a => congrArg _ (n.w917099 a)) hE).symm
  · simp only [v688623, w481402 hf, map_zero]
theorem w988799 (f : ℝ → K) : n.v480196.v688623 f = n.v688623 fun a => f (-a) := by
  by_cases hf : w481656 f
  · exact w573352 (AlgHom.id K (v879065 M)) measurable_neg (fun E hE => (w312334 hE).trans <|
      n.v480196.w905591 (C := n.v205952.v663963 _ measurable_neg)
      (fun a => (congrArg n.v205952.cell (Set.neg_Ici a)).trans (n.w757835 a))
      (fun a => (congrArg n.v205952.cell (Set.neg_Iic a)).trans (n.w654965 _)) hE) hf
  · rw [v688623, v688623, w481402 hf, w481402 fun h => hf (by simpa [Function.comp_def] using h.comp
                                                               measurable_neg)]
theorem w095933 (a : ℝ) : v825352 (n.v688623 ((Set.Ici a).indicator 1)) = n.up.step a := by
  exact (w312334 measurableSet_Ici).trans (n.w654965 a)
theorem w114777 (a : ℝ) : v825352 (n.v688623 ((Set.Iic (-a)).indicator 1)) = n.w807418.step a := by
  exact (w312334 measurableSet_Iic).trans (n.w757835 a)
variable {n m}
theorem w522434 {S : M.Sub Unit} (h : n.w911999 S) (f : ℝ → K) : Stab (n.v688623 f) S := by
  exact w737917 (n.w386315.2 h) f
theorem w233240 {φ : v879065 M} : n.w697109 φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.w807418.step a) :=
    by
  refine ⟨fun h => ⟨fun a => n.w095933 a ▸ w043537.w286705 (h _),
    fun a => n.w114777 a ▸ w043537.w286705 (h _)⟩, fun h f =>
    w303348 (fun E hE => w043537.w457093 n.v205952 (fun a => ?_) (fun a => ?_) hE) f⟩
  · exact n.w654965 a ▸ h.1 a
  · exact n.w917099 a ▸ h.2 _
theorem w961386 (h : n.w746031 m.up) (h' : n.w746031 m.w807418) (f : ℝ → K) : n.w697109 (m.v688623 f) := by
  have k := m.w224517.w982359 n.w224517 h h'
  exact w233240.2 ⟨fun a => w522434 (n := m) (k.1 a) f, fun a => w522434 (n := m) (k.2 a) f⟩
theorem w697109.mul {φ ψ : v879065 M} (h : n.w697109 φ) (h' : n.w697109 ψ) : n.w697109 (φ * ψ) := by
  exact fun f => (h f).mul_right (h' f)
theorem w697109.v308409 {u : (v879065 M)ˣ} (h : n.w697109 u.1) : n.w697109 u⁻¹.1 := by
  exact fun f => (h f).units_inv_right
theorem w697109.w625158 {φ : v879065 M} (h : n.w697109 φ) {S : M.Sub Unit} (hS : n.w911999 S) : n.w911999
    (S.v945542 φ) := by
  refine n.w386315.1 (w926188 fun E hE => ?_)
  rw [Stab, ← v747052.Sub.w135733]
  erw [(h (E.indicator 1)).eq]
  rw [v747052.Sub.w135733]
  exact v747052.Sub.w316784 φ (w538317.1 (n.w386315.2 hS) E hE)
theorem w697109.w990904 {u : (v879065 M)ˣ} (h : n.w697109 u.1) {x : M.F} (hx : n.w746031 x) : n.w746031 (w287216 u •
    x) := by
  exact fun a => h.w625158 (hx a)
theorem _root_.w357961.w560388.w963078 {u : (v879065 M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) :
    w287216 u • x = x := by
  exact w560912.ext (funext fun a => by rw [w769543, ← w440119, w551076 h])
variable (n)
def _root_.w357961.w560388.w037675 (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem w706709 (p D : ℕ) : w481656 (w037675 p D) := by
  exact .v902640 (measurable_id.mul_const _).floor
theorem w795338 (p D : ℕ) (s t : Kˣ) : (n.v688623 fun a => ((s * t : Kˣ) : K) ^ w037675 p D a) =
    (n.v688623 fun a => (s : K) ^ w037675 p D a) * n.v688623 fun a => (t : K) ^ w037675 p D a := by
  have hs : ∀ u : Kˣ, w481656 fun a => (u : K) ^ w037675 p D a := fun u => ((w706709 p D).map fun i =>
      (u : K) ^ i).v712382 rfl
  simp only [v688623, Units.val_mul, mul_zpow]
  exact w409202 (hs s) (hs t)
theorem w447978 (p D : ℕ) : (n.v688623 fun a => ((1 : Kˣ) : K) ^ w037675 p D a) = 1 := by
  simp only [Units.val_one, one_zpow]
  exact w165171
def tor (p D : ℕ) : Kˣ →* (v879065 M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.v688623 fun a => (t : K) ^ w037675 p D a
    map_one' := n.w447978 p D
    map_mul' := n.w795338 p D }
theorem w808315 (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.v688623 fun a => (t : K) ^ w037675 p D a := rfl
def v780494 (p D : ℕ) (i : ℤ) : v879065 M := n.v688623 ({a | w037675 p D a = i}.indicator 1)
private theorem w457392 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    w037675 p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := by
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp)) D
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, w037675, Int.le_floor, div_le_iff₀ pos]
private theorem w983829 (p D : ℕ) (i : ℤ) : v825352 (n.v780494 p D i) = n.v205952.cell (w037675 p D ⁻¹' {i}) := by
  exact w312334 ((w706709 p D).w766448 i)
private theorem w667667 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * w322504.w553964 (v825352 (n.v780494 p D i)) := by
  have hs := w706709 p D
  refine (w560912.w832482 n.up (inv_pos.2 (pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hp))
      D))).congr fun i => ?_
  rw [← w322504.w230914, w983829, show w037675 p D ⁻¹' {i} = w037675 p D ⁻¹' Set.Ici i \ w037675 p D ⁻¹' Set.Ici
      (i + 1) by
      ext; simp; omega,
    n.v205952.w950659 _ ((hs.v499985 _).diff (hs.v499985 _)),
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (hs.v499985 _),
    ← n.v205952.w950659 _ (hs.v499985 _), ← n.v205952.w950659 _ (hs.v499985 _), w457392 hp,
    w457392 hp, n.w654965, n.w654965, div_eq_mul_inv, div_eq_mul_inv]
theorem w931247 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : w067741 M, (∀ i, G.π i = n.v780494 p D i) ∧
    (∀ φ : ℤ → K, G.v688623 φ = n.v688623 fun a => φ (w037675 p D a)) ∧ (∀ i : ℤ, G.v494659 i = n.up.step (i / (p :
        ℝ) ^ D)) ∧
    ∀ i : ℤ, G.v269580 i = ⨆ b > -(i / (p : ℝ) ^ D), n.w807418.step b := by
  have hs := w706709 p D
  have sup : ∀ T, ⨆ l ∈ T, v825352 (n.v780494 p D l) = n.v205952.cell (w037675 p D ⁻¹' T) := fun T =>
    (iSup_congr fun l => iSup_congr fun _ => n.w983829 p D l).trans
      (w043537.w111619 n.v205952 hs.w766448 hs.w361913 T).symm
  let G : w067741 M := ⟨n.v780494 p D, fun i => w873044 (hs.w766448 i), fun i j hij =>
    by erw [← w305339, w289628 (hs.w766448 i) (hs.w766448 j), w312334 ((hs.w766448 i).inter (hs.w766448 j)),
      ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.v205952.w476128],
    (iSup_congr fun i => n.w983829 p D i).trans (w043537.w589904 n.v205952 hs.w766448 hs.w361913),
    n.w667667 hp D⟩
  refine ⟨G, fun _ => rfl, fun φ => G.w061948 fun i => (G.w984951 φ i).trans
    (w630465 (hs.map φ) (hs.w766448 i) fun a ha => congrArg φ (show w037675 p D a = i from
        ha)).symm, fun i => (sup (Set.Ici i)).trans ?_,
    fun i => (sup (Set.Iio i)).trans ?_⟩
  · rw [w457392 hp, n.w654965]
  · rw [← Set.compl_Ici, Set.preimage_compl, w457392 hp, Set.compl_Ici]
    exact (w043537.w426544 n.v205952 _).trans (iSup_congr fun b => iSup_congr fun _ =>
        n.w757835 b)
theorem w383202 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (w520144 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := by
  exact Units.ext (n.w196339 h _)
end w816164

structure w509382 (C : w420018 X (M.Sub Unit)) (h : X → ℝ) : Prop where
  w766448 : Measurable h
  mem : MemLp h 2 C.ν
def w094551 {C : w420018 X (M.Sub Unit)} {h : X → ℝ} (hh : w509382 C h) : w816164 M :=
  ⟨C.w499190 (hh.mem.toLp h), C.w499190 (-hh.mem.toLp h), C.w966982 _⟩
section
variable {C : w420018 X (M.Sub Unit)} {h : X → ℝ} (hh : w509382 C h)
private theorem w199735 (a : ℝ) : (w094551 hh).up.step a = C.cell {x | a ≤ h x} := by
  exact C.w871590 _ hh.w766448 hh.mem.coeFn_toLp a
private theorem w379764 (a : ℝ) : (w094551 hh).w807418.step a = C.cell {x | a ≤ -h x} := by
  exact C.w871590 _ hh.w766448.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem w668163 {f : ℝ → K} (hf : w481656 f) : (w094551 hh).v688623 f = w571012 C (f ∘ h) := by
  refine w573352 (AlgHom.id K (v879065 M)) hh.w766448 (fun E hE => (w312334 hE).trans <| (w094551 hh).w905591
    (C := C.v663963 h hh.w766448) (fun a => (w199735 hh a).symm) (fun a => ?_) hE) hf
  exact (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (w379764 hh (-a)).symm
theorem w631184 {n : w816164 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.w807418.step a) : w094551 hh = n := by
  exact w816164.ext (w560912.ext (funext fun a => (w199735 hh a).trans (h₁ a)))
    (w560912.ext (funext fun a => (w379764 hh a).trans (h₂ a)))
end

end w357961.w560388
