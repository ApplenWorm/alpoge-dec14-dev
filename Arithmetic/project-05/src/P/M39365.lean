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
variable {K : Type} [Field K] {M M' : w322504.{0} K} {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

structure w481656 {β : Type} (f : X → β) : Prop where
  w766448 : ∀ k, MeasurableSet (f ⁻¹' {k})
  w361913 : (Set.range f).Countable
namespace w481656
variable {β γ δ : Type} {f : X → β} {g : X → γ}
private theorem v499985 (hf : w481656 f) (T : Set β) : MeasurableSet (f ⁻¹' T) :=
  w043537.v267083 hf.w766448 hf.w361913 T
theorem const (k : β) : w481656 fun _ : X => k :=
  ⟨fun j => MeasurableSet.const (k ∈ ({j} : Set β)), (Set.countable_singleton k).mono Set.range_const_subset⟩
theorem comp (hf : w481656 f) {h : Y → X} (hh : Measurable h) : w481656 (f ∘ h) :=
  ⟨fun k => hh (hf.w766448 k), hf.w361913.mono (Set.range_comp_subset_range h f)⟩
theorem map (hf : w481656 f) (φ : β → γ) : w481656 fun x => φ (f x) :=
  ⟨fun k => hf.v499985 (φ ⁻¹' {k}), (hf.w361913.image φ).mono (Set.range_comp φ f).le⟩
private theorem v908891 (hf : w481656 f) (hg : w481656 g) : w481656 fun x => (f x, g x) :=
  ⟨fun k => (Set.mk_preimage_prod f g ▸ (hf.w766448 k.1).inter (hg.w766448 k.2) :
      MeasurableSet ((fun x => (f x, g x)) ⁻¹' {k.1} ×ˢ {k.2})).congr (by rw [Set.singleton_prod_singleton]),
    (hf.w361913.prod hg.w361913).mono (Set.range_subset_iff.2 fun x =>
      Set.mk_mem_prod (Set.mem_range_self x) (Set.mem_range_self x))⟩
theorem map₂ (hf : w481656 f) (hg : w481656 g) (φ : β → γ → δ) : w481656 fun x => φ (f x) (g x) :=
  (hf.v908891 hg).map fun k => φ k.1 k.2
theorem v902640 {h : X → ℤ} (hh : Measurable h) : w481656 h :=
  ⟨fun k => hh (measurableSet_singleton k), Set.to_countable _⟩
theorem v371112 {E : Set X} (hE : MeasurableSet E) : w481656 (E.indicator (1 : X → K)) := by
  classical
  have prop : w481656 fun x => x ∈ E :=
    ⟨fun k => measurable_mem.2 hE (measurableSet_singleton k), Set.to_countable _⟩
  exact prop.map fun q => if q then (1 : K) else 0
end w481656

section Cell
variable (C : w420018 X (M.Sub Unit))
private theorem v378646 {e : Set X → v879065 M}
    (inter : ∀ E F, MeasurableSet E → MeasurableSet F → e (E ∩ F) = e E * e F)
    (image : ∀ E, MeasurableSet E → v825352 (e E) = C.cell E) {f : X → K} (hf : w481656 f) :
    ∃ u : v879065 M, ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → u * e E = k • e E := by
  obtain ⟨u, hu⟩ := w322504.w509447 (fun k => k • e (f ⁻¹' {k}))
    ((w043537.w253046 C.ν hf.w766448).of_nonneg_of_le (fun _ => w322504.w445682 _) fun k =>
      (w322504.w168669 ((v747052.Sub.w245241 k _ ⊤).trans (image _ (hf.w766448 k)).le)).trans
        (C.w950659 _ (hf.w766448 k)).le)
  refine ⟨u, fun k E hE h => (sub_eq_zero.1 (w521557 hu
    ((eventually_ge_atTop {k}).mono fun s hk => ?_))).symm⟩
  have empty : e ∅ = 0 := w305339.1 ((image _ .empty).trans C.w476128)
  have sum : (∑ j ∈ s, j • e (f ⁻¹' {j})) * e E = k • e E := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.singleton_subset_iff.1 hk) fun j _ hj => ?_,
      smul_mul_assoc, ← inter _ _ (hf.w766448 k) hE, Set.inter_eq_right.2 (show E ⊆ f ⁻¹' {k} from h)]
    rw [smul_mul_assoc, ← inter _ _ (hf.w766448 j) hE,
      Set.eq_empty_of_forall_notMem (s := _ ∩ E) fun x hx => hj (hx.1.symm.trans (h x hx.2)), empty,
      _root_.smul_zero]
  rw [← sum, ← sub_mul]
  exact (w322504.w606456 _ _).1
theorem w932676 : ∃ F : (X → K) → v879065 M, F 1 = 1 ∧
    (∀ f g, w481656 f → w481656 g → F (f * g) = F f * F g ∧ F (f + g) = F f + F g) ∧
    (∀ (a : K) f, w481656 f → F (a • f) = a • F f) ∧
    (∀ f, w481656 f → v825352 (F f) = C.cell {x | f x ≠ 0}) ∧ ∀ f, ¬ w481656 f → F f = 0 := by
  classical
  obtain ⟨e, univ, inter, -, image, -⟩ := w322504.w074632 C
  choose u hu using fun f (hf : w481656 f) => v378646 C inter image hf
  let F : (X → K) → v879065 M := fun f => if hf : w481656 f then u f hf else 0
  have spec : ∀ {f}, w481656 f → ∀ k E, MeasurableSet E → (∀ x ∈ E, f x = k) → F f * e E = k • e E :=
    fun {f} hf => by simpa only [F, dite_eq_left hf] using hu f hf
  have top : ∀ {β : Type} {q : X → β}, w481656 q → ⨆ k, v825352 (e (q ⁻¹' {k})) = ⊤ := fun hq =>
    (iSup_congr fun k => image _ (hq.w766448 k)).trans (w043537.w589904 C hq.w766448 hq.w361913)
  refine ⟨F, ?_, fun f g hf hg => ?_, fun a f hf => w043537.w568678 (top hf) fun k => ?_, fun f hf => ?_,
    fun f hf => dite_eq_right hf⟩
  · simpa [univ] using spec (f := 1) (.const 1) 1 _ .univ fun _ _ => rfl
  · have w766448 := (hf.v908891 hg).w766448
    have fst := fun k => spec hf k.1 _ (w766448 k) fun _ hx => congrArg Prod.fst hx
    have snd := fun k => spec hg k.2 _ (w766448 k) fun _ hx => congrArg Prod.snd hx
    refine ⟨w043537.w568678 (top (hf.v908891 hg)) fun k => ?_, w043537.w568678 (top (hf.v908891 hg)) fun k => ?_⟩
    · rw [mul_assoc, snd, mul_smul_comm, fst, smul_smul, mul_comm k.2]
      exact spec (hf.map₂ hg (· * ·)) _ _ (w766448 k) fun _ hx => congrArg (fun k : K × K => k.1 * k.2) hx
    · rw [add_mul, fst, snd, ← add_smul]
      exact spec (hf.map₂ hg (· + ·)) _ _ (w766448 k) fun _ hx => congrArg (fun k : K × K => k.1 + k.2) hx
  · rw [smul_mul_assoc, spec hf k _ (hf.w766448 k) fun _ hx => hx, smul_smul]
    exact spec (hf.map (a * ·)) _ _ (hf.w766448 k) fun _ hx => congrArg (a * ·) hx
  · have cells := w043537.w111619 C hf.w766448 hf.w361913 {0}ᶜ
    rw [v825352, ← top hf, w322504.w989222]
    refine (iSup_congr fun k => ?_).trans cells.symm
    rw [← w613999, spec hf k _ (hf.w766448 k) fun _ hx => hx]
    by_cases hk : k = 0
    · simp [hk, w305339]
    · rw [w043537.w003185 hk, iSup_pos (Set.mem_compl_singleton_iff.2 hk), v825352, image _ (hf.w766448 k)]
def w571012 (f : X → K) : v879065 M := (w932676 C).choose f
variable {C} {f g : X → K}
theorem w165171 : w571012 C 1 = 1 := (w932676 C).choose_spec.1
theorem w409202 (hf : w481656 f) (hg : w481656 g) : w571012 C (f * g) = w571012 C f * w571012 C g :=
  ((w932676 C).choose_spec.2.1 f g hf hg).1
theorem w086005 (hf : w481656 f) (hg : w481656 g) : w571012 C (f + g) = w571012 C f + w571012 C g :=
  ((w932676 C).choose_spec.2.1 f g hf hg).2
theorem w148283 (a : K) (hf : w481656 f) : w571012 C (a • f) = a • w571012 C f := (w932676 C).choose_spec.2.2.1 a f hf
theorem w999259 (hf : w481656 f) : v825352 (w571012 C f) = C.cell {x | f x ≠ 0} := (w932676 C).choose_spec.2.2.2.1 f hf
private theorem w481402 (hf : ¬ w481656 f) : w571012 C f = 0 := (w932676 C).choose_spec.2.2.2.2 f hf
theorem w908007 (hf : w481656 f) (hg : w481656 g) : w322504.v857391 (w571012 C f - w571012 C g) = C.ν.real {x | f x ≠ g x} := by
  have simp : w481656 (f - g) := hf.map₂ hg (· - ·)
  have sub : w571012 C f - w571012 C g = w571012 C (f - g) := by rw [sub_eq_iff_eq_add, ← w086005 simp hg, sub_add_cancel]
  rw [sub, ← w832570, w999259 simp, ← w322504.w230914, C.w950659 {x | (f - g) x ≠ 0} (simp.v499985 {0}ᶜ)]
  exact congrArg _ (Set.ext fun x => sub_ne_zero)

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
  rw [sub_eq_iff_eq_add, ← w086005 (.v371112 hE.compl) (.v371112 hE), Set.indicator_compl_add_self, w165171]
private theorem w312334 (hE : MeasurableSet E) : v825352 (w571012 C (E.indicator (1 : X → K))) = C.cell E := by
  rw [w999259 (.v371112 hE)]
  exact congrArg _ (Set.support_indicator.trans (by rw [Function.support_one, Set.inter_univ]))
private theorem w630465 (hf : w481656 f) (hE : MeasurableSet E) {k : K} (h : ∀ x ∈ E, f x = k) :
    w571012 C f * w571012 C (E.indicator 1) = k • w571012 C (E.indicator 1) := by
  rw [← w409202 hf (.v371112 hE), ← w148283 k (.v371112 hE)]
  refine congrArg _ (funext fun x => ?_)
  by_cases hx : x ∈ E
  · simp [hx, h x hx]
  · simp [hx]
private theorem w698746 {β : Type} {q : X → β} (hq : w481656 q) {u v : v879065 M}
    (h : ∀ k, u * w571012 C ((q ⁻¹' {k}).indicator 1) = v * w571012 C ((q ⁻¹' {k}).indicator 1)) : u = v :=
  w043537.w568678 ((iSup_congr fun k => w312334 (hq.w766448 k)).trans (w043537.w589904 C hq.w766448 hq.w361913)) h
end w562478

private theorem w269848 (hf : w481656 f) : Tendsto (fun s : Finset K =>
    w322504.v857391 (w571012 C f - ∑ k ∈ s, k • w571012 C ((f ⁻¹' {k}).indicator 1))) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => w322504.w445682 _) (fun s => ?_) (w043537.w798268 C hf.w766448 hf.w361913)
  have w766448 := (hf.v499985 (s : Set K)).compl
  have w433116 : w571012 C f - ∑ k ∈ s, k • w571012 C ((f ⁻¹' {k}).indicator 1) =
      w571012 C f * w571012 C ((f ⁻¹' (s : Set K))ᶜ.indicator 1) := w698746 hf fun j => by
    have zero : w571012 C ((∅ : Set X).indicator (1 : X → K)) = 0 := w305339.1 ((w312334 .empty).trans C.w476128)
    have w775305 : ∀ k ≠ j, k • w571012 C ((f ⁻¹' {k}).indicator 1) * w571012 C ((f ⁻¹' {j}).indicator 1) = 0 := fun k hk => by
      rw [smul_mul_assoc, w289628 (hf.w766448 k) (hf.w766448 j), ← Set.preimage_inter,
        (Set.disjoint_singleton.2 hk).inter_eq, Set.preimage_empty, zero, _root_.smul_zero]
    rw [sub_mul, Finset.sum_mul, mul_assoc, w289628 w766448 (hf.w766448 j), ← Set.preimage_compl, ← Set.preimage_inter]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single_of_mem j hj fun k _ => w775305 k, smul_mul_assoc, w873044 (hf.w766448 j),
        w630465 hf (hf.w766448 j) fun _ hx => hx, sub_self, Set.inter_singleton_of_notMem (not_not.2 hj),
        Set.preimage_empty, zero, mul_zero]
    · rw [Finset.sum_eq_zero fun k hk => w775305 k (ne_of_mem_of_not_mem hk hj), sub_zero,
        Set.inter_singleton_of_mem hj]
  rw [w433116, ← w312334 (K := K) w766448]
  exact (w322504.w606456 _ _).2
private theorem w546364 (hf : w481656 f) {S T : M.Sub Unit}
    (h : ∀ k, S.v945542 (w571012 C ((f ⁻¹' {k}).indicator 1)) ≤ T) : S.v945542 (w571012 C f) ≤ T :=
  w043537.w211116 (w269848 hf) fun _ =>
    v747052.Sub.w962122 fun k _ => (v747052.Sub.w245241 k _ S).trans (h k)
private theorem w538317 {S : M.Sub Unit} :
    C.w911999 S ↔ ∀ E, MeasurableSet E → Stab (w571012 C (E.indicator 1)) S :=
  forall₂_congr fun E hE => by
    rw [← w312334 (K := K) hE, ← w312334 (K := K) hE.compl, ← w533913 hE]
    exact (v747052.w388351 (w873044 hE) S).symm
theorem w737917 {S : M.Sub Unit} (hS : C.w911999 S) (f : X → K) : Stab (w571012 C f) S := by
  by_cases hf : w481656 f
  · exact w546364 hf fun k => w538317.1 hS _ (hf.w766448 k)
  · exact w481402 (C := C) hf ▸ Stab.v665726 S
theorem w926188 {S : M.Sub Unit} (h : ∀ E, MeasurableSet E → Stab (w571012 C (E.indicator 1)) S) : C.w911999 S :=
  w538317.2 h
private theorem w303348 {φ : v879065 M} (h : ∀ E, MeasurableSet E → Stab φ (C.cell E)) (f : X → K) :
    Commute (w571012 C f) φ := by
  by_cases hf : w481656 f
  · refine w698746 (C := C) hf fun k => ?_
    have comm : Commute (w571012 C ((f ⁻¹' {k}).indicator 1)) φ := w043537.w839227 (w873044 (hf.w766448 k))
      (by rw [w312334 (hf.w766448 k)]; exact h _ (hf.w766448 k))
      (by rw [w533913 (hf.w766448 k), w312334 (hf.w766448 k).compl]; exact h _ (hf.w766448 k).compl)
    have const := w630465 (C := C) hf (hf.w766448 k) fun _ hx => hx
    rw [mul_assoc, ← comm.eq, ← mul_assoc, const, mul_assoc, const, smul_mul_assoc, mul_smul_comm, comm.eq]
  · exact w481402 (C := C) hf ▸ Commute.zero_left _
private theorem w573352 (ψ : v879065 M →ₐ[K] v879065 M') {C' : w420018 Y (M'.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → v825352 (ψ (w571012 C (E.indicator 1))) = C'.cell (h ⁻¹' E)) (hf : w481656 f) :
    ψ (w571012 C f) = w571012 C' (f ∘ h) := by
  have idem : ∀ E, MeasurableSet E → ψ (w571012 C (E.indicator 1)) = w571012 C' ((h ⁻¹' E).indicator 1) := fun E hE =>
    v747052.w311867 (by rw [← map_mul, w873044 hE]) (w873044 (hh hE)) ((cell E hE).trans (w312334 (hh hE)).symm)
      (by
        rw [← map_one ψ, ← map_sub, w533913 hE, map_one, w533913 (hh hE)]
        exact (cell _ hE.compl).trans (w312334 (hh hE).compl).symm)
  refine w698746 (C := C') (hf.comp hh) fun k => ?_
  rw [w630465 (hf.comp hh) ((hf.comp hh).w766448 k) fun _ hx => hx, Set.preimage_comp, ← idem _ (hf.w766448 k),
    ← map_mul, w630465 hf (hf.w766448 k) fun _ hx => hx, _root_.map_smul]
private theorem w477990 {C' : w420018 Y (M.Sub Unit)} {h : Y → X} (hh : Measurable h)
    (cell : ∀ E, MeasurableSet E → C.cell E = C'.cell (h ⁻¹' E)) (hf : w481656 f) : w571012 C f = w571012 C' (f ∘ h) :=
  w573352 (AlgHom.id K _) hh (fun E hE => (w312334 hE).trans (cell E hE)) hf
theorem w099887 {𝒜 : Set (Set X)} (ring : IsSetRing 𝒜) (univ : Set.univ ∈ 𝒜)
    (w766448 : ∀ E ∈ 𝒜, MeasurableSet E) {x y : M.F} {c : ℝ}
    (h : ∀ E ∈ 𝒜, w633124 (w571012 C (E.indicator 1)) x y c) (hf : (Set.range f).Countable)
    (hf' : ∀ k, MeasurableSet[.generateFrom 𝒜] (f ⁻¹' {k})) : w633124 (w571012 C f) x y c := by
  have le : MeasurableSpace.generateFrom 𝒜 ≤ ‹MeasurableSpace X› := MeasurableSpace.generateFrom_le w766448
  refine fun a => w546364 ⟨fun k => le _ (hf' k), hf⟩ fun k => ?_
  obtain ⟨ε, lim, pos⟩ : ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ n, 0 < ε n :=
    ⟨_, tendsto_one_div_add_atTop_nhds_zero_nat, fun _ => Nat.one_div_pos_of_nat⟩
  choose A mem small using fun n => exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (mα := .generateFrom 𝒜) (μ := C.ν.trim le) ring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.2 univ, by simp⟩ rfl (hf' k)
    (ENNReal.ofReal_pos.2 (pos n))
  refine w043537.w211116 (squeeze_zero (fun _ => w322504.w445682 _) (fun n => ?_) lim) fun n => h _ (mem n) a
  rw [w908007 (.v371112 (le _ (hf' k))) (.v371112 (w766448 _ (mem n)))]
  refine ENNReal.toReal_le_of_le_ofReal (pos n).le
    (((measure_mono fun x hx => ?_).trans (le_trim le)).trans (small n).le)
  by_cases h₁ : x ∈ f ⁻¹' {k} <;> by_cases h₂ : x ∈ A n <;> simp_all [Set.mem_symmDiff]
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
  obtain ⟨C₀, coord, w990904⟩ := comm.w957648
  let C := C₀.v663963 (fun q => q ()) (measurable_pi_apply ())
  have up : ∀ a, C.cell (Set.Ici a) = n.up.step a := fun a => (coord () a).1
  have w807418 : ∀ a, C.cell (Set.Iic (-a)) = n.w807418.step a := fun a =>
    (congrArg C₀.cell (Set.ext fun q => le_neg)).trans (coord () a).2
  refine ⟨C, (w560912.w556583 _ fun a => ?_).symm, fun a => ⟨up a, w807418 a⟩, fun S => ⟨fun h => ?_, fun h E hE => ?_⟩⟩
  · rw [← up, C.w950659 _ measurableSet_Ici]
  · refine (n.w224517.w023243 S).2 fun a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)
    rw [← up, ← w807418, neg_neg]
    refine (h _ (measurableSet_Ici (a := a))).le.trans (sup_le_sup_left (inf_le_inf_left S ?_) _)
    exact w043537.w927027 C measurableSet_Ici.compl measurableSet_Iic (Set.compl_Ici.le.trans Set.Iio_subset_Iic_self)
  · exact w990904 S (fun _ => h) _ (measurable_pi_apply () hE)
def v205952 : w420018 ℝ (M.Sub Unit) := n.w957648.choose
private theorem w654965 (a : ℝ) : n.v205952.cell (Set.Ici a) = n.up.step a := (n.w957648.choose_spec.2.1 a).1
private theorem w757835 (a : ℝ) : n.v205952.cell (Set.Iic (-a)) = n.w807418.step a :=
  (n.w957648.choose_spec.2.1 a).2
private theorem w917099 (a : ℝ) : n.v205952.cell (Set.Iic a) = n.w807418.step (-a) := by rw [← w757835, neg_neg]
private theorem w386315 {S : M.Sub Unit} : n.v205952.w911999 S ↔ n.w911999 S := n.w957648.choose_spec.2.2 S
private theorem w905591 {C : w420018 ℝ (M.Sub Unit)} (up : ∀ a, C.cell (Set.Ici a) = n.up.step a)
    (w807418 : ∀ a, C.cell (Set.Iic a) = n.w807418.step (-a)) {E : Set ℝ} (hE : MeasurableSet E) : n.v205952.cell E = C.cell E :=
  w043537.w721708 (fun a => (n.w654965 a).trans (up a).symm) (fun a => (n.w917099 a).trans (w807418 a).symm) hE
def v688623 (f : ℝ → K) : v879065 M := w571012 n.v205952 f
def w697109 (φ : v879065 M) : Prop := ∀ f, Commute (n.v688623 f) φ
def map {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (n : w816164 M) : w816164 M' :=
  ⟨w169362 h n.up, w169362 h n.w807418, w322504.w253856 _ _ n.w224517⟩
theorem w196339 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (f : ℝ → K) :
    w520144 Φ (n.v688623 f) = (n.map h).v688623 f := by
  by_cases hf : w481656 f
  · refine w573352 (w520144 Φ) measurable_id (fun E hE => ?_) hf
    rw [v825352, ← Φ.w922136, ← w147806, ← v825352, w312334 hE]
    exact ((n.map h).w905591 (C := n.v205952.v878620 (Φ.app Unit) (h Unit))
      (fun a => congrArg (Φ.app Unit) (n.w654965 a)) (fun a => congrArg (Φ.app Unit) (n.w917099 a)) hE).symm
  · rw [v688623, v688623, w481402 hf, w481402 hf, map_zero]
theorem w988799 (f : ℝ → K) : n.v480196.v688623 f = n.v688623 fun a => f (-a) := by
  by_cases hf : w481656 f
  · refine w477990 measurable_neg (fun E hE => n.v480196.w905591 (C := n.v205952.v663963 _ measurable_neg)
      (fun a => ?_) (fun a => ?_) hE) hf
    · exact (congrArg n.v205952.cell (Set.ext fun b => le_neg)).trans (n.w757835 a)
    · exact (congrArg n.v205952.cell (Set.ext fun b => neg_le)).trans (n.w654965 (-a))
  · have hf' : ¬ w481656 fun a => f (-a) := fun h => hf (by simpa [Function.comp_def] using h.comp measurable_neg)
    rw [v688623, v688623, w481402 hf, w481402 hf']
theorem w095933 (a : ℝ) : v825352 (n.v688623 ((Set.Ici a).indicator 1)) = n.up.step a :=
  (w312334 measurableSet_Ici).trans (n.w654965 a)
theorem w114777 (a : ℝ) : v825352 (n.v688623 ((Set.Iic (-a)).indicator 1)) = n.w807418.step a :=
  (w312334 measurableSet_Iic).trans (n.w757835 a)
variable {n m}
theorem w522434 {S : M.Sub Unit} (h : n.w911999 S) (f : ℝ → K) : Stab (n.v688623 f) S :=
  w737917 (n.w386315.2 h) f
theorem w233240 {φ : v879065 M} : n.w697109 φ ↔ (∀ a, Stab φ (n.up.step a)) ∧ ∀ a, Stab φ (n.w807418.step a) :=
  ⟨fun h => ⟨fun a => n.w095933 a ▸ w043537.w286705 (h _),
      fun a => n.w114777 a ▸ w043537.w286705 (h _)⟩,
    fun h => w303348 fun _ => w043537.w457093 n.v205952 (fun a => (n.w654965 a).symm ▸ h.1 a)
      fun a => (n.w917099 a).symm ▸ h.2 (-a)⟩
theorem w961386 (h : n.w746031 m.up) (h' : n.w746031 m.w807418) (f : ℝ → K) : n.w697109 (m.v688623 f) := by
  obtain ⟨up, w807418⟩ := m.w224517.w982359 n.w224517 h h'
  exact w233240.2 ⟨fun a => w522434 (up a) f, fun a => w522434 (w807418 a) f⟩
theorem w697109.mul {φ ψ : v879065 M} (h : n.w697109 φ) (h' : n.w697109 ψ) : n.w697109 (φ * ψ) := fun f => (h f).mul_right (h' f)
theorem w697109.v308409 {u : (v879065 M)ˣ} (h : n.w697109 u.1) : n.w697109 u⁻¹.1 := fun f => (h f).units_inv_right
theorem w697109.w625158 {φ : v879065 M} (h : n.w697109 φ) {S : M.Sub Unit} (hS : n.w911999 S) : n.w911999 (S.v945542 φ) := by
  refine n.w386315.1 (w926188 fun E _ => ?_)
  rw [Stab, ← v747052.Sub.w135733, ← v688623, (h _).eq, v747052.Sub.w135733]
  exact v747052.Sub.w316784 φ (w522434 hS _)
theorem w697109.w990904 {u : (v879065 M)ˣ} (h : n.w697109 u.1) {x : M.F} (hx : n.w746031 x) : n.w746031 (w287216 u • x) :=
  fun a => h.w625158 (hx a)
theorem _root_.w357961.w560388.w963078 {u : (v879065 M)ˣ} {x : M.F} (h : ∀ a, Stab u.1 (x.step a)) : w287216 u • x = x :=
  w560912.ext (funext fun a => w322504.w481802 (h a) (w221558 u _).ge)

variable (n)
def _root_.w357961.w560388.w037675 (p D : ℕ) (a : ℝ) : ℤ := ⌊a * (p : ℝ) ^ D⌋
private theorem w706709 (p D : ℕ) : w481656 (w037675 p D) := .v902640 (measurable_id.mul_const _).floor
theorem w795338 (p D : ℕ) (s t : Kˣ) : (n.v688623 fun a => ((s * t : Kˣ) : K) ^ w037675 p D a) =
    (n.v688623 fun a => (s : K) ^ w037675 p D a) * n.v688623 fun a => (t : K) ^ w037675 p D a := by
  rw [v688623, v688623, v688623, ← w409202 ((w706709 p D).map ((s : K) ^ ·)) ((w706709 p D).map ((t : K) ^ ·))]
  exact congrArg _ (funext fun a => mul_zpow _ _ _)
theorem w447978 (p D : ℕ) : (n.v688623 fun a => ((1 : Kˣ) : K) ^ w037675 p D a) = 1 :=
  (congrArg n.v688623 (funext fun _ => one_zpow _)).trans w165171
def tor (p D : ℕ) : Kˣ →* (v879065 M)ˣ := MonoidHom.toHomUnits
  { toFun := fun t => n.v688623 fun a => (t : K) ^ w037675 p D a
    map_one' := n.w447978 p D
    map_mul' := n.w795338 p D }
theorem w808315 (p D : ℕ) (t : Kˣ) : (n.tor p D t).1 = n.v688623 fun a => (t : K) ^ w037675 p D a := rfl
def v780494 (p D : ℕ) (i : ℤ) : v879065 M := n.v688623 ({a | w037675 p D a = i}.indicator 1)
private theorem w457392 {p : ℕ} (hp : p ≠ 0) (D : ℕ) (i : ℤ) :
    w037675 p D ⁻¹' Set.Ici i = Set.Ici (i / (p : ℝ) ^ D) := Set.ext fun a => by
  rw [Set.mem_preimage, Set.mem_Ici, Set.mem_Ici, w037675, Int.le_floor, div_le_iff₀ (by positivity)]
private theorem w983829 (p D : ℕ) (i : ℤ) : v825352 (n.v780494 p D i) = n.v205952.cell (w037675 p D ⁻¹' {i}) :=
  w312334 ((w706709 p D).w766448 i)
private theorem w667667 {p : ℕ} (hp : p ≠ 0) (D : ℕ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * w322504.w553964 (v825352 (n.v780494 p D i)) := by
  refine (n.up.w832482 (δ := ((p : ℝ) ^ D)⁻¹) (by positivity)).congr fun i => congrArg _ ?_
  have cell : w037675 p D ⁻¹' {i} = w037675 p D ⁻¹' Set.Ici i \ w037675 p D ⁻¹' Set.Ici (i + 1) := Set.ext fun a => by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]
    omega
  have w766448 := (w706709 p D).v499985
  rw [w983829, ← w322504.w230914, n.v205952.w950659 _ (w766448 _), cell,
    measureReal_sdiff (Set.preimage_mono (Set.Ici_subset_Ici.2 (by omega))) (w766448 _),
    ← n.v205952.w950659 _ (w766448 _), ← n.v205952.w950659 _ (w766448 _), w457392 hp, w457392 hp,
    w654965, w654965, div_eq_mul_inv, div_eq_mul_inv]
theorem w931247 {p : ℕ} (hp : p ≠ 0) (D : ℕ) : ∃ G : w067741 M, (∀ i, G.π i = n.v780494 p D i) ∧
    (∀ φ : ℤ → K, G.v688623 φ = n.v688623 fun a => φ (w037675 p D a)) ∧ (∀ i : ℤ, G.v494659 i = n.up.step (i / (p : ℝ) ^ D)) ∧
    ∀ i : ℤ, G.v269580 i = ⨆ b > -(i / (p : ℝ) ^ D), n.w807418.step b := by
  have simp := w706709 p D
  have join : ∀ T : Set ℤ, ⨆ l ∈ T, v825352 (n.v780494 p D l) = n.v205952.cell (w037675 p D ⁻¹' T) := fun T => by
    simp only [w983829]
    exact (w043537.w111619 n.v205952 simp.w766448 simp.w361913 T).symm
  let G : w067741 M :=
    { π := n.v780494 p D
      idem i := w873044 (simp.w766448 i)
      w775305 i j hij := w305339.1 <| (congrArg v825352 (w289628 (simp.w766448 i) (simp.w766448 j))).trans <| by
        rw [w312334 ((simp.w766448 i).inter (simp.w766448 j)),
          ((Set.disjoint_singleton.2 hij).preimage _).inter_eq, n.v205952.w476128]
      total := (iSup_congr (n.w983829 p D)).trans (w043537.w589904 n.v205952 simp.w766448 simp.w361913)
      sq := n.w667667 hp D }
  refine ⟨G, fun _ => rfl, fun φ => G.w061948 fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [G.w984951]
    exact (w630465 (simp.map φ) (simp.w766448 i) fun _ ha => congrArg φ ha).symm
  · exact (join (Set.Ici i)).trans (by rw [w457392 hp, w654965])
  · refine (join (Set.Iio i)).trans ?_
    rw [← Set.compl_Ici, Set.preimage_compl, w457392 hp, Set.compl_Ici, w043537.w426544]
    simp only [w757835]
theorem w383202 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (p D : ℕ) (t : Kˣ) :
    Units.map (w520144 Φ).toMonoidHom (n.tor p D t) = (n.map h).tor p D t := Units.ext (n.w196339 h _)
end w816164

structure w509382 (C : w420018 X (M.Sub Unit)) (h : X → ℝ) : Prop where
  w766448 : Measurable h
  mem : MemLp h 2 C.ν
def w094551 {C : w420018 X (M.Sub Unit)} {h : X → ℝ} (hh : w509382 C h) : w816164 M :=
  ⟨C.w499190 (hh.mem.toLp h), C.w499190 (-hh.mem.toLp h), C.w966982 _⟩
section
variable {C : w420018 X (M.Sub Unit)} {h : X → ℝ} (hh : w509382 C h)
private theorem w199735 (a : ℝ) : (w094551 hh).up.step a = C.cell {x | a ≤ h x} :=
  C.w871590 _ hh.w766448 hh.mem.coeFn_toLp a
private theorem w379764 (a : ℝ) : (w094551 hh).w807418.step a = C.cell {x | a ≤ -h x} :=
  C.w871590 _ hh.w766448.neg ((Lp.coeFn_neg _).trans hh.mem.coeFn_toLp.neg) a
theorem w668163 {f : ℝ → K} (hf : w481656 f) : (w094551 hh).v688623 f = w571012 C (f ∘ h) :=
  w477990 hh.w766448 (fun _ => (w094551 hh).w905591 (C := C.v663963 h hh.w766448) (fun a => (w199735 hh a).symm)
    fun a => (congrArg C.cell (Set.ext fun _ => neg_le_neg_iff.symm)).trans (w379764 hh (-a)).symm) hf
theorem w631184 {n : w816164 M} (h₁ : ∀ a, C.cell {x | a ≤ h x} = n.up.step a)
    (h₂ : ∀ a, C.cell {x | a ≤ -h x} = n.w807418.step a) : w094551 hh = n :=
  w816164.ext (w560912.ext (funext fun a => (w199735 hh a).trans (h₁ a)))
    (w560912.ext (funext fun a => (w379764 hh a).trans (h₂ a)))
end

end w357961.w560388
