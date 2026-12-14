module

public import P.M73559
import P.M04207
import P.M06831
import P.M43550
import P.M69934
import P.M77897

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052
open w903466 w357961.w080701
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)}

private theorem w843970 {Ω L : Type} [MeasurableSpace Ω] [w694147 L] (C : w420018 Ω L)
    {x x' : w560912 L} (o : w560912.w880964 x x') (h : ∀ F, MeasurableSet F → w560912.w911999 x x' (C.cell F))
    (c : ℝ) : C.w911999 (x.step c) := by
  have k : ∀ f : Lp ℝ 2 C.ν, w530770 x (C.w499190 f) + w530770 x' (C.w499190 f) = 0 := fun f => by
    rw [w044525 x, w044525 x']
    exact (o.w584887 _).1 fun a =>
      h _ ((Lp.aestronglyMeasurable f).measurable_mk measurableSet_Ici)
  refine (C.w023243 _).2 fun f => ((C.w966982 f).w584887 x).2 ?_ c
  linarith [k f, k (-f), (C.w966982 f).w572674 x, (C.w966982 f).w572674 x']
namespace w704127
open w049257
variable (d : w704127 ζ κ j E)

private theorem w013401 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0) i)) = ζ E (w174216 n (β, false) i) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [w119480, w483902 h d.w405995, v642264, Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_smul,
      Submodule.span_zero_singleton, (d.b.X β).w727006.bot]
    exact w322504.w608777 _ _
  · have := d.b.w166783 β 0 ⟨i, (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)⟩
      (Nat.le_of_succ_le_succ hi)
    simp only [v040221, ZMod.val_zero, Nat.cast_zero, zero_smul, add_zero] at this
    exact this.trans (w604890 h d.w405995 (β, false) ⟨i, _⟩).symm
private theorem w958306 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 1) (i + 1))) = ζ E (w174216 n (β, true) (i + 1)) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  exact (d.b.w919275 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans
    (w604890 h d.w405995 (β, true) ⟨i, _⟩).symm
private theorem w150964 (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.v663616 β z).up = w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0 + z • v663444 1) (j β + 1))) :=
  congrArg (w169362 (d.b.w553964 β)) ((d.b.X β).w744189 z)
private theorem w695135 (β : σ) :
    (d.v663616 β 0).up = w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0) (j β + 1))) := by
  rw [w150964, zero_smul, add_zero]
private def v836415 : σ × Bool → w816164 W.M
  | (β, false) => d.v663616 β 0
  | (β, true) => d.v598741 β

private def w201609 : w420018 (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.v663963 (flat σ) (flat σ).measurable

private theorem w638511 : ∃ f : σ × Bool → Lp ℝ 2 d.w201609.ν,
    (∀ q, f q =ᵐ[d.w201609.ν] fun x => x q) ∧ ∀ q, d.w201609.w499190 (f q) = ζ E (w174216 n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.w201609.cell {x | a ≤ x q} = (ζ E (w174216 n q (j q.1 + 1))).step a := by
    rintro ⟨β, _ | _⟩ a
    · rw [← d.w013401 β le_rfl, ← d.w695135]
      exact d.w697426.w562258 β a
    · rw [← d.w958306 β le_rfl]
      exact d.w697426.w361322 β a
  have mem : ∀ q, MemLp (fun x : σ × Bool → ℝ => x q) 2 d.w201609.ν := fun q =>
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply q).aemeasurable).1
      ((w560912.w556583 _ fun a =>
        (map_measureReal_apply (measurable_pi_apply q) measurableSet_Ici).trans
        ((d.w201609.w950659 _ (measurable_pi_apply q measurableSet_Ici)).symm.trans
          (congrArg val (cells q a)))) ▸ w560912.w292617 _)
  exact ⟨fun q => (mem q).toLp _, fun q => (mem q).coeFn_toLp, fun q => w560912.ext (funext fun a =>
    (d.w201609.w871590 _ (measurable_pi_apply q) (mem q).coeFn_toLp a).trans (cells q a))⟩
include d in
private theorem w763015 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    v645707 (b • ζ E w ⊞₂ w381257 Finset.univ fun q => a q • ζ E (w174216 n q (j q.1 + 1))) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  simpa [h.add _ _ _ d.w405995, h.smul _ _ _ d.w405995, w338109 h d.w405995] using
    d.ex.normal E (b • w + ∑ q, a q • w174216 n q (j q.1 + 1)) d.w405995
include d in
private theorem w292555 (q q' : σ × Bool) :
    w530770 (ζ E (w174216 n q (j q.1 + 1))) (ζ E (w174216 n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [w460754 h d.w405995 q q' (d.lt q.1) (d.lt q'.1)]
  split_ifs with e <;> simp [e]
private theorem w987695 :
    d.w201609.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, hx⟩ := d.w638511
  rw [w019764 d.w201609 hf hx (fun a => by simpa using d.w763015 0 a 0)
    fun q q' e => by rw [d.w292555, if_neg e]]
  simp only [← w206583, d.w292555, if_true]
theorem v008408 : d.C.ν = w733344 j κ := by
  rw [← (flat σ).map_symm_map (μ := w733344 j κ), w975475, ← d.w987695]
  exact (flat σ).map_symm_map.symm
theorem w402734 (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (w340883 ⁻¹' F) ⊔
        (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (w340883 ⁻¹' F)ᶜ := by
  rw [d.w622778]
  exact w843970 (d.C.v663963 w340883 w110173) (d.v663616 β _).w224517
    (fun _ => d.w544667 β _) c F hF
def v402590 (β : σ) : W.M.F :=
  w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0) (j β)) ⊞₂ (d.b.X β).ζ (v642264 (v663444 1) 1))
private theorem w447454 (β : σ) : d.v402590 β = w169362 (d.b.w553964 β) ((d.b.X β).ζ (w044751 p (j β))) := by
  rw [v402590, w809191 (d.b.X β).w727006.tow199202]
theorem w222759 (β : σ) : (d.v663616 β 0).up ⊞₂ (d.v663616 β (p ^ j β)).up = d.v402590 β ⊞₂ (d.v663616 β 0).up := by
  rw [w695135, w150964, w447454, ← w322504.w127528, ← w322504.w127528, w625695 (d.b.X β).w727006.tow199202]
private theorem w365136 (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    w560912.w746031 (w169362 (d.b.w553964 β') ((d.b.X β').ζ (v642264 (v663444 l) (j β' + 1))))
      (w169362 (d.b.w553964 β') ((d.b.X β').ζ (hyp 1 l))) (d.v402590 β) := by
  have w727006 := (d.b.X β').w727006.tow199202
  have o : w560912.w880964 ((d.b.X β').ζ (v642264 (v663444 l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    w103036 (p := p) (v663444 l) ▸ (w727006.w143768 1).w224517 l
  rw [w447454]
  rcases eq_or_ne β β' with rfl | ne
  · exact w322504.w391645 _ _ o (w254586 w727006 hl)
  · refine ((w322504.w253856 _ _ o).w584887 _).2 ?_
    rw [d.b.w775305 β β' _ _ ne (.inl w991473) (.inl (w616680 _ _)),
      d.b.w775305 β β' _ _ ne (.inl w991473) (.inr (w995239 _ _)), add_zero]
theorem w572741 (β : σ) (a : ℝ) : d.C.w911999 ((d.v402590 β).step a) :=
  d.w697426.w990904 _ fun β' =>
    ⟨by rw [w816164.w911999, w695135]; exact d.w365136 β β' (.inl rfl) a,
      d.w365136 β β' (.inr rfl) a⟩
private def w861924 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  w174216 n (β, false) (j β) + w174216 n (β, true) 1 + w174216 n (β, false) (j β + 1)

private theorem w348238 (β : σ) : d.v402590 β ⊞₂ (d.v663616 β 0).up = ζ E (w861924 n j β) := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  rw [w861924, h.add _ _ _ d.w405995, h.add _ _ _ d.w405995, ← d.w013401 β (Nat.le_succ _),
    ← d.w013401 β le_rfl, ← d.w958306 β (Nat.zero_le _), v402590, d.w695135]
  exact congrArg (· ⊞₂ _) (w322504.w127528 _ _ _ _)
private theorem w867545 (β : σ) (a : ℝ) : d.w201609.w911999 ((ζ E (w861924 n j β)).step a) :=
    fun F hF => by
  refine ((d.C.w023243 _).2 fun f => ?_) _ ((flat σ).measurable hF)
  rw [← d.w348238]
  refine (d.C.w966982 f).w867545 (fun b => (d.C.w023243 _).1 (d.w572741 β b) f)
    (fun b => ?_) a
  rw [← d.w697426.w562258]
  exact (d.C.w023243 _).1
    (d.C.w840473 (measurableSet_le measurable_const (by fun_prop))) f
private def w346507 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem w568112 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, w346507 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp [w346507, add_mul, Finset.sum_add_distrib, Pi.single_apply]
  field_simp
  ring
include d in
private theorem w329747 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) :
    w530770 (ζ E (w174216 n q i)) (ζ E (w861924 n j β)) = (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) +
      (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [w861924, w011158 h d.w405995, w011158 h d.w405995, w460754 h d.w405995 _ _ hi this.le,
    w460754 h d.w405995 _ _ hi (by omega), w460754 h d.w405995 _ _ hi this]
include d in
private theorem w726760 (β : σ) (q : σ × Bool) :
    w530770 (ζ E (w174216 n q (j q.1 + 1))) (ζ E (w861924 n j β)) = w346507 j β q * ((j q.1 + 1) * κ) := by
  rw [d.w329747 β q (d.lt q.1)]
  rcases q with ⟨β', _ | _⟩ <;> by_cases e : β' = β
  all_goals first | (subst e; simp [w346507] <;> field_simp <;> ring) | simp [w346507, e, Pi.single_apply]
include d in
private theorem w374202 (β : σ) : w225675 (ζ E (w861924 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨_, _, h⟩ := d.ex.zeta
  have := d.lt β
  rw [← w206583]
  nth_rw 2 [w861924]
  rw [w011158 h d.w405995, w011158 h d.w405995, w044525, d.w329747 β _ this.le, w044525,
    d.w329747 β _ (by omega), w044525, d.w329747 β _ this]
  simp
  ring
private theorem w235957 (β : σ) :
    ∑ q, w346507 j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  rw [Fintype.sum_eq_add (β, false) (β, true) (by simp) fun q hq => by
    simp [w346507, Pi.single_apply, hq.1, hq.2]]
  simp [w346507]
  field_simp
  ring
theorem v551651 (β : σ) (A : Set (v080436 σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    w553964 (d.C.cell A ⊓ (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  have hκ := d.ex.pos
  have hj : (j β : ℝ) / (j β + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  obtain ⟨f, hf, hx⟩ := d.w638511
  obtain ⟨μ, _, fst, w263609, law⟩ := w686169 d.w201609 hf hx (d.w867545 β) (d.w763015 _)
  have hA' := (flat σ).symm.measurable hA
  have pre : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have key := w962781 μ (v := fun q => (j q.1 + 1) * κ) (r := w346507 j β)
    (N := (4 * j β + 2) * κ) (w := 2 * κ) (fun q => by positivity)
    (by rw [w235957]; exact sub_le_self _ (by positivity)) (by positivity)
    (by rw [w235957]; nlinarith [mul_le_mul_of_nonneg_left hj hκ.le]) (fun c b => by
      rw [law, d.w374202]
      congr 2
      simp [d.w292555, d.w726760, mul_ite, _root_.sq]) hA' hs (a := a + a')
    fun q hq => by rw [w568112]; exact (h _ hq).2
  rw [← w322504.w230914]
  refine le_trans (w560912.w472769 (le_inf (inf_le_left.trans (congrArg d.C.cell pre).ge) ?_))
    ((w263609 _ _ hA').symm.le.trans (key.trans_eq ?_))
  · rw [d.w622778, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast, ← d.w348238, ← d.w222759]
    refine le_trans (inf_le_inf_right _ ?_) (w560912.w570824 _ _ a a')
    rw [← d.w697426.w562258]
    exact d.C.w872841 hA (measurableSet_le measurable_const (by fun_prop))
      (ae_of_all _ fun ω hω => (h ω hω).1)
  · rw [fst, show 2 * (2 * κ) = 4 * κ by ring]
    exact congrArg _ ((map_measureReal_apply (flat σ).measurable hA').trans (congrArg _ pre))
def w281695 : w207321 p W.M j κ where
  C := d.C
  law := d.v008408
  Y z s t := (w616670 ζ j E z s t).step
  w536150 := d.w855168
  fix z _ _ c h := congrArg (fun x : W.M.F => x.step c) (d.v062926 z h)
  move := d.move
  w402734 := d.w402734
  meet := d.v551651
end w704127

end w357961.w560388.w779380
