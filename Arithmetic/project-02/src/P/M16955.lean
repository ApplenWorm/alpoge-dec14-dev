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

private theorem w843970 {Ω L : Type} [MeasurableSpace Ω] [w694147 L] (C : w420018 Ω L) {x x' : w560912 L}
    (o : w560912.w880964 x x') (h : ∀ F, MeasurableSet F → w560912.w911999 x x' (C.cell F)) (c : ℝ) : C.w911999 (x.step c) := by
  refine (C.w023243 _).2 fun f => ((C.w966982 f).w584887 x).2 ?_ c
  have w990904 : ∀ g, w530770 x (C.w499190 g) + w530770 x' (C.w499190 g) = 0 := fun g => by
    rw [w044525 x, w044525 x']
    exact (o.w584887 _).1 fun a => h _ ((Lp.aestronglyMeasurable g).measurable_mk measurableSet_Ici)
  linarith [w990904 f, w990904 (-f), (C.w966982 f).w572674 x, (C.w966982 f).w572674 x']

namespace w704127
open w049257
variable (d : w704127 ζ κ j E)

private theorem w013401 (β : σ) {i : ℕ} (hi : i ≤ j β + 1) :
    w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0) i)) = ζ E (w174216 n (β, false) i) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rcases i with _ | i
  · rw [w232462, (d.b.X β).w727006.bot, w119480, w483902 h d.w405995, w169362, w322504.w608777]
  · have lt : i < n := (Nat.le_of_succ_le_succ hi).trans_lt (d.lt β)
    simpa [w604890 h d.w405995 _ ⟨i, lt⟩, v040221] using d.b.w166783 β 0 ⟨i, lt⟩ (Nat.le_of_succ_le_succ hi)

private theorem w958306 (β : σ) {i : ℕ} (hi : i ≤ j β) :
    w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 1) (i + 1))) = ζ E (w174216 n (β, true) (i + 1)) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  exact (d.b.w919275 β ⟨i, hi.trans_lt (d.lt β)⟩ hi).trans (w604890 h d.w405995 (β, true) ⟨i, _⟩).symm

private theorem w150964 (β : σ) (z : ZMod (p ^ (j β + 1))) :
    (d.v663616 β z).up = w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0 + z • v663444 1) (j β + 1))) :=
  congrArg (w169362 (d.b.w553964 β)) ((d.b.X β).w744189 z)

private theorem w695135 (β : σ) : (d.v663616 β 0).up = w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0) (j β + 1))) := by
  rw [w150964, _root_.zero_smul, add_zero]

private def v836415 : σ × Bool → w816164 W.M
  | (β, false) => d.v663616 β 0
  | (β, true) => d.v598741 β

private theorem w725504 : ∀ q, (d.v836415 q).up = ζ E (w174216 n q (j q.1 + 1))
  | (β, false) => (d.w695135 β).trans (d.w013401 β le_rfl)
  | (β, true) => d.w958306 β le_rfl

private def w201609 : w420018 (σ × Bool → ℝ) (W.M.Sub Unit) := d.C.v663963 (flat σ) (flat σ).measurable

private theorem w638511 : ∃ f : σ × Bool → Lp ℝ 2 d.w201609.ν,
    (∀ q, f q =ᵐ[d.w201609.ν] fun x => x q) ∧ ∀ q, d.w201609.w499190 (f q) = ζ E (w174216 n q (j q.1 + 1)) := by
  have cells : ∀ q a, d.w201609.cell {x | a ≤ x q} = (d.v836415 q).up.step a ∧ d.w201609.cell {x | a ≤ -x q} = (d.v836415 q).w807418.step a := by
    rintro ⟨β, _ | _⟩ a
    · exact ⟨d.w697426.w562258 β a, d.w697426.w131698 β a⟩
    · exact ⟨d.w697426.w361322 β a, d.w697426.w740434 β a⟩
  choose f hf w499190 _ using w560912.w638511 d.w201609 cells
  exact ⟨f, hf, fun q => (w499190 q).trans (d.w725504 q)⟩

include d in
private theorem w763015 (w : (σ × Bool) × Fin n → ℝ≥0) (a : σ × Bool → ℝ≥0) (b : ℝ≥0) :
    v645707 (b • ζ E w ⊞₂ w381257 Finset.univ fun q => a q • ζ E (w174216 n q (j q.1 + 1))) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  simp only [← h.smul E _ _ d.w405995, ← w338109 h d.w405995, ← h.add E _ _ d.w405995]
  exact d.ex.normal E _ d.w405995

include d in
private theorem w292555 (q q' : σ × Bool) : w530770 (ζ E (w174216 n q (j q.1 + 1))) (ζ E (w174216 n q' (j q'.1 + 1))) =
    if q = q' then (j q.1 + 1) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [w460754 h d.w405995 _ _ (d.lt _) (d.lt _)]
  split_ifs with e
  · simp [e]
  · rfl

private theorem w987695 : d.w201609.ν = Measure.pi fun q => gaussianReal 0 ((j q.1 + 1) * κ).toNNReal := by
  obtain ⟨f, hf, w499190⟩ := d.w638511
  rw [w019764 d.w201609 hf w499190 (fun a => by simpa using d.w763015 0 a 0) fun q q' ne => by simp [d.w292555, ne]]
  simp only [← w206583, d.w292555, ite_true]

theorem v008408 : d.C.ν = w733344 j κ := (flat σ).map_measurableEquiv_injective (d.w987695.trans (w975475 j κ).symm)

private theorem w463320 (β : σ) : w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0 = (d.v663616 β (p ^ j β)).up := by
  rw [d.w622778, Pi.single_eq_same, Int.cast_pow, Int.cast_natCast]

theorem w402734 (β : σ) (c : ℝ) (F : Set (σ → ℝ)) (hF : MeasurableSet F) :
    (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c =
      (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (w340883 ⁻¹' F) ⊔
        (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step c ⊓ d.C.cell (w340883 ⁻¹' F)ᶜ := by
  rw [d.w463320]
  exact w843970 (d.C.v663963 w340883 w110173) (d.v663616 β _).w224517 (fun _ => d.w544667 β _) c F hF
def v402590 (β : σ) : W.M.F := w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 0) (j β)) ⊞₂ (d.b.X β).ζ (v642264 (v663444 1) 1))
private theorem w447454 (β : σ) : d.v402590 β = w169362 (d.b.w553964 β) ((d.b.X β).ζ (w044751 p (j β))) :=
  congrArg (w169362 (d.b.w553964 β)) (w809191 (d.b.X β).w727006.tow199202)
theorem w222759 (β : σ) : (d.v663616 β 0).up ⊞₂ (d.v663616 β (p ^ j β)).up = d.v402590 β ⊞₂ (d.v663616 β 0).up := by
  rw [w695135, w150964, w447454, ← w322504.w127528, ← w322504.w127528, w625695 (d.b.X β).w727006.tow199202]

private theorem w365136 (β β' : σ) {l : ℕ} (hl : l = 0 ∨ l = 1) :
    w560912.w746031 (w169362 (d.b.w553964 β') ((d.b.X β').ζ (v642264 (v663444 l) (j β' + 1)))) (w169362 (d.b.w553964 β') ((d.b.X β').ζ (hyp 1 l)))
      (d.v402590 β) := by
  have w224517 : w560912.w880964 ((d.b.X β').ζ (v642264 (v663444 l) (j β' + 1))) ((d.b.X β').ζ (hyp 1 l)) :=
    (d.b.X β').w727006.tow199202.w224517 (.inl (w616680 _ _)) (.inr (w995239 1 l)) (w103036 (v663444 l : w617383 p (j β')) ▸ w546812 1 l)
  rw [w447454]
  rcases eq_or_ne β β' with rfl | ne
  · exact w391645 _ _ w224517 (w254586 (d.b.X β).w727006.tow199202 hl)
  · rw [(w253856 _ _ w224517).w584887, d.b.w775305 _ _ _ _ ne (.inl w991473) (.inl (w616680 _ _)),
      d.b.w775305 _ _ _ _ ne (.inl w991473) (.inr (w995239 1 l)), add_zero]

theorem w572741 (β : σ) (a : ℝ) : d.C.w911999 ((d.v402590 β).step a) :=
  d.w697426.w990904 _ fun β' => ⟨by
    rw [w816164.w911999, w695135]
    exact d.w365136 β β' (.inl rfl) a, d.w365136 β β' (.inr rfl) a⟩

private def w861924 (n : ℕ) (j : σ → ℕ) (β : σ) : (σ × Bool) × Fin n → ℝ≥0 :=
  w174216 n (β, false) (j β) + w174216 n (β, true) 1 + w174216 n (β, false) (j β + 1)

private theorem w348238 (β : σ) : d.v402590 β ⊞₂ (d.v663616 β 0).up = ζ E (w861924 n j β) := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [v402590, w169362, w322504.w127528, w861924, h.add E _ _ d.w405995, h.add E _ _ d.w405995, ← d.w013401 β (j β).le_succ,
    ← d.w958306 β (Nat.zero_le _), ← d.w013401 β le_rfl, w695135]

private theorem w867545 (β : σ) (a : ℝ) : d.w201609.w911999 ((ζ E (w861924 n j β)).step a) := fun F hF => by
  obtain ⟨f, -, w499190⟩ := d.w638511
  rw [← d.w348238, show (d.v663616 β 0).up = _ from d.w725504 (β, false), ← w499190]
  exact (d.w201609.w160584 (fun b G hG => d.w572741 β b _ ((flat σ).measurable hG)) _ 0).2 a F hF

private def w346507 (j : σ → ℕ) (β : σ) : σ × Bool → ℝ :=
  Pi.single (β, false) ((2 * j β + 1) / (j β + 1) : ℝ) + Pi.single (β, true) (1 / (j β + 1) : ℝ)

private theorem w568112 (β : σ) (x : σ × Bool → ℝ) :
    ∑ q, w346507 j β q * x q = x (β, false) + (j β * x (β, false) + x (β, true)) / (j β + 1) := by
  simp only [w346507, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  ring

include d in
private theorem w329747 (β : σ) (q : σ × Bool) {i : ℕ} (hi : i ≤ n) : w530770 (ζ E (w174216 n q i)) (ζ E (w861924 n j β)) =
    (if q = (β, false) then (min i (j β) : ℕ) * κ else 0) + (if q = (β, true) then (min i 1 : ℕ) * κ else 0) +
      if q = (β, false) then (min i (j β + 1) : ℕ) * κ else 0 := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [w861924, w011158 h d.w405995, w011158 h d.w405995, w460754 h d.w405995 _ _ hi (d.lt β).le,
    w460754 h d.w405995 _ _ hi ((Nat.zero_le _).trans_lt (d.lt β)), w460754 h d.w405995 _ _ hi (d.lt β)]

include d in
private theorem w726760 (β : σ) (q : σ × Bool) :
    w530770 (ζ E (w174216 n q (j q.1 + 1))) (ζ E (w861924 n j β)) = w346507 j β q * ((j q.1 + 1) * κ) := by
  rw [d.w329747 β q (d.lt _), w346507, Pi.add_apply, Pi.single_apply, Pi.single_apply]
  by_cases h₁ : q = (β, false)
  · simp [h₁]
    field_simp
    ring
  · by_cases h₂ : q = (β, true)
    · simp [h₂]
      field_simp
    · simp [h₁, h₂]

include d in
private theorem w374202 (β : σ) : w225675 (ζ E (w861924 n j β)) ^ 2 = (4 * j β + 2) * κ := by
  obtain ⟨κ₁, l, h⟩ := d.ex.zeta
  rw [← w206583]
  nth_rw 2 [w861924]
  rw [w011158 h d.w405995, w011158 h d.w405995]
  simp only [w044525 (ζ E (w861924 n j β))]
  rw [d.w329747 β _ (d.lt β).le, d.w329747 β _ ((Nat.zero_le _).trans_lt (d.lt β)), d.w329747 β _ (d.lt β)]
  simp
  ring

private theorem w235957 (β : σ) :
    ∑ q, w346507 j β q ^ 2 * ((j q.1 + 1) * κ) = (4 * j β + 2) * κ - 2 * κ * (j β / (j β + 1)) := by
  simp only [pow_two, mul_assoc, w568112]
  simp [w346507]
  field_simp
  ring

theorem v551651 (β : σ) (A : Set (v080436 σ)) (a a' s : ℝ) (hA : MeasurableSet A) (hs : 0 ≤ s)
    (h : ∀ ω ∈ A, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') :
    w553964 (d.C.cell A ⊓ (w616670 ζ j E (Pi.single β (p ^ j β)) (Pi.single β 1) 0).step a') ≤
      Real.exp (-s ^ 2 / (4 * κ)) * d.C.ν.real A := by
  obtain ⟨f, hf, w499190⟩ := d.w638511
  obtain ⟨μ, _, fst, w263609, law⟩ := w686169 d.w201609 hf w499190 (d.w867545 β) (d.w763015 _)
  have pos := d.ex.pos
  have back : flat σ ⁻¹' ((flat σ).symm ⁻¹' A) = A := by ext; simp
  have hA' := (flat σ).symm.measurable hA
  have w348245 : 0 ≤ (j β : ℝ) / (j β + 1) ∧ (j β : ℝ) / (j β + 1) ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have inside : d.C.cell A ⊓ (d.v663616 β (p ^ j β)).up.step a' ≤ d.C.cell A ⊓ (ζ E (w861924 n j β)).step (a + a') := by
    have low : d.C.cell A ≤ (d.v663616 β 0).up.step a := by
      rw [← d.w697426.w562258]
      exact d.C.w872841 hA (measurableSet_le measurable_const (by fun_prop)) (.of_forall fun ω hω => (h ω hω).1)
    rw [← d.w348238, ← d.w222759]
    exact le_inf inf_le_left ((inf_le_inf_right _ low).trans (w560912.w570824 _ _ a a'))
  have tail := w962781 μ (v := fun q => (j q.1 + 1) * κ) (r := w346507 j β) (N := (4 * j β + 2) * κ) (w := 2 * κ)
    (fun q => by positivity) (by rw [w235957]; nlinarith [w348245.1]) (by positivity)
    (by rw [w235957]; nlinarith [w348245.2])
    (fun c b => by simpa only [d.w292555, d.w726760, d.w374202, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← pow_two] using law c b)
    hA' hs (a := a + a') fun x hx => by rw [w568112]; exact (h _ hx).2
  rw [w263609 _ _ hA', fst, show d.w201609.ν = d.C.ν.map (flat σ) from rfl, map_measureReal_apply (flat σ).measurable hA',
    show d.w201609.cell _ = d.C.cell (flat σ ⁻¹' _) from rfl, back, show 2 * (2 * κ) = 4 * κ by ring] at tail
  rw [d.w463320]
  exact (w919496.w472769 inside).trans tail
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
