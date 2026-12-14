module

public import P.M59107
public import P.M61352
import P.M12741
import P.M38440
import P.M64333

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052
open w903466 w357961.w080701
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n : ℕ} {ζ : w075803.w745122 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)}

def w436391 (z : σ → ℤ) (E : σ × Bool → w131897 → ZMod (p ^ n)) : σ × Bool → w131897 → ZMod (p ^ n)
  | (β, false) => E (β, false) + (z β : ZMod (p ^ n)) • E (β, true)
  | (β, true) => E (β, true)
def w304597 (n : ℕ) (j : σ → ℕ) (s t : σ → ℝ≥0) : (σ × Bool) × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = j q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def w616670 (ζ : w075803.w745122 W n) (j : σ → ℕ) (E : σ × Bool → w131897 → ZMod (p ^ n)) (z : σ → ℤ)
    (s t : σ → ℝ≥0) : W.M.F :=
  ζ (w436391 z E) (w304597 n j s t)
private theorem w813579 (z : σ → ℤ) (s t : σ → ℝ≥0) :
    w616670 ζ j E z s t = ζ (w436391 z E) (w304597 n j s t) := rfl
structure w704127 (ζ : w075803.w745122 W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → w131897 → ZMod (p ^ n)) where
  ex : v307400 ζ κ
  lt : ∀ β, j β < n
  w405995 : w369767 fun ω α => E α ω
  b : v741353 ζ κ j E

theorem w706320 {m : ℕ} {Ω : w322504.{0} (w702044 p)} (X : w248723 m Ω κ) :
    w560912.w880964 (X.ζ (v642264 (v663444 1) (m + 1))) (X.ζ (hyp 1 1)) := by
  rw [w103036]
  exact (X.w727006.tow199202.w143768 1).w224517 1
section w209440
variable {m : ℕ}
private theorem w314035 (v : w617383 p m) : w480725 (.span _ {v} : w943200 p m) :=
  .inl (Submodule.fg_span_singleton _)
private theorem w693266 (l : ℕ) : w480725 (hyp 1 l : w943200 p m) := .inr (w995239 1 l)
private theorem w038213 {l l' : ℕ} (ne : l ≠ l') : v663444 l ∈ (hyp 1 l' : w943200 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem w548733 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {v663444 0 + w • v663444 1} : w943200 p m) (hyp 1 0) := by
  have c : IsCompl (.span _ {v663444 0} : w943200 p m) (hyp 1 0) := w546812 1 0
  have h1 : w • v663444 1 ∈ (hyp 1 0 : w943200 p m) := Submodule.smul_mem _ w (w038213 one_ne_zero)
  refine ⟨Submodule.disjoint_def.2 fun _ w573381 hv' => ?_, codisjoint_iff.2 (top_unique ?_)⟩
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 w573381
    have := c.disjoint.le_bot ⟨Submodule.smul_mem _ a (Submodule.mem_span_singleton_self _),
      by simpa using Submodule.sub_mem _ hv' (Submodule.smul_mem _ a h1)⟩
    simp at this; simp [this]
  · rw [← c.sup_eq_top]
    refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right
    have := Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.mem_span_singleton_self (v663444 0 + w • v663444 1)))
      (Submodule.mem_sup_right (S := (.span _ {v663444 0 + w • v663444 1} : w943200 p m)) h1)
    simpa using this
end w209440

namespace w704127
variable (d : w704127 ζ κ j E)
def v663616 (β : σ) (z : ZMod (p ^ (j β + 1))) : w816164 W.M := ((d.b.X β).w284285 z).map (d.b.w553964 β)
def v598741 (β : σ) : w816164 W.M := w816164.map (d.b.w553964 β) ⟨_, _, w706320 (d.b.X β)⟩
structure w195637 (C : w420018 (v080436 σ) (W.M.Sub Unit)) : Prop where
  w562258 : ∀ β a, C.cell {ω | a ≤ (ω β).1} = (d.v663616 β 0).up.step a
  w131698 : ∀ β a, C.cell {ω | a ≤ -(ω β).1} = (d.v663616 β 0).w807418.step a
  w361322 : ∀ β a, C.cell {ω | a ≤ (ω β).2} = (d.v598741 β).up.step a
  w740434 : ∀ β a, C.cell {ω | a ≤ -(ω β).2} = (d.v598741 β).w807418.step a
  w990904 : ∀ S, (∀ β, (d.v663616 β 0).w911999 S ∧ (d.v598741 β).w911999 S) → C.w911999 S

private abbrev Z (β : σ) (N : w943200 p (j β)) : W.M.F := w169362 (d.b.w553964 β) ((d.b.X β).ζ N)

private theorem w150964 (β : σ) (w : ZMod (p ^ (j β + 1))) :
    (d.v663616 β w).up = d.Z β (.span _ {v663444 0 + w • v663444 1}) := by
  change w169362 (d.b.w553964 β) ((d.b.X β).w284285 w).up = _
  rw [w248723.w744189, w103036]
private theorem w695135 (β : σ) : (d.v663616 β 0).up = d.Z β (.span _ {v663444 0}) := by
  simp [w150964]
private theorem w434737 (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.v663616 β w).w807418 = d.Z β (hyp 1 0) := rfl
private theorem w465397 (β : σ) : (d.v598741 β).up = d.Z β (.span _ {v663444 1}) := by
  change w169362 (d.b.w553964 β) ((d.b.X β).ζ (v642264 (v663444 1) (j β + 1))) = _
  rw [w103036]
private theorem w525890 (β : σ) : (d.v598741 β).w807418 = d.Z β (hyp 1 1) := rfl
private theorem w137987 {β : σ} {A A' N : w943200 p (j β)} (o : w560912.w880964 ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : w560912.w746031 ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    w560912.w746031 (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((w322504.w253856 _ _ o).w584887 _).2 ?_
  rw [w322504.w948989, w322504.w948989]
  exact (o.w584887 _).1 h
private theorem w517619 {β β' : σ} (ne : β ≠ β') {A A' : w943200 p (j β)} {N : w943200 p (j β')}
    (hA : w480725 A) (hA' : w480725 A') (hN : w480725 N) (o : w560912.w880964 (d.Z β A) (d.Z β A')) :
    w560912.w746031 (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.w584887 _).2 ?_
  rw [w044525, d.b.w775305 β β' A N ne hA hN, w044525, d.b.w775305 β β' A' N ne hA' hN, add_zero]
private theorem w220507 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1)))
    {N : w943200 p (j β')} (hN : w480725 N) :
    (d.v663616 β w).w746031 (d.Z β' N) := by
  exact d.w517619 ne (w314035 _) (w693266 0) hN (d.v663616 β w).w224517
private theorem w220565 (β : σ) (w : ZMod (p ^ (j β + 1))) {N : w943200 p (j β)} (hN : w480725 N)
    (e : N ≤ hyp 1 0 ∨ v663444 0 + w • v663444 1 ∈ N) : (d.v663616 β w).w746031 (d.Z β N) := by
  have c := w548733 w
  have w512847 := (d.b.X β).w727006.tow199202
  change w560912.w746031 (d.v663616 β w).up (d.v663616 β w).w807418 _
  rw [w150964, w434737]
  refine d.w137987 (w512847.w224517 (w314035 _) (w693266 0) c) ?_
  exact e.elim (fun e => w512847.w943628 (Submodule.fg_span_singleton _) (w995239 1 0) c hN (.inr e))
    fun e => w512847.w071880 (Submodule.fg_span_singleton _) (w995239 1 0) c hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))
private theorem v473848 : w560912.w469112 (fun α : σ × Bool => d.Z α.1 (.span _ {v663444 α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  refine ⟨fun α => w322504.w253856 _ _ (((d.b.X α.1).w727006.tow199202.w143768 1).w224517 _),
    fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  have k := (d.b.X β).w727006.tow199202.w143768 1
  rcases eq_or_ne β β' with rfl | ne
  · exact ⟨d.w137987 (k.w224517 b.toNat) (k.w990904 _ b'.toNat).1,
      d.w137987 (k.w224517 b.toNat) (k.w990904 _ b'.toNat).2⟩
  · have o := w322504.w253856 (d.b.φ β) (d.b.w553964 β Unit) (k.w224517 b.toNat)
    exact ⟨d.w517619 ne (w314035 _) (w693266 _) (w314035 _) o,
      d.w517619 ne (w314035 _) (w693266 _) (w693266 _) o⟩
theorem w957648 : ∃ C, d.w195637 C := by
  obtain ⟨C₀, coord, w990904⟩ := d.v473848.w957648
  let π : (σ × Bool → ℝ) → v080436 σ := fun q β => (q (β, false), q (β, true))
  have hπ : Measurable π := measurable_pi_iff.2 fun β => by fun_prop
  refine ⟨C₀.v663963 π hπ, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => w990904 S (fun ⟨β, b⟩ => ?_) _ (hπ hE)⟩
  · rw [w695135]; exact (coord (β, false) a).1
  · rw [w465397]; exact (coord (β, true) a).1
  · cases b
    exacts [by simpa [w816164.w911999, w695135, w434737] using (hS β).1,
      by simpa [w816164.w911999, w465397, w525890] using (hS β).2]
def C : w420018 (v080436 σ) (W.M.Sub Unit) := d.w957648.choose
theorem w697426 : d.w195637 d.C := d.w957648.choose_spec
include d in
theorem w303764 (z : σ → ℤ) : w369767 fun ω α => w436391 z E α ω := by
  let e : (σ × Bool → ZMod (p ^ n)) ≃ _ :=
    { toFun := fun v α => if α.2 then v α else v α + z α.1 * v (α.1, true)
      invFun := fun v α => if α.2 then v α else v α - z α.1 * v (α.1, true)
      left_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp
      right_inv := fun v => funext fun ⟨β, b⟩ => by cases b <;> simp }
  have h : (fun ω α => w436391 z E α ω) = fun ω => e (fun α => E α ω) := by
    funext ω ⟨β, b⟩; cases b <;> simp [e, w436391]
  rw [h]
  exact ⟨d.w405995.1.imp fun _ hI _ _ h => congrArg e (hI h), fun c => by
    simp only [Equiv.apply_eq_iff_eq_symm_apply]; exact d.w405995.2 _⟩
private theorem w600712 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    w616670 ζ j E z s t = ζ (fun _ : Unit => w436391 z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have hw : w304597 n j s t = Pi.single ((β, b), (⟨j β, d.lt β⟩ : Fin n)) 1 := by
    funext ⟨α, i⟩; simp only [w304597, e]
    by_cases h : α = (β, b) <;> simp [Pi.single_apply, h, Fin.ext_iff]
  rw [w813579, hw]
  refine (hz.sub (w436391 z E) ⟨fun _ : Unit => (β, b), fun _ _ _ => rfl⟩ _ (d.w303764 z)
    fun q hq => ?_).trans ?_
  · rw [Pi.single_apply, if_neg]; rintro rfl; exact hq ⟨(), rfl⟩
  · congr 1; funext ⟨⟨⟩, i⟩; simp [Pi.single_apply]; exact if_congr (and_iff_right rfl) rfl rfl
theorem w622778 (z : σ → ℤ) (β : σ) : w616670 ζ j E z (Pi.single β 1) 0 = (d.v663616 β (z β)).up := by
  have hr : v040221 p (j β + 1) ((z β : ℤ) : ZMod (p ^ n)) = ((z β : ℤ) : ZMod (p ^ (j β + 1))) := by
    rw [w659106 (d.lt β), map_intCast]
  rw [d.w600712 z β false (s := Pi.single β 1) (t := 0) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply], w150964, ← w103036, ← hr]
  exact (d.b.w166783 β _ ⟨j β, d.lt β⟩ le_rfl).symm
theorem w544277 (z : σ → ℤ) (β : σ) : w616670 ζ j E z 0 (Pi.single β 1) = (d.v598741 β).up := by
  rw [d.w600712 z β true (s := 0) (t := Pi.single β 1) fun ⟨β', c⟩ => by
    cases c <;> simp [Pi.single_apply]]
  exact (d.b.w919275 β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem w657668 (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    w616670 ζ j E z (s + s') (t + t') = w616670 ζ j E z s t ⊞₂ w616670 ζ j E z s' t' := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [w813579]
  rw [← hz.add _ _ _ (d.w303764 z)]
  congr 1
  funext q
  simp only [w304597, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem w012684 (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    w616670 ζ j E z (c • s) (c • t) = c • w616670 ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [w813579]
  rw [← hz.smul _ _ _ (d.w303764 z)]
  congr 1
  funext q
  simp only [w304597, Pi.smul_apply]
  split_ifs <;> simp
private theorem w414950 (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.v663616 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.v598741 β).up)) (s t : σ → ℝ≥0) :
    P s t (w616670 ζ j E z s t) := by
  have h0 : w616670 ζ j E z 0 0 = 0 := by simpa using d.w012684 z 0 0 0
  have k := Finset.sum_induction (s := Finset.univ)
    (fun β => (Pi.single β (s β), Pi.single β (t β)))
    (fun q => P q.1 q.2 (w616670 ζ j E z q.1 q.2))
    (fun a b ha hb => by simpa [d.w657668] using add _ _ _ _ _ _ ha hb) (by simpa [h0] using zero)
    fun β _ => by
      simpa [← Pi.single_smul', ← d.w012684, ← d.w657668, ← d.w622778 z β, ← d.w544277 z β]
        using add _ _ _ _ _ _ (left β (s β)) (right β (t β))
  simpa [Prod.fst_sum, Prod.snd_sum, Finset.univ_sum_single] using k
theorem w043260 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.v663616 β w).w746031 (w616670 ζ j E z s t) := by
  have o := (d.v663616 β w).w224517
  refine (o.w584887 _).2 (d.w414950 z
    (P := fun s t y => s β = 0 → w903466.w478944 (d.v663616 β w).up (d.v663616 β w).w807418 y)
    (fun _ => w858241 _ _) (fun s t y s' t' y' h h' e => ?_) (fun β' c e => ?_)
    (fun β' c _ => .smul ?_ c) s t hs)
  · have e' : s β + s' β = 0 := e
    exact w903466.w478944.box o (h (add_eq_zero.1 e').1) (h' (add_eq_zero.1 e').2)
  · rcases eq_or_ne β β' with rfl | ne
    · simp only [Pi.single_eq_same] at e; subst e; simpa using w858241 _ _
    · exact .smul ((o.w584887 _).1 (d.w220507 ne w (w314035 _))) c
  · refine (o.w584887 _).1 ?_
    rw [w465397]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.w220565 β w (w314035 _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (w038213 one_ne_zero)))
    · exact d.w220507 ne w (w314035 _)
theorem w928108 {β β' : σ} (h : β ≠ β') (w w') :
    (d.v663616 β w).w746031 (d.v663616 β' w').up ∧ (d.v663616 β w).w746031 (d.v663616 β' w').w807418 := by
  rw [w150964, w434737]
  exact ⟨d.w220507 h w (w314035 _), d.w220507 h w (w693266 0)⟩
private theorem w772661 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.w499190 (f β) = (d.v663616 β 0).up ∧
      d.C.w499190 (-f β) = (d.v663616 β 0).w807418) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.w499190 (g β) = (d.v598741 β).up ∧
      d.C.w499190 (-g β) = (d.v598741 β).w807418 := by
  have c := d.w697426
  choose f hf using fun β => w960171.w918359 d.C
    ((measurable_pi_apply β).fst) fun a => ⟨c.w562258 β a, c.w131698 β a⟩
  choose g hg using fun β => w960171.w918359 d.C
    ((measurable_pi_apply β).snd) fun a => ⟨c.w361322 β a, c.w740434 β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩
private theorem w083266 (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ w340883 ω β} = (d.Z β (.span _ {v663444 0} ⊔ .span _ {v663444 1})).step a ∧
      d.C.cell {ω | a ≤ -w340883 ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.w772661
  obtain ⟨⟨hf, f1, f2⟩, hg, g1, g2⟩ := h β
  have w732350 : Disjoint (.span _ {v663444 0} : w943200 p (j β)) (.span _ {v663444 1}) :=
    (w546812 1 1).disjoint.symm.mono_left
      ((Submodule.span_singleton_le_iff_mem _ _).2 (w038213 zero_ne_one))
  have e := (Lp.coeFn_add (f β) (g β)).trans (hf.add hg)
  have m : Measurable fun ω : v080436 σ => w340883 ω β := (measurable_pi_apply β).comp w110173
  refine ⟨(d.C.w871590 _ m e a).symm.trans ?_,
    (d.C.w871590 _ m.neg ((Lp.coeFn_neg _).trans e.neg) a).symm.trans ?_⟩
  · rw [d.C.w246466, f1, g1, w695135, w465397, ← w322504.w127528,
      (d.b.X β).w727006.w161072 (w314035 _) (w314035 _) w732350]
  · rw [neg_add, d.C.w246466, f2, g2, w434737, w525890, ← w322504.w127528,
      (d.b.X β).w727006.w480590 (w693266 0) (w693266 1)
        ((w546812 1 1).codisjoint.mono_left
          ((Submodule.span_singleton_le_iff_mem _ _).2 (w038213 one_ne_zero)))]
theorem w544667 (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.v663616 β w).w911999 (d.C.cell (w340883 ⁻¹' F)) := by
  refine (d.v663616 β w).w224517.w727204.w480638 d.C w110173 (fun β' a => ?_)
    (fun β' a => ?_) hF <;> simp only [d.w083266] <;> rcases eq_or_ne β β' with rfl | ne
  exacts [d.w220565 β w ((w314035 _).v479243 (w314035 _)) (.inr
      (add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))))) a,
    d.w220507 ne w ((w314035 _).v479243 (w314035 _)) a,
    d.w220565 β w ((w693266 0).v467638 (w693266 1)) (.inl inf_le_left) a,
    d.w220507 ne w ((w693266 0).v467638 (w693266 1)) a]
theorem w855168 (s t : σ → ℝ≥0) (c : ℝ) :
    (w616670 ζ j E 0 s t).step c = d.C.cell {ω | c ≤ v957874 s t ω} := by
  obtain ⟨f, g, h⟩ := d.w772661
  obtain ⟨F, hF, e⟩ :=
    d.w414950 0 (P := fun s t y => ∃ F : Lp ℝ 2 d.C.ν, F =ᵐ[d.C.ν] v957874 s t ∧ d.C.w499190 F = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [v957874]), d.C.w020489⟩
      (fun s t y s' t' y' ⟨F, hF, e⟩ ⟨F', hF', e'⟩ => ⟨F + F', (Lp.coeFn_add F F').trans
        ((hF.add hF').trans (.of_forall fun ω => by
          simp only [v957874, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]; ring)),
        by rw [d.C.w246466, e, e']⟩)
      (fun β c => ⟨(c : ℝ) • f β, (Lp.coeFn_smul _ _).trans (((h β).1.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [v957874, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.w308769, (h β).1.2.1]; simp⟩)
      (fun β c => ⟨(c : ℝ) • g β, (Lp.coeFn_smul _ _).trans (((h β).2.1.const_smul _).trans
        (.of_forall fun ω => by
          rw [v957874, Finset.sum_eq_single β (fun x _ ne => by simp [Pi.single_eq_of_ne ne]) (by simp)]
          simp)), by rw [d.C.w308769, (h β).2.2.1]⟩) s t
  rw [← e, d.C.w871590 F (w261979 s t) hF c]
include d in
private theorem w310894 (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    w616670 ζ j E (z + Pi.single β c) s t = w616670 ζ j E z s t := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  simp only [w813579]
  convert hz.w381272 (w436391 z E) (w304597 n j s t) (β, false) (β, true) 1 c (by simp) isUnit_one
    (d.w303764 z)
    (fun m => by
      unfold w075803.w499190
      exact Finset.sum_le_sum fun i _ => by simp only [w304597]; split_ifs <;> simp_all) using 2
  funext ⟨β', b⟩ ω
  rcases eq_or_ne β' β with rfl | ne
  · cases b <;> simp [w436391] <;> ring
  · cases b <;> simp [w436391, ne]
include d in
theorem v062926 (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : w616670 ζ j E z s t = w616670 ζ j E 0 s t := by
  have key : ∀ T : Finset σ, w616670 ζ j E (∑ β ∈ T, Pi.single β (z β)) s t = w616670 ζ j E 0 s t := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | insert β T hβ ih => rw [Finset.sum_insert hβ, add_comm, d.w310894 _ β _ (h β), ih]
  simpa [Finset.univ_sum_single] using key Finset.univ
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, w553964 (g S) = w553964 S) ∧
    ∀ s t c, g ((w616670 ζ j E 0 s t).step c) = (w616670 ζ j E z s t).step c := by
  obtain ⟨_, _, hz⟩ := d.ex.zeta
  have u0 := d.w303764 0
  have w986091 := d.w303764 z
  obtain ⟨g, hg⟩ := conj' u0.1 w986091.1 fun c => (u0.2 c).trans (w986091.2 c).symm
  let b : w322504.w696799 (w354531 v642603) W.M := ⟨W.act, W.w610832⟩
  refine ⟨(w886527 b g).1, (w886527 b g).2, fun s t c => ?_⟩
  change (g • w616670 ζ j E 0 s t).step c = _
  have e : (fun α => w205776 g (w436391 0 E α)) = w436391 z E :=
    funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  rw [w813579, w813579, hz.w163620 _ _ g u0, e]
end w704127

end w357961.w560388.w779380
