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
def w616670 (ζ : w075803.w745122 W n) (j : σ → ℕ) (E : σ × Bool → w131897 → ZMod (p ^ n)) (z : σ → ℤ) (s t : σ → ℝ≥0) : W.M.F :=
  ζ (w436391 z E) (w304597 n j s t)
private theorem w813579 (z : σ → ℤ) (s t : σ → ℝ≥0) : w616670 ζ j E z s t = ζ (w436391 z E) (w304597 n j s t) := rfl

structure w704127 (ζ : w075803.w745122 W n) (κ : ℝ) (j : σ → ℕ) (E : σ × Bool → w131897 → ZMod (p ^ n)) where
  ex : v307400 ζ κ
  lt : ∀ β, j β < n
  w405995 : w369767 fun ω α => E α ω
  b : v741353 ζ κ j E

theorem w706320 {m : ℕ} {Ω : w322504.{0} (w702044 p)} (X : w248723 m Ω κ) : w560912.w880964 (X.ζ (v642264 (v663444 1) (m + 1))) (X.ζ (hyp 1 1)) :=
  w103036 (p := p) (v663444 1) ▸ (X.w727006.tow199202.w143768 1).w224517 1

section w209440
variable {m : ℕ}
private theorem w314035 (v : w617383 p m) : w480725 (.span _ {v} : w943200 p m) := .inl (Submodule.fg_span_singleton v)
private theorem w693266 (l : ℕ) : w480725 (hyp 1 l : w943200 p m) := .inr (w995239 1 l)
private theorem w038213 {l l' : ℕ} (ne : l ≠ l') : v663444 l ∈ (hyp 1 l' : w943200 p m) :=
  Submodule.subset_span ⟨l, ne, rfl⟩
private theorem w548733 (w : ZMod (p ^ (m + 1))) :
    IsCompl (.span _ {v663444 0 + w • v663444 1} : w943200 p m) (hyp 1 0) := by
  obtain ⟨g, zero, off, -⟩ := w849368 (1 : w234091 p m) w
  have w118672 : hyp g 0 = hyp 1 0 := congrArg (Submodule.span _) (Set.image_congr off)
  have := w546812 g 0
  rwa [zero, w118672] at this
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
  rw [← w103036]
  exact congrArg (w169362 (d.b.w553964 β)) ((d.b.X β).w744189 w)
private theorem w695135 (β : σ) : (d.v663616 β 0).up = d.Z β (.span _ {v663444 0}) := by
  rw [w150964, zero_smul, add_zero]
private theorem w434737 (β : σ) (w : ZMod (p ^ (j β + 1))) : (d.v663616 β w).w807418 = d.Z β (hyp 1 0) := rfl
private theorem w465397 (β : σ) : (d.v598741 β).up = d.Z β (.span _ {v663444 1}) := by
  rw [← w103036]
  rfl
private theorem w525890 (β : σ) : (d.v598741 β).w807418 = d.Z β (hyp 1 1) := rfl

private theorem w137987 {β : σ} {A A' N : w943200 p (j β)} (o : w560912.w880964 ((d.b.X β).ζ A) ((d.b.X β).ζ A'))
    (h : w560912.w746031 ((d.b.X β).ζ A) ((d.b.X β).ζ A') ((d.b.X β).ζ N)) :
    w560912.w746031 (d.Z β A) (d.Z β A') (d.Z β N) := by
  refine ((w322504.w253856 _ _ o).w584887 _).2 ?_
  rw [w322504.w948989, w322504.w948989]
  exact (o.w584887 _).1 h

private theorem w517619 {β β' : σ} (ne : β ≠ β') {A A' : w943200 p (j β)} {N : w943200 p (j β')} (hA : w480725 A)
    (hA' : w480725 A') (hN : w480725 N) (o : w560912.w880964 (d.Z β A) (d.Z β A')) :
    w560912.w746031 (d.Z β A) (d.Z β A') (d.Z β' N) := by
  refine (o.w584887 _).2 ?_
  rw [d.b.w775305 β' β N A ne.symm hN hA, d.b.w775305 β' β N A' ne.symm hN hA', add_zero]

private theorem w220507 {β β' : σ} (ne : β ≠ β') (w : ZMod (p ^ (j β + 1))) {N : w943200 p (j β')} (hN : w480725 N) :
    (d.v663616 β w).w746031 (d.Z β' N) := by
  have o := (d.v663616 β w).w224517
  rw [w816164.w746031, w150964, w434737] at *
  exact d.w517619 ne (w314035 _) (w693266 0) hN o

private theorem w220565 (β : σ) (w : ZMod (p ^ (j β + 1))) {N : w943200 p (j β)} (hN : w480725 N)
    (e : N ≤ hyp 1 0 ∨ v663444 0 + w • v663444 1 ∈ N) : (d.v663616 β w).w746031 (d.Z β N) := by
  have w727006 := (d.b.X β).w727006.tow199202
  have fg := Submodule.fg_span_singleton (R := ZMod (p ^ (j β + 1))) (v663444 0 + w • v663444 1 : w617383 p (j β))
  rw [w816164.w746031, w150964, w434737]
  refine d.w137987 (w727006.w224517 (.inl fg) (w693266 0) (w548733 w)) ?_
  rcases e with e | e
  · exact w727006.w943628 fg (w995239 1 0) (w548733 w) hN (.inr e)
  · exact w727006.w071880 fg (w995239 1 0) (w548733 w) hN
      (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 e))

private theorem v473848 : w560912.w469112 (fun α : σ × Bool => d.Z α.1 (.span _ {v663444 α.2.toNat}))
    fun α => d.Z α.1 (hyp 1 α.2.toNat) := by
  have frame := fun β => (d.b.X β).w727006.tow199202.w143768 1
  have w224517 := fun α : σ × Bool => w322504.w253856 _ (d.b.w553964 α.1 Unit) ((frame α.1).w224517 α.2.toNat)
  refine ⟨w224517, fun ⟨β, b⟩ ⟨β', b'⟩ => ?_⟩
  rcases eq_or_ne β β' with rfl | ne
  · exact ((frame β).w990904 b.toNat b'.toNat).imp (d.w137987 ((frame β).w224517 _)) (d.w137987 ((frame β).w224517 _))
  · exact ⟨d.w517619 ne (w314035 _) (w693266 _) (w314035 _) (w224517 (β, b)),
      d.w517619 ne (w314035 _) (w693266 _) (w693266 _) (w224517 (β, b))⟩

theorem w957648 : ∃ C, d.w195637 C := by
  obtain ⟨C, coord, w990904⟩ := d.v473848.w957648
  let π : (σ × Bool → ℝ) → v080436 σ := fun x β => (x (β, false), x (β, true))
  have w766448 : Measurable π := by fun_prop
  refine ⟨C.v663963 π w766448, fun β a => ?_, fun β a => (coord (β, false) a).2, fun β a => ?_,
    fun β a => (coord (β, true) a).2, fun S hS E hE => w990904 S (fun ⟨β, b⟩ => ?_) _ (w766448 hE)⟩
  · exact d.w695135 β ▸ (coord (β, false) a).1
  · exact d.w465397 β ▸ (coord (β, true) a).1
  · have w403448 := hS β
    rw [w816164.w911999, w816164.w911999, w695135, w465397] at w403448
    cases b
    exacts [w403448.1, w403448.2]
def C : w420018 (v080436 σ) (W.M.Sub Unit) := d.w957648.choose
theorem w697426 : d.w195637 d.C := d.w957648.choose_spec

include d in
theorem w303764 (z : σ → ℤ) : w369767 fun ω α => w436391 z E α ω := by
  let w381272 : (σ → ℤ) → (σ × Bool → ZMod (p ^ n)) → σ × Bool → ZMod (p ^ n) := fun z x α =>
    if α.2 then x α else x α + z α.1 * x (α.1, true)
  have inv : ∀ z z' x, z + z' = 0 → w381272 z (w381272 z' x) = x := fun z z' x e => funext fun ⟨β, b⟩ => by
    have : (z β : ZMod (p ^ n)) + z' β = 0 := by rw [← Int.cast_add, ← Pi.add_apply, e, Pi.zero_apply, Int.cast_zero]
    cases b
    · simp only [w381272, Bool.false_eq_true, ite_false, ite_true]
      linear_combination x (β, true) * this
    · simp [w381272]
  let e : (σ × Bool → ZMod (p ^ n)) ≃ (σ × Bool → ZMod (p ^ n)) :=
    ⟨w381272 z, w381272 (-z), fun x => inv _ _ x (neg_add_cancel z), fun x => inv _ _ x (add_neg_cancel z)⟩
  convert d.w405995.comp (w546029 e) using 1
  ext ω ⟨β, b⟩
  cases b <;> simp [w436391, e, w381272]

private theorem w600712 (z : σ → ℤ) (β : σ) (b : Bool) {s t : σ → ℝ≥0}
    (e : ∀ α : σ × Bool, (if α.2 then t α.1 else s α.1) = if α = (β, b) then 1 else 0) :
    w616670 ζ j E z s t = ζ (fun _ : Unit => w436391 z E (β, b)) (Pi.single ((), ⟨j β, d.lt β⟩) 1) := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  let i : Unit ↪ σ × Bool := ⟨fun _ => (β, b), fun _ _ _ => rfl⟩
  rw [w813579, zeta.sub _ i _ (d.w303764 z) fun q hq => ?_]
  · refine congrArg _ (funext fun ⟨⟨⟩, k⟩ => ?_)
    change w304597 n j s t ((β, b), k) = _
    rw [w304597, e, ite_eq_left rfl]
    simp only [Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, true_and]
  · have ne : q.1 ≠ (β, b) := fun h => hq ⟨(), h.symm⟩
    simp only [w304597, e, ite_eq_right ne, ite_self]

theorem w622778 (z : σ → ℤ) (β : σ) : w616670 ζ j E z (Pi.single β 1) 0 = (d.v663616 β (z β)).up := by
  have line := d.b.w166783 β (z β) ⟨j β, d.lt β⟩ le_rfl
  rw [w659106 (d.lt β), map_intCast, w103036] at line
  rw [d.w600712 z β false fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply], w150964]
  exact line.symm
theorem w544277 (z : σ → ℤ) (β : σ) : w616670 ζ j E z 0 (Pi.single β 1) = (d.v598741 β).up := by
  rw [d.w600712 z β true fun ⟨β', b⟩ => by cases b <;> simp [Pi.single_apply]]
  exact (d.b.w919275 β ⟨j β, d.lt β⟩ le_rfl).symm
include d in
theorem w657668 (z : σ → ℤ) (s t s' t' : σ → ℝ≥0) :
    w616670 ζ j E z (s + s') (t + t') = w616670 ζ j E z s t ⊞₂ w616670 ζ j E z s' t' := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [w813579, w813579, w813579, ← zeta.add _ _ _ (d.w303764 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [w304597, Pi.add_apply]
  split_ifs <;> simp
include d in
private theorem w012684 (z : σ → ℤ) (c : ℝ≥0) (s t : σ → ℝ≥0) :
    w616670 ζ j E z (c • s) (c • t) = c • w616670 ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [w813579, w813579, ← zeta.smul _ _ _ (d.w303764 z)]
  refine congrArg _ (funext fun q => ?_)
  simp only [w304597, Pi.smul_apply]
  split_ifs <;> simp

private theorem w414950 (z : σ → ℤ) {P : (σ → ℝ≥0) → (σ → ℝ≥0) → W.M.F → Prop} (zero : P 0 0 0)
    (add : ∀ s t y s' t' y', P s t y → P s' t' y' → P (s + s') (t + t') (y ⊞₂ y'))
    (left : ∀ β c, P (Pi.single β c) 0 (c • (d.v663616 β (z β)).up))
    (right : ∀ β c, P 0 (Pi.single β c) (c • (d.v598741 β).up)) (s t : σ → ℝ≥0) : P s t (w616670 ζ j E z s t) := by
  have origin : w616670 ζ j E z 0 0 = 0 := by simpa using d.w012684 z 0 0 0
  have sum : ∀ s t s' t', P s t (w616670 ζ j E z s t) → P s' t' (w616670 ζ j E z s' t') →
      P (s + s') (t + t') (w616670 ζ j E z (s + s') (t + t')) := fun s t s' t' h h' =>
    d.w657668 z s t s' t' ▸ add _ _ _ _ _ _ h h'
  have left' : P s 0 (w616670 ζ j E z s 0) := by
    induction s using Pi.single_induction with
    | zero => rwa [origin]
    | add s s' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := left β c
      rwa [← d.w622778 z β, ← d.w012684, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  have right' : P 0 t (w616670 ζ j E z 0 t) := by
    induction t using Pi.single_induction with
    | zero => rwa [origin]
    | add t t' h h' => simpa only [add_zero] using sum _ _ _ _ h h'
    | single β c =>
      have := right β c
      rwa [← d.w544277 z β, ← d.w012684, _root_.smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
  simpa only [add_zero, zero_add] using sum _ _ _ _ left' right'

theorem w043260 (β : σ) (w : ZMod (p ^ (j β + 1))) (z : σ → ℤ) {s t : σ → ℝ≥0} (hs : s β = 0) :
    (d.v663616 β w).w746031 (w616670 ζ j E z s t) := by
  have o := (d.v663616 β w).w224517
  refine d.w414950 z (P := fun s _ y => s β = 0 → (d.v663616 β w).w746031 y) (fun _ => o.w906249 0)
    (fun s _ _ s' _ _ h h' e => ?_) (fun β' c e => ?_) (fun β' c _ => o.w426290 ?_ c) s t hs
  · obtain ⟨e₁, e₂⟩ := add_eq_zero.1 e
    exact o.w867545 (h e₁) (h' e₂)
  · rcases eq_or_ne β β' with rfl | ne
    · obtain rfl : c = 0 := by simpa using e
      rw [w903466.v720974]
      exact o.w906249 0
    · exact o.w426290 (d.w150964 β' _ ▸ d.w220507 ne w (w314035 _)) c
  · rw [w465397]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.w220565 β w (w314035 _)
        (.inl ((Submodule.span_singleton_le_iff_mem _ _).2 (w038213 one_ne_zero)))
    · exact d.w220507 ne w (w314035 _)
theorem w928108 {β β' : σ} (h : β ≠ β') (w w') :
    (d.v663616 β w).w746031 (d.v663616 β' w').up ∧ (d.v663616 β w).w746031 (d.v663616 β' w').w807418 :=
  ⟨d.w150964 β' w' ▸ d.w220507 h w (w314035 _), d.w220507 h w (w693266 0)⟩

private theorem w772661 : ∃ f g : σ → Lp ℝ 2 d.C.ν, ∀ β,
    ((f β =ᵐ[d.C.ν] fun ω => (ω β).1) ∧ d.C.w499190 (f β) = (d.v663616 β 0).up ∧ d.C.w499190 (-f β) = (d.v663616 β 0).w807418) ∧
      (g β =ᵐ[d.C.ν] fun ω => (ω β).2) ∧ d.C.w499190 (g β) = (d.v598741 β).up ∧ d.C.w499190 (-g β) = (d.v598741 β).w807418 := by
  choose f hf using fun β => w960171.w918359 d.C (g := fun ω => (ω β).1) (by fun_prop)
    fun a => ⟨d.w697426.w562258 β a, d.w697426.w131698 β a⟩
  choose g hg using fun β => w960171.w918359 d.C (g := fun ω => (ω β).2) (by fun_prop)
    fun a => ⟨d.w697426.w361322 β a, d.w697426.w740434 β a⟩
  exact ⟨f, g, fun β => ⟨hf β, hg β⟩⟩

private theorem w083266 (β : σ) (a : ℝ) :
    d.C.cell {ω | a ≤ w340883 ω β} = (d.Z β (.span _ {v663444 0} ⊔ .span _ {v663444 1})).step a ∧
      d.C.cell {ω | a ≤ -w340883 ω β} = (d.Z β (hyp 1 0 ⊓ hyp 1 1)).step a := by
  obtain ⟨f, g, h⟩ := d.w772661
  obtain ⟨⟨w160708, w338389, fd⟩, eg, w884060, w113447⟩ := h β
  have w727006 := (d.b.X β).w727006.tow199202
  have w766448 : Measurable fun ω : v080436 σ => w340883 ω β := (measurable_pi_apply β).comp w110173
  have e : ⇑(f β + g β) =ᵐ[d.C.ν] fun ω => w340883 ω β := (Lp.coeFn_add _ _).trans (w160708.add eg)
  have le : (.span _ {v663444 1} : w943200 p (j β)) ≤ hyp 1 0 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (w038213 one_ne_zero)
  have le' : (.span _ {v663444 0} : w943200 p (j β)) ≤ hyp 1 1 :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (w038213 zero_ne_one)
  constructor
  · rw [← d.C.w871590 _ w766448 e, d.C.w246466, w338389, w884060, w695135, w465397, ← w322504.w127528,
      w727006.w161072 (w314035 (v663444 0)) (w314035 _) ((w546812 1 0).disjoint.mono_right le)]
  · rw [← d.C.w871590 _ w766448.fun_neg ((Lp.coeFn_neg _).trans e.neg), neg_add, d.C.w246466, fd, w113447, w434737, w525890,
      ← w322504.w127528, w727006.w480590 (w693266 0) (w693266 1)
        ((w546812 1 0).codisjoint.symm.mono_right le')]

theorem w544667 (β : σ) (w : ZMod (p ^ (j β + 1))) {F : Set (σ → ℝ)} (hF : MeasurableSet F) :
    (d.v663616 β w).w911999 (d.C.cell (w340883 ⁻¹' F)) := by
  have w284285 : ∀ β', w480725 (.span _ {v663444 0} ⊔ .span _ {v663444 1} : w943200 p (j β')) := fun _ => (w314035 _).v479243 (w314035 _)
  have w433116 : ∀ β', w480725 (hyp 1 0 ⊓ hyp 1 1 : w943200 p (j β')) := fun _ => (w693266 0).v467638 (w693266 1)
  refine (d.v663616 β w).w224517.w727204.w480638 d.C w110173 (fun β' a => ?_) (fun β' a => ?_) hF
  · rw [(d.w083266 β' a).1]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.w220565 β w (w284285 β) (.inr (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ w (Submodule.mem_span_singleton_self _)))) a
    · exact d.w220507 ne w (w284285 β') a
  · rw [(d.w083266 β' a).2]
    rcases eq_or_ne β β' with rfl | ne
    · exact d.w220565 β w (w433116 β) (.inl inf_le_left) a
    · exact d.w220507 ne w (w433116 β') a
theorem w855168 (s t : σ → ℝ≥0) (c : ℝ) : (w616670 ζ j E 0 s t).step c = d.C.cell {ω | c ≤ v957874 s t ω} := by
  obtain ⟨f, g, h⟩ := d.w772661
  have level : ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] v957874 s t ∧ d.C.w499190 u = w616670 ζ j E 0 s t := by
    refine d.w414950 0 (P := fun s t y => ∃ u : Lp ℝ 2 d.C.ν, u =ᵐ[d.C.ν] v957874 s t ∧ d.C.w499190 u = y)
      ⟨0, (Lp.coeFn_zero ..).trans (.of_forall fun ω => by simp [v957874]), d.C.w020489⟩ ?_ (fun β c => ?_)
      (fun β c => ?_) s t
    · rintro s t _ s' t' _ ⟨u, w012213, rfl⟩ ⟨u', w411761, rfl⟩
      refine ⟨u + u', ((Lp.coeFn_add _ _).trans (w012213.add w411761)).trans (.of_forall fun ω => ?_), d.C.w246466 u u'⟩
      simp only [v957874, Pi.add_apply, NNReal.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun β _ => by ring
    · refine ⟨(c : ℝ) • f β, ?_, by rw [d.C.w308769, (h β).1.2.1, Pi.zero_apply, Int.cast_zero]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (f β), (h β).1.1] with ω e e'
      simp [e, e', v957874, Pi.single_apply, apply_ite NNReal.toReal]
    · refine ⟨(c : ℝ) • g β, ?_, by rw [d.C.w308769, (h β).2.2.1]⟩
      filter_upwards [Lp.coeFn_smul (c : ℝ) (g β), (h β).2.1] with ω e e'
      simp [e, e', v957874, Pi.single_apply, apply_ite NNReal.toReal]
  obtain ⟨u, w012213, hu⟩ := level
  rw [← hu, d.C.w871590 u (w261979 s t) w012213]

include d in
private theorem w310894 (z : σ → ℤ) (β : σ) (c : ℤ) {s t : σ → ℝ≥0} (h : s β ≤ t β) :
    w616670 ζ j E (z + Pi.single β c) s t = w616670 ζ j E z s t := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  rw [w813579, w813579, ← zeta.w381272 (w436391 z E) _ (β, false) (β, true) 1 c (by simp) isUnit_one (d.w303764 z) fun m => ?_]
  · refine congrArg (ζ · _) (funext fun ⟨β', b⟩ => funext fun ω => ?_)
    cases b
    · rcases eq_or_ne β' β with rfl | ne
      · simp [w436391, add_mul, add_assoc]
      · simp [w436391, ne]
    · simp [w436391]
  · refine Finset.sum_le_sum fun i _ => ?_
    simp only [w304597, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    exacts [h, le_rfl, le_rfl]
include d in
theorem v062926 (z : σ → ℤ) {s t : σ → ℝ≥0} (h : s ≤ t) : w616670 ζ j E z s t = w616670 ζ j E 0 s t := by
  have shift : ∀ z', w616670 ζ j E (z' + z) s t = w616670 ζ j E z' s t := by
    induction z using Pi.single_induction with
    | zero => simp
    | add z₁ z₂ h₁ h₂ => exact fun z' => by rw [← add_assoc, h₂, h₁]
    | single β c => exact fun z' => d.w310894 z' β c (h β)
  simpa using shift 0
include d in
theorem move (z : σ → ℤ) : ∃ g : W.M.Sub Unit ≃o W.M.Sub Unit, (∀ S, w553964 (g S) = w553964 S) ∧
    ∀ s t c, g ((w616670 ζ j E 0 s t).step c) = (w616670 ζ j E z s t).step c := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  obtain ⟨g, hg⟩ := conj' (d.w303764 0).1 (d.w303764 z).1 (w063112.w664926 (d.w303764 0) (d.w303764 z))
  have frame : (fun α => w205776 g (w436391 0 E α)) = w436391 z E := funext fun α => funext fun ω => congrFun (congrFun hg ω) α
  refine ⟨(w886527 ⟨W.act, W.w610832⟩ g).1, W.w610832 g Unit, fun s t c => ?_⟩
  rw [w813579, w813579, ← frame, ← zeta.w163620 _ _ g (d.w303764 0)]
  rfl
end w704127

end w357961.w560388.w779380
