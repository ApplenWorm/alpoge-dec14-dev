module

public import P.M30786
public import P.M20111
public import P.M85227
public import P.M53727

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w773256
open v746865

variable {A : v746865}

abbrev v791575 (a : v463352 A) : v463352 A →₀ ℤ := Finsupp.single a 1

inductive w916145 (A : v746865) : (v463352 A →₀ ℤ) → ℝ → Prop
  | neg (t : v463352 A) : w916145 A (-v791575 t) 0
  | step {U : A.M.Sub Unit} (hU : U ∈ A.v160903) :
      w916145 A (v791575 (v500975 U (w819018 hU))) (-Real.binEntropy (w322504.w553964 U))
  | add (a b : v463352 A) : w916145 A (v791575 (a + b) - (v791575 a + v791575 b)) 0
  | sub (a b : v463352 A) : w916145 A (v791575 a + v791575 b - v791575 (a + b)) 0
  | w373349 {ι κ : Type} [Fintype ι] [Fintype κ] {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
      {S : A.M.Sub ι} (h : A.v968609 S) :
      w916145 A (v791575 (v500975 (w373349 g S) (w807091 _ h)) - v791575 (v500975 S h))
        (A.v918804 g S - w322504.w553964 S * Real.log (v232916 g) - w522081 g)
  | cut {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)} (h : A.v968609 S) :
      w916145 A
        (v791575 (v500975 (flat S) (w258868 _ h)) + v791575 (v500975 (w771921 S) (w807091 _ h))
          - v791575 (v500975 S h))
        (A.v918804 (w179921 ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2)

theorem w130106 (g : w354531 v642603) {U : A.M.Sub Unit} (hU : U ∈ A.v160903) :
    (A.act.hom g).app Unit U ∈ A.v160903 := by
  obtain ⟨x, a, hx, rfl⟩ := hU
  exact ⟨_, a, hx.move g.2, A.w844495 g x a hx⟩

def move (g : w354531 v642603) : (v463352 A →₀ ℤ) →+ (v463352 A →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (g • ·)

theorem w985580 (g : w354531 v642603) (a : v463352 A) : move g (v791575 a) = v791575 (g • a) :=
  Finsupp.mapDomain_single

theorem w916145.move (g : w354531 v642603) {c : v463352 A →₀ ℤ} {γ : ℝ} (h : w916145 A c γ) :
    w916145 A (move g c) γ := by
  cases h with
  | neg t => simpa only [map_neg, w985580] using w916145.neg (g • t)
  | step hU =>
    simpa only [w985580, w731743, w058570.w610832] using w916145.step (w130106 g hU)
  | add a b => simpa only [map_sub, map_add, w985580, v463352.v503104] using w916145.add (g • a) _
  | sub a b => simpa only [map_sub, map_add, w985580, v463352.v503104] using w916145.sub (g • a) _
  | w373349 hg h =>
    simpa only [map_sub, w985580, w731743, v747052.Hom.w169061, w628050, w058570.w610832]
      using w916145.w373349 hg (w450670 g h)
  | cut h =>
    simpa only [map_sub, map_add, w985580, w731743, v747052.Hom.w169061, v747052.Hom.w884161, w628050]
      using w916145.cut (w450670 g h)

def w230929 (A : v746865) : Type 1 := {r : (v463352 A →₀ ℤ) × ℝ // w916145 A r.1 r.2}

instance : SMul (w354531 v642603) (w230929 A) := ⟨fun g r => ⟨(move g r.1.1, r.1.2), r.2.move g⟩⟩

theorem w194015 (c : v463352 A →₀ ℤ) : move 1 c = c := by
  simp [move]

theorem move_mul (g h : w354531 v642603) (c : v463352 A →₀ ℤ) : move (g * h) c = move g (move h c) := by
  simp only [move, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp, mul_smul]
  rfl

instance : MulAction (w354531 v642603) (w230929 A) where
  one_smul _ := Subtype.ext (Prod.ext (w194015 _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (move_mul g h _) rfl)

def tow265480 : (v463352 A →₀ ℤ) →+ w265480 A := (Finsupp.linearCombination ℤ w779923).toAddMonoidHom

theorem w863108 (a : v463352 A) : tow265480 (v791575 a) = w779923 a :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem w916145.w473397 {c : v463352 A →₀ ℤ} {γ : ℝ} (h : w916145 A c γ) : w033497 (tow265480 c) γ := by
  cases h with
  | neg t => simpa only [map_neg, w863108] using w033497.v480196 t
  | step hU => simpa only [w863108] using w033497.w215328 (w153885.v791119 hU)
  | add a b => simpa only [map_sub, map_add, w863108, sub_self] using w033497.v665726 (A := A)
  | sub a b => simpa only [map_sub, map_add, w863108, sub_self] using w033497.v665726 (A := A)
  | w373349 hg h => simpa only [map_sub, w863108] using w033497.v847465 (v522024.w373349 hg h)
  | cut h => simpa only [map_sub, map_add, w863108] using w033497.v847465 (v522024.v036057 h)

def v716576 (r : w230929 A) : v463352 A →₀ ℤ := r.1.1

theorem w952185 (n n' : w230929 A →₀ ℕ) :
    w694434.v248192 v716576 (n + n') = w694434.v248192 v716576 n + w694434.v248192 v716576 n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem w092956 (r : w230929 A) (k : ℕ) :
    w694434.v248192 v716576 (Finsupp.single r k) = k • v716576 r :=
  Finsupp.sum_single_index (zero_smul _ _)

theorem w492201 (n : w230929 A →₀ ℕ) :
    w033497 (tow265480 (w694434.v248192 v716576 n)) (n.sum fun r k => (k : ℝ) * r.1.2) := by
  induction n using Finsupp.induction_linear with
  | zero => simpa [w694434.v248192] using w033497.v665726 (A := A)
  | add n n' hn hn' =>
    rw [w952185, map_add, Finsupp.sum_add_index' (by simp) fun _ _ _ => by push_cast; ring]
    exact hn.add hn'
  | single r k =>
    rw [w092956, map_nsmul, Finsupp.sum_single_index (by simp)]
    exact r.2.w473397.v246168 k

def w976818 (c : v463352 A →₀ ℤ) : Prop := ∃ n, w694434.v248192 v716576 n = c

theorem w916145.w200279 {c : v463352 A →₀ ℤ} {γ : ℝ} (h : w916145 A c γ) : w976818 c :=
  ⟨Finsupp.single (⟨(c, γ), h⟩ : w230929 A) 1, (w092956 _ 1).trans (one_smul _ _)⟩

theorem w976818.add {c c' : v463352 A →₀ ℤ} (h : w976818 c) (h' : w976818 c') : w976818 (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', w952185 n n'⟩

theorem w567489 (a : v463352 A) : w976818 (v791575 a) := by
  refine v463352.v777704 (fun ι _ S h => ?_) a
  refine w977894 (P := fun ι _ S => ∀ h : A.v968609 S, w976818 (v791575 (v500975 S h)))
    (fun U hU _ => (w916145.step hU).w200279) ?_ ?_ ?_ ?_ h h
  · intro ι κ _ _ S S' hS hS' ih ih' _
    have e := (w916145.add (v500975 S hS) (v500975 S' hS')).w200279.add ((ih hS).add (ih' hS'))
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ e S hS ih h'
    rw [w787047 e hS h']
    exact ih hS
  · intro ι κ _ _ g S hS hg ih _
    have e := (w916145.w373349 hg hS).w200279.add (ih hS)
    rw [sub_add_cancel] at e
    exact e
  · intro ι κ _ _ S hS ih
    have e := (w916145.cut hS).w200279.add (ih hS)
    rw [sub_add_cancel] at e
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · simpa only [add_neg_cancel_right] using
        e.add (w916145.neg (v500975 (w771921 S) (w807091 _ hS))).w200279
    · simpa only [add_neg_cancel_comm] using
        e.add (w916145.neg (v500975 (flat S) (w258868 _ hS))).w200279

theorem w079990 (A : v746865) : ∃ f : v463352 A → ℝ, (∀ (g : w354531 v642603) a, f (g • a) = f a) ∧
    ∃ φ : (v463352 A →₀ ℤ) →+ ℝ, (∀ a, φ (v791575 a) = f a) ∧ ∀ c γ, w916145 A c γ → γ ≤ φ c := by
  obtain ⟨f, hf, hinv⟩ := w694434.w885816 (G := w354531 v642603) w354531.w621416
    (v716576 (A := A)) (fun r => r.1.2)
    (fun g _ _ => Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _) (fun _ _ => rfl)
    (fun n hn => w033497.v700095 (by simpa [hn] using w492201 n))
    w567489 fun b => (w916145.neg b).w200279
  refine ⟨f, hinv, (Finsupp.linearCombination ℤ f).toAddMonoidHom, fun a => by simp, ?_⟩
  intro c γ h
  simpa [Finsupp.linearCombination_apply, zsmul_eq_mul, v716576] using hf (⟨(c, γ), h⟩ : w230929 A)

end w357961.w773256
