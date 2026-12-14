module
public import P.M58901
public import P.M88676

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w920300.w541013.w134786
open w357961 w357961.w080701 w357961.w080701.w063112 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w266819 {ι : Type} (n746359 w523663 w912468 : ℕ) : Option (Option ι) → ℕ
  | none => n746359
  | some none => w523663
  | some (some _) => w912468

instance w699202 {ι : Type} {n746359 w523663 w912468 : ℕ} [NeZero n746359] [NeZero w523663] [NeZero w912468] :
    ∀ i : Option (Option ι), NeZero (w266819 n746359 w523663 w912468 i)
  | none => ‹_›
  | some none => ‹_›
  | some (some _) => ‹_›

def w270974 {D ι : Type} {n746359 w523663 w912468 : ℕ} (U : w131897 → w778835 D n746359) (Y : w131897 → w778835 D w523663) (T : ι → w131897 → w778835 D w912468) :
    ∀ i : Option (Option ι), w131897 → w778835 D (w266819 n746359 w523663 w912468 i)
  | none => U
  | some none => Y
  | some (some z) => T z

def w451430 (D ι : Type) (n746359 w523663 w912468 : ℕ) :
    (w778835 D n746359 × w778835 D w523663 × (ι → w778835 D w912468)) ≃ ∀ i : Option (Option ι), w778835 D (w266819 n746359 w523663 w912468 i) where
  toFun p i := match i with
    | none => p.1
    | some none => p.2.1
    | some (some z) => p.2.2 z
  invFun c := (c none, c (some none), fun z => c (some (some z)))
  left_inv _ := rfl
  right_inv c := by funext i; rcases i with _ | _ | _ <;> rfl

theorem w695777 {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι] {n746359 w523663 w912468 : ℕ}
    [NeZero n746359] [NeZero w523663] [NeZero w912468] (U : w131897 → w778835 D n746359) (Y : w131897 → w778835 D w523663) (T : ι → w131897 → w778835 D w912468)
    (h : w369767 fun ω => (U ω, Y ω, fun z => T z ω)) : w369767 fun ω i => w270974 U Y T i ω := by
  have h' := w523873 h (w451430 D ι n746359 w523663 w912468)
  convert h' using 2 with ω
  funext i
  rcases i with _ | _ | _ <;> rfl

theorem w033575 {n N : ℕ} [NeZero n] (d : n ∣ N) (y : ZMod n) :
    ZMod.castHom d (ZMod n) ((y.val : ℕ) : ZMod N) = y := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem w709905 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] {w974855 w370372 w123713 : ℕ}
    [NeZero w974855] [NeZero w370372] [NeZero w123713] (X : w131897 → w778835 E.w.D w974855) (Y : w131897 → w778835 E.w.D w370372)
    (H H' : w131897 → w778835 E.w.D w123713) (T : ι → w131897 → w778835 E.w.D w370372)
    (hU : w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    w369767 fun ω => (E.w947723 X Y ω, Y ω, fun z => T z ω) := by
  let e : ((w778835 E.w.D w974855 × w778835 E.w.D w370372 × w778835 E.w.D w123713 × (ι → w778835 E.w.D w370372)) × w778835 E.w.D w123713) ≃
      ((w778835 E.w.D w974855 × w778835 E.w.D w370372 × (ι → w778835 E.w.D w370372)) × (w778835 E.w.D w123713 × w778835 E.w.D w123713)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod w974855), p.1.2.1, p.1.2.2.2),
        (p.1.2.2.1, p.2))
      invFun := fun p => ((fun j => p.1.1 j - (((p.1.2.1 j).val : ℕ) : ZMod w974855), p.1.2.1, p.2.1, p.1.2.2), p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h := w523873 hU e
  exact w812984 (E' := fun ω => (e ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h

theorem w351088 (E : w541013 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (w795422 : r ≤ e)
    (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
    (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e))
    (hU : w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    w369767 fun ω => (E.w947723 X Y ω,
      E.w947723 (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.w947723 X Y) ω, fun z => T z ω) := by
  have : NeZero E.P := ⟨E.p.1.P.prop.ne_zero⟩
  have d : E.P ^ e ∣ E.P ^ e * E.Υ ^ 2 := Dvd.intro _ rfl
  let Y₀ : w131897 → w778835 E.w.D (E.P ^ e) := fun ω j => ZMod.castHom d _ (-(X ω j))
  have key : ∀ (x : ZMod (E.P ^ e * E.Υ ^ 2)) (y : ZMod (E.P ^ e)),
      ZMod.castHom d _ (-x) + ZMod.castHom d _ (x + ((y.val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))) = y := by
    intro x y
    rw [map_add, map_neg, w033575 d]
    abel
  let e₂ : ((w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → w778835 E.w.D (E.P ^ e))) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) ≃
      ((w778835 E.w.D (E.P ^ e * E.Υ ^ 2) × w778835 E.w.D (E.P ^ e) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
        (ι → w778835 E.w.D (E.P ^ e))) × w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) :=
    { toFun := fun p => ((fun j => p.1.1 j + (((p.1.2.1 j).val : ℕ) : ZMod _),
          fun j => ZMod.castHom d _ (-(p.1.1 j)), p.2, p.1.2.2.2), p.1.2.2.1)
      invFun := fun p =>
        ((fun j => p.1.1 j - (((p.1.2.1 j + ZMod.castHom d _ (p.1.1 j)).val : ℕ) : ZMod _),
          fun j => p.1.2.1 j + ZMod.castHom d _ (p.1.1 j), p.2, p.1.2.2.2), p.1.2.2.1)
      left_inv := fun p => by
        obtain ⟨⟨x, y, h, t⟩, h'⟩ := p
        simp only [key, add_sub_cancel_right]
      right_inv := fun p => by
        obtain ⟨⟨u, w, h, t⟩, h'⟩ := p
        have hw : (fun j => ZMod.castHom d _ (-(u j - (((w j + ZMod.castHom d _ (u j)).val : ℕ) : ZMod _)))) = w := by
          funext j
          rw [neg_sub, map_sub, w033575 d]
          abel
        simp only [sub_add_cancel, hw] }
  have h₁ := w523873 hU e₂
  have h₂ : w369767 fun ω => (E.w947723 X Y ω, Y₀ ω, H' ω, fun z => T z ω) :=
    w812984 (E' := fun ω => (e₂ ((X ω, Y ω, H ω, fun z => T z ω), H' ω)).2) h₁
  have h₃ := w643995.w712482 E r e (E.w947723 X Y) Y₀ H' T w795422 h₂
  have hr : E.w302592 r Y₀ H' (E.P ^ e * E.Υ ^ 4) = E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4) := by
    have w726233 : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ w795422
    have hres : E.v163401 r Y₀ = E.v163401 r (fun ω j => -X ω j) := by
      have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
      funext o j
      rw [w516373 E r w726233, w516373 E r (w726233.trans d)]
      simp only [Y₀]
      rw [← RingHom.comp_apply, ZMod.castHom_comp]
    funext ω j
    show (((E.v163401 r Y₀ ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
      (((E.v163401 r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
    rw [hres]
  rw [hr] at h₃
  exact h₃

end w920300.w541013.w134786

end
