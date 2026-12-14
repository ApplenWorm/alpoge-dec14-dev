module
public import P.M14356
public import P.M69196

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w268495.w996023
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section w768349

variable {E : w541013 L}

def w397086 (F : E.w958371) (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance w836788 (F : E.w958371) (i : Option (Fin F.M)) : NeZero (w397086 F i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def w110366 (F : E.w958371) : ∀ i : Option (Fin F.M), w131897 → w778835 E.w.D (w397086 F i)
  | none => F.X
  | some k => F.w220291 k

theorem w618386 (F : E.w958371) :
    w369767 F.X ∧ E.w295295 F.w220291 ∧ (∀ k, w369767 (E.w947723 F.X (F.w220291 k))) ∧ E.w295295 (w110366 F) := by
  have hU := F.w405995
  obtain ⟨hX, hXs, -⟩ := (w357961.w080701.w250976 (E := F.X) (E' := fun ω k => F.w220291 k ω)).1 hU
  refine ⟨hX, hXs, fun k => ?_, ?_⟩
  · let e : (w778835 E.w.D F.q × (Fin F.M → w778835 E.w.D F.q₁)) ≃ (w778835 E.w.D F.q × (Fin F.M → w778835 E.w.D F.q₁)) :=
      { toFun := fun p => (fun j => p.1 j + (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        invFun := fun p => (fun j => p.1 j - (((p.2 k j).val : ℕ) : ZMod F.q), p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := w063112.w523873 hU e
    exact ((w357961.w080701.w250976 (E := E.w947723 F.X (F.w220291 k)) (E' := fun ω k => F.w220291 k ω)).1 h).1
  · let e : (w778835 E.w.D F.q × (Fin F.M → w778835 E.w.D F.q₁)) ≃ (∀ i : Option (Fin F.M), w778835 E.w.D (w397086 F i)) :=
      { toFun := fun p i => Option.rec (motive := fun i => w778835 E.w.D (w397086 F i)) p.1 (fun k => p.2 k) i
        invFun := fun f => (f none, fun k => f (some k))
        left_inv := fun p => rfl
        right_inv := fun f => by funext i; cases i <;> rfl }
    have h := w063112.w523873 hU e
    have w990265 : (fun o i => w110366 F i o) = fun ω => e (F.X ω, fun k => F.w220291 k ω) := by
      funext o i
      cases i <;> rfl
    show w369767 (fun o i => w110366 F i o)
    rw [w990265]
    exact h

end w768349

theorem w642351 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, ∀ j, w225675 (F.w292559 j) = F.v990159 := by
  obtain ⟨w915672, h3⟩ := w920300.w541013.w268495.w893547.w123737 (L := L)
  refine ⟨w915672, fun E hE F j => ?_⟩
  have w604799 : E.w323743 F.m F.c F.q := (h3 E hE F).1 F.c (by simp) F.q (by simp)
  have w050328 : w733139 E.w E.sc E.w229224 E.B F.m F.c := ⟨w604799.1, w604799.2.1, E.g, E.w654594, E.w989337, w604799.2.2.2.1⟩
  obtain ⟨hX, -, w404303, -⟩ := w618386 F
  obtain ⟨g, hg⟩ := w357961.w080701.w369767.conj hX (w404303 j)
  unfold w958371.w292559 w958371.v990159
  rw [← hg, ← (E.ℛ.eqv w050328 w604799.2.2.2.2) g F.X hX]
  have h := w058570.w808764 (A := E.w.W) g (E.ℛ.w293067 F.c F.q F.X) (E.ℛ.w293067 F.c F.q F.X)
  rw [w903466.w206583, w903466.w206583, ← w058570.v050755] at h
  exact (pow_left_inj₀ (w903466.w603083 _) (w903466.w603083 _) two_ne_zero).1 h

end w920300.w541013.w268495.w996023

end
