module

public import P.M37836
public import P.M15148
public import P.M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w202097
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

private theorem w058325 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    v721114 E.w.toExt E.sc.T F.B := by
  obtain ⟨c, hc⟩ := w033484 (L := L) 0
  refine ⟨c, fun E hE F => ?_⟩
  have hu0 := F.X.w536483 0 (Nat.zero_le _)
  have hu1 : w369767 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    w063112.w949131 (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : w369767 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    w063112.w812984 (E' := F.X.U) hu1
  have hu3 := (w834876
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have w966046 : w369767 (F.X.X 0) := by simpa using hu3
  have h := hc E hE (ν := Unit) (μ := Fin 0) F.m (fun _ => E.w740982 F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (fun _ => F.w988617) (fun _ => w966046) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => le_refl _) (fun _ => zero_le_one)
  simpa [w381257, w168529.B] using h.1

theorem small (hH : v690086.w416668 L) : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w168529,
    v721114 E.w.toExt E.sc.T F.B ∧ ∀ j < F.S.r, v721114 E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := w058325 (L := L)
  obtain ⟨c₂, h₂⟩ := w567058.w008119 hH
  exact ⟨max c₁ c₂, fun E hE F =>
    ⟨h₁ E (hE.mono (le_max_left _ _)) F, h₂ E (hE.mono (le_max_right _ _)) F⟩⟩

end w920300.w541013.w262893.w202097

end
