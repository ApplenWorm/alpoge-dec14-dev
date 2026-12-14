module

public import P.M60266
public import P.M10520
import P.M26091
import P.M68071
import P.M74183
import P.M71103
import P.M91936

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v173046

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {w : w883580.w178017}

section w851305

variable {σ : Type}

def lift {q : σ → ℕ} (Z : ∀ α, ZMod (q α)) : σ → ℤ := fun α => ((Z α).val : ℤ)

def w177996 {q : σ → ℕ} (A : ∀ α, ZMod (q α)) (x : σ → ℤ) : ∀ α, ZMod (q α) :=
  fun α => A α + ((x α : ℤ) : ZMod (q α))

variable {Φ : Type} {r : ℕ}

def w927692 (v : v617641) (x : Φ × Fin (r + 1) → ℤ) : Φ × Fin (r + 1) → ℤ :=
  fun p => v070966 v (fun l => x (p.1, l)) p.2

def w242337 {q : Φ × Fin (r + 1) → ℕ} (i : ℕ) (A : ∀ α, ZMod (q α)) :
    ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, ZMod (q (p.1, p.2.1)) :=
  fun p => A (p.1, p.2.1)

def w818570 (i : ℕ) (x : Φ × Fin (r + 1) → ℤ) : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => x (p.1, p.2.1)

end w851305

section Entry

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def w667609 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α)))
    (X : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) : w.A.M.F :=
  Y.Y (fun o => w177996 (X o).2 (w927692 v (lift (X o).1))) ⊞₂
    (w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2) ⊞₂
      ρ₀ • w851296 w.A.tow058570 fun o => (X o).2)

theorem w798091 (v : v617641) :
    v527728 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w177996 a.2 (w927692 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // w177996 a.2 (w927692 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((w927692 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [w177996]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [w177996] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem w317073 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α))) :
    Eqv (w667609 (q' := q') v ρ₀ Y) := by
  intro g X hX
  have hu : w369767 fun o => w177996 (X o).2 (w927692 v (lift (X o).1)) := hX.comp (w798091 v)
  have hL : ∀ i, Loc fun o => w242337 i (X o).2 := fun i => hX.1.comp fun x => w242337 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hB : g • w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2) =
      w381257 (Finset.range r) (fun i => w851296 w.A.tow058570 fun o => w242337 i (w205776 g X o).2) := by
    rw [w093033]
    exact w660159 fun i _ => w700113 g (hL i)
  simp only [w667609]
  rw [w497732, w497732, hB, smul_comm, w700113 g hL2, Y.eqv g _ hu]
  rfl

theorem w061719 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α)))
    (X : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : w369767 X) :
    (w667609 v ρ₀ Y X).v463997 = 0 := by
  have hu : w369767 fun o => w177996 (X o).2 (w927692 v (lift (X o).1)) := hX.comp (w798091 v)
  have hL : ∀ i, Loc fun o => w242337 i (X o).2 := fun i => hX.1.comp fun x => w242337 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  simp only [w667609]
  rw [w560912.w115079, w560912.w115079, w560912.w064075, Y.mean _ hu, w883580.w586851, (w386961 hL2).v463997,
    Finset.sum_eq_zero fun i _ => (w386961 (hL i)).v463997]
  simp

theorem w079248 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α)))
    (X : w131897 → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : w369767 X) :
    v050344 X (w667609 v ρ₀ Y X) := by
  have hu : w369767 fun o => w177996 (X o).2 (w927692 v (lift (X o).1)) := hX.comp (w798091 v)
  have hL : ∀ i, Loc fun o => w242337 i (X o).2 := fun i => hX.1.comp fun x => w242337 i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have h₁ : v050344 X (Y.Y fun o => w177996 (X o).2 (w927692 v (lift (X o).1))) :=
    (Y.fix _ hu).mono fun ω ω' h => by simp only [h]
  have h₂ : v050344 X (w381257 (Finset.range r) fun i => w851296 w.A.tow058570 fun o => w242337 i (X o).2) := by
    intro g hg
    rw [w093033]
    exact w660159 fun i _ => ((w866599 (hL i)).mono fun ω ω' h => by simp only [h]) g hg
  have h₃ : v050344 X (w851296 w.A.tow058570 fun o => (X o).2) :=
    (w866599 hL2).mono fun ω ω' h => congrArg Prod.snd h
  intro g hg
  simp only [w667609]
  rw [w497732, w497732, smul_comm, h₁ g hg, h₂ g hg, h₃ g hg]

def w822288 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α))) :
    w889322 w ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) where
  Y := w667609 v ρ₀ Y
  eqv := w317073 v ρ₀ Y
  mean := w061719 v ρ₀ Y
  fix := w079248 v ρ₀ Y

variable (q') in
def v493246 (v : v617641) (ρ₀ : ℝ≥0) (Y : w889322 w (∀ α, ZMod (q α))) : w889322 w (∀ α, ZMod (q' α)) :=
  v477383.push (w822288 v ρ₀ Y)

end Entry

section w320991

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def w871600 (v : v617641) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) : w.A.M.F :=
  (v211162 (w := w) m v T).Y X ⊞₂ ρ₀ • w851296 w.A.tow058570 fun o => T (X o)

theorem w775549 (v : v617641) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) :
    Eqv (w871600 (w := w) v ρ₀ T) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [w871600]
  rw [w497732, smul_comm, w700113 g hL, (v211162 (w := w) m v T).eqv g X hX]
  rfl

theorem w828200 (v : v617641) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) (hX : w369767 X) :
    (w871600 (w := w) v ρ₀ T X).v463997 = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  simp only [w871600]
  rw [w560912.w115079, w560912.w064075, (v211162 (w := w) m v T).mean X hX, (w386961 hL).v463997, mul_zero, add_zero]

theorem w819888 (v : v617641) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : w131897 → Γ) (hX : w369767 X) :
    v050344 X (w871600 (w := w) v ρ₀ T X) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h₁ := (v211162 (w := w) m v T).fix X hX
  have h₂ : v050344 X (w851296 w.A.tow058570 fun o => T (X o)) := (w866599 hL).mono fun ω ω' h => congrArg T h
  intro g hg
  simp only [w871600]
  rw [w497732, smul_comm, h₁ g hg, h₂ g hg]

variable (m) in
def w573252 (v : v617641) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (m + 1) → ℤ) : w889322 w Γ where
  Y := w871600 v ρ₀ T
  eqv := w775549 v ρ₀ T
  mean := w828200 v ρ₀ T
  fix := w819888 v ρ₀ T

def w886855 {r : ℕ} (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ) : Γ → Φ × Fin (m + 1) → ℤ :=
  fun γ p => T γ (p.1, Fin.castLE (Nat.succ_le_succ hm) p.2)

end w320991

section w200307

variable {Γ Θ : Type} [Fintype Γ]

theorem w112970 (c : ℝ≥0) (T : Γ → Θ) : Eqv fun X : w131897 → Γ => c • w851296 w.A.tow058570 fun o => T (X o) := by
  intro g X hX
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [smul_comm, w700113 g hL]
  rfl

theorem w801348 (c : ℝ≥0) (T : Γ → Θ) (X : w131897 → Γ) (hX : w369767 X) :
    (c • w851296 w.A.tow058570 fun o => T (X o)).v463997 = 0 := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  rw [w560912.w064075, (w386961 hL).v463997, mul_zero]

theorem w038231 (c : ℝ≥0) (T : Γ → Θ) (X : w131897 → Γ) (hX : w369767 X) :
    v050344 X (c • w851296 w.A.tow058570 fun o => T (X o)) := by
  have hL : Loc fun o => T (X o) := hX.1.comp T
  have h : v050344 X (w851296 w.A.tow058570 fun o => T (X o)) := (w866599 hL).mono fun ω ω' h => congrArg T h
  intro g hg
  rw [smul_comm, h g hg]

def w968287 (c : ℝ≥0) (T : Γ → Θ) : w889322 w Γ where
  Y X := c • w851296 w.A.tow058570 fun o => T (X o)
  eqv := w112970 c T
  mean := w801348 c T
  fix := w038231 c T

end w200307

end w920300.v173046
