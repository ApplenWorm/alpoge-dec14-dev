module
public import P.M93831
public import P.M68732
import P.M70864
import P.M47067
import P.M57371

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w636875

open w883580 w357961 w357961.w080701 w903466 w920300

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' w856897 : σ → ℕ)

abbrev v476208 : Type := ∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q k.1.1) × ZMod (w856897 k.1.1)

abbrev w441683 : Type :=
  (∀ k : {k : σ × Fin N // k.1 ∈ ch}, ZMod (q' k.1.1)) × (∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (q k.1.1))

def v482624 (p : v476208 N ch q w856897 × w441683 N ch q q') : ∀ k : σ × Fin N, ZMod (q k.1) := fun k =>
  if h : k.1 ∈ ch then
    (p.1 ⟨k, h⟩).1 + (((p.1 ⟨k, h⟩).2.val : ℕ) : ZMod (q k.1)) + ((w856897 k.1 * (p.2.1 ⟨k, h⟩).val : ℕ) : ZMod (q k.1))
  else p.2.2 ⟨k, h⟩

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (w856897 α)]

abbrev w153885 : Type := ∀ k : {k : σ × Fin N // k.1 ∉ ch}, ZMod (w856897 k.1.1) × ZMod (q' k.1.1)

def w227219 (x : (v476208 N ch q w856897 × w441683 N ch q q') × w153885 N ch q' w856897) :
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) := fun k =>
  if h : k.1 ∈ ch then ((x.1.1 ⟨k, h⟩).1, (x.1.1 ⟨k, h⟩).2, x.1.2.1 ⟨k, h⟩)
  else (x.1.2.2 ⟨k, h⟩, (x.2 ⟨k, h⟩).1, (x.2 ⟨k, h⟩).2)

def w761162 : (v476208 N ch q w856897 × w441683 N ch q q') × w153885 N ch q' w856897 ≃
    ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) where
  toFun := w227219 N ch q q' w856897
  invFun v := ((fun k => ((v k.1).1, (v k.1).2.1), (fun k => (v k.1).2.2, fun k => (v k.1).1)),
    fun k => ((v k.1).2.1, (v k.1).2.2))
  left_inv x := by
    obtain ⟨⟨c, z₁, z₂⟩, f⟩ := x
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_ <;> funext k <;> simp [w227219, k.2]
  right_inv v := by
    funext k
    by_cases h : k.1 ∈ ch <;> simp [w227219, h]

def pre {w : w178017} (y : w889322 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) (C : w131897 → v476208 N ch q w856897)
    (Z : w131897 → w441683 N ch q q') : w.A.M.F :=
  y.Y (fun o => v482624 N ch q q' w856897 (C o, Z o)) ⊞₂ ρ • w851296 w.A.tow058570 C

theorem w612520 (w : w178017) (C : w131897 → v476208 N ch q w856897) (Z : w131897 → w441683 N ch q q') (h : w369767 (v908891 C Z)) :
    ∃ (X₁ : ∀ k : σ × Fin N, w131897 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, w131897 → ZMod (w856897 k.1))
      (X' : ∀ k : σ × Fin N, w131897 → ZMod (q' k.1)),
      w369767 (fun ω k => (X₁ k ω, E k ω, X' k ω)) ∧
      (∀ k ω, v482624 N ch q q' w856897 (C ω, Z ω) k = w606825 ch X₁ E X' k ω) ∧
      w851296 w.A.tow058570 C = w.w091211 ch X₁ E ∧
      (∀ k (hk : k.1 ∈ ch) ω, X₁ k ω = (C ω ⟨k, hk⟩).1 ∧ E k ω = (C ω ⟨k, hk⟩).2 ∧ X' k ω = (Z ω).1 ⟨k, hk⟩) ∧
      ∀ k (hk : k.1 ∉ ch) ω, X₁ k ω = (Z ω).2 ⟨k, hk⟩ := by
  haveI : Nonempty (w153885 N ch q' w856897) := ⟨fun _ => (0, 0)⟩
  obtain ⟨F, hF, hind⟩ := w357961.w080701.w264918 (w153885 N ch q' w856897) h.1
  have hT : w369767 fun ω => w227219 N ch q q' w856897 ((C ω, Z ω), F ω) :=
    w063112.w523873 (w250976.2 ⟨h, hF, hind.symm⟩) (w761162 N ch q q' w856897)
  set T : ∀ k : σ × Fin N, w131897 → ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) :=
    fun k ω => w227219 N ch q q' w856897 ((C ω, Z ω), F ω) k with w954161
  have w418712 : w380137 T := (w834876.1 hT).2
  let g : ∀ k : σ × Fin N, ZMod (q k.1) × ZMod (w856897 k.1) × ZMod (q' k.1) → ZMod (q k.1) × ZMod (w856897 k.1) :=
    fun k x => if k.1 ∈ ch then (x.1, x.2.1) else (0, 0)
  have hV : w380137 fun k => g k ∘ T k := w883580.w908958 w418712 g
  have hL : ∀ k, Loc (g k ∘ T k) := hV.1
  refine ⟨fun k ω => (T k ω).1, fun k ω => (T k ω).2.1, fun k ω => (T k ω).2.2, hT, ?_, ?_, ?_, ?_⟩
  · intro k ω
    by_cases hk : k.1 ∈ ch <;> simp [v482624, w606825, T, w227219, hk]
  · obtain ⟨𝒦, w209780, hmem, -⟩ := w525773 (W := w.A.tow058570) hV
      (x := fun k => w851296 w.A.tow058570 (g k ∘ T k)) fun k => ⟨w386961 (hL k), w866599 (hL k)⟩
    have w286148 : ∀ k, k.1 ∈ ch → v908891 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1) = g k ∘ T k :=
      fun k hk => funext fun ω => by simp [g, hk]
    have w990265 : (fun k : σ × Fin N =>
        if k.1 ∈ ch then w851296 w.A.tow058570 (v908891 (fun ω => (T k ω).1) (fun ω => (T k ω).2.1)) else 0) =
        fun k => w851296 w.A.tow058570 (g k ∘ T k) := by
      funext k
      by_cases hk : k.1 ∈ ch
      · rw [if_pos hk, w286148 k hk]
      · rw [if_neg hk]
        have hc : g k ∘ T k = fun _ => ((0 : ZMod (q k.1)), (0 : ZMod (w856897 k.1))) :=
          funext fun ω => by simp [g, hk]
        rw [hc, w246748]
    unfold w178017.w091211
    rw [w206857.w482313 w209780 (fun k : σ × Fin N => k.1 ∈ ch) fun k hk => by rw [w286148 k hk]; exact hmem k,
      w990265, w883580.w950493 w.A hV hL]
    refine w357961.w080701.w715882 ?_ ?_
    · intro ω ω' e
      funext k
      have hk := congrFun e k.1
      simpa [g, T, w227219, k.2] using hk
    · intro ω ω' e
      funext k
      by_cases hk : k.1 ∈ ch
      · simp [g, T, w227219, hk, e]
      · simp [g, hk]
  · intro k hk ω
    simp [T, w227219, hk]
  · intro k hk ω
    simp [T, w227219, hk]

end w920300.w636875
