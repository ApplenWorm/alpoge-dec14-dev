module
public import P.M41197
public import P.M00513

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

variable {w : w883580.w178017}

abbrev w049437 (G : Type) (κ m : ℕ) : Type := (G × Fin κ) × Fin (m + 1)

def w690536 {G : Type} {κ m : ℕ} (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) {q : w049437 G κ m → ℕ}
    (Z : ∀ α, ZMod (q α)) (γ : G → w799124 𝓔 N) : ∀ α, ZMod (q α) :=
  v173046.w177996 Z fun α => w877402 𝓔 N (γ α.1.1) (α.1.2, α.2)

def w715442 (g : w566519) {κ m : ℕ} (i₀ kl w202795 : ℕ) (α : w536022 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795),
    (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) *
      (g.w158275 i).indicator 1 μ

def w218967 (ρ : v617641 → ℝ≥0) : ℝ≥0 := ∑ i : Fin 3, w364621 (w071925 i) * ρ (w071925 i)


section w400208

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def w770687 (q q' : σ → ℕ) : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ≃ ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) where
  toFun V := (fun α => V.1 α - ((V.2 α).val : ZMod (q α)), V.2)
  invFun V := (fun α => V.1 α + ((V.2 α).val : ZMod (q α)), V.2)
  left_inv V := Prod.ext (funext fun α => sub_add_cancel _ _) rfl
  right_inv V := Prod.ext (funext fun α => add_sub_cancel_right _ _) rfl

def w995514 (lam c : ℝ≥0) (y₁ : w889322 w (∀ α, ZMod (q α))) (y₂ : w889322 w (∀ α, ZMod (q' α))) :
    w889322 w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  v477383.w062687 lam Prod.snd
    (v477383.add (v477383.v663963 (w770687 q q') (v477383.w546029 _) (v477383.v663963 Prod.fst v477383.w668252 y₁))
      (v477383.v663963 Prod.snd v477383.w650351 (w889322.smul c y₂)))

end w400208

section Degrees

variable {κ m k : ℕ}

def w269484 (k : ℕ) (D : w536022 κ k → ℤ) : w536022 κ m → ℤ :=
  fun α => if h : (α.2 : ℕ) ≤ k then D (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩) else 0

def w897904 (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) (w563352 : Finset (w536022 κ k → ℤ)) (w990750 : ℕ) (x : w799124 𝓔 N)
    (γ : w799124 w563352 w990750) : w799124 𝓔 N :=
  (x.1, fun α => x.2 α + (w269484 k (w877402 w563352 w990750 γ) α : ZMod N))

def w275601 (𝓔 : Finset (w536022 κ m → ℤ)) (N : ℕ) {N₁ : ℕ} (x : w799124 𝓔 N) (D : w536022 κ k → ZMod N₁) : w799124 𝓔 N :=
  (x.1, fun α => x.2 α + (w269484 k (fun β => ((D β).val : ℤ)) α : ZMod N))

def w945523 (m k : ℕ) : v617641 → ℝ≥0
  | none => 0
  | some _ => ((m - k : ℕ) : ℝ≥0)

end Degrees

end w920300.v193216
