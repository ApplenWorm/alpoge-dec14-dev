module

public import P.M34069
public import P.M00513
public import P.M60266
public import P.M05341

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.Filter w920300.v173046

open Classical

def w476590 (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : w189047 := fun j k =>
  if j < g k then ((5 * r + (r - (l + j)) - (l + j + 1 - g k) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) else 0

def w684653 (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : w189047 := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r : ℝ≥0)
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

variable (w : w883580.w178017)

def w211475 {σ₀ : Type} (η : ℝ) (m : ℕ) (g : σ₀ → ℤ → ℕ) : Prop :=
  (∀ α k, g α k ≤ m) ∧ ∀ α k, g α k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

structure w908784 (sc : w816080) (h η : ℝ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (g : σ₀ → ℤ → ℕ)
    (q : ℕ) [NeZero q] (D R o ε lo U δ : ℝ) where
  st : v568754 w sc h η (fun α => w189047.w225257 (g α)) (fun _ : σ₀ => q) D R o ε
  abv : w648824.w974681 sc (fun α => (w189047.w225257 (g α)).w321324 h η) st.y lo U δ

variable {w}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def w223430 (σ : Type) (r q : ℕ) :
    (∀ _ : σ × Fin (r + 1), ZMod q) ≃ (∀ _ : Fin (r + 1), ∀ _ : σ, ZMod q) where
  toFun X l a := X (a, l)
  invFun Y α := Y α.2 α.1
  left_inv _ := rfl
  right_inv _ := rfl

def w255945 (r : ℕ) {q : ℕ} [NeZero q] (y : w889322 w (Box fun _ : σ => q)) :
    w889322 w (Box fun _ : σ × Fin (r + 1) => q) :=
  v663963 (w223430 σ r q) (v477383.w546029 _)
    (w889322.v361912 fun l : Fin (r + 1) => w889322.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) y)

def w748150 (r : ℕ) {q : ℕ} [NeZero q] (y : w889322 w (Box fun _ : σ => q)) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0)
    (R : ℕ) : w889322 w (Box fun _ : σ × Fin (r + 1) => q') :=
  w889322.smul (10 * r : ℝ≥0)⁻¹ (w966174 ϖ R fun v => v493246 (fun _ : σ × Fin (r + 1) => q') v 0 (w255945 r y))

def w620148 (a : w189047) (θ : ℝ≥0) : w189047 := fun j k => a j k - θ

def w134067 (a : w189047) (θ : ℝ≥0) : w189047 := fun j k => min (a j k) θ

def w503295 (c : ℝ≥0) (a : w189047) : w189047 := fun j k => c * a j k

variable (w)

structure w682268 (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (a b : σ → w189047) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ w943200 w801927 em : ℝ) where
  y : w889322 w (Box fun _ : σ => q)
  rat : v542217 y R D o
  w847700 : w117493 y ≤ ν
  w305471 : ∃ ζ : ∀ α, w551197 w sc q ((a α).w321324 h η), (∀ α, w648824.w464626 (ζ α)) ∧
    w623087 y (w889322.v361912 fun α => (ζ α).tow889322) (e * Real.sqrt (Fintype.card σ))
  abv : w648824.w974681 sc (fun α => (a α).w321324 h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α, w551197 w sc q₁ ((b α).w321324 h η), (∀ α, w648824.w464626 (ζ₁ α)) →
    Le w961946 y (v477383.add (w889322.w780036 θ) (w889322.smul c (w889322.v361912 fun α => (ζ₁ α).tow889322)))
      (δ₁ * Real.sqrt (Fintype.card σ))
  mod : v974137 y w943200 w801927 em

structure v274379 (c : ℕ) (Θ : ℝ) (sc : w816080) (h η : ℝ) (M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ sc.T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  w370372 : sc.n * Real.log sc.Y ≤ Θ
  hT : Real.log (h * sc.T) ≤ Θ
  w910063 : 0 < η
  w536597 : η ≤ 1 / 10000
  w917391 : 2 ≤ sc.n

def w502544 {σ : Type} {q q₂ q₃ : ℕ} (p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) (d : Box fun _ : σ => q₃) :
    (Box fun _ : σ => q) × (Box fun _ : σ => q₂) :=
  (p.1, w961946 p.2 d)

structure w740721 (sc : w816080) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₂ q₃ : ℕ) [NeZero q]
    [NeZero q₂] [NeZero q₃] (a b : σ → w189047) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ w943200 w801927 em : ℝ) where
  y : w889322 w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))
  rat : v542217 y R D o
  w847700 : w117493 y ≤ ν
  w305471 : ∃ (w872185 : ∀ α, w551197 w sc q ((w134067 (a α) θ).w321324 h η))
      (w791017 : ∀ α, w551197 w sc q₂ ((w620148 (a α) θ).w321324 h η)),
    (∀ α, w648824.w464626 (w872185 α)) ∧ (∀ α, w648824.w464626 (w791017 α)) ∧
    w623087 y (w889322.box (w889322.v361912 fun α => (w872185 α).tow889322) (w889322.v361912 fun α => (w791017 α).tow889322))
      (e * Real.sqrt (Fintype.card σ))
  abv : w648824.w974681 sc (Sum.elim (fun α => (w134067 (a α) θ).w321324 h η) fun α => (w620148 (a α) θ).w321324 h η)
    (v663963 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
      (w080701.w546029 _) y) lo U δ
  upper : ∀ ζ : ∀ α, w551197 w sc q₃ ((b α).w321324 h η), (∀ α, w648824.w464626 (ζ α)) →
    Le w502544 y (w889322.smul c (w889322.v361912 fun α => (ζ α).tow889322)) (δ₁ * Real.sqrt (Fintype.card σ))
  mod : v974137 y w943200 w801927 em

end w920300.v599355
