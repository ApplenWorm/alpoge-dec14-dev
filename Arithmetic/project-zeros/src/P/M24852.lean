module

public import P.M16707
public import P.M17294

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

def w745815 (x : w142571 w656522) (y : ℝ) : w142571 w656522 := if y ≤ 0 then w142571.v665726 else x.v563462 y

def w338030 (I : Finset w656522) (x : w142571 w656522) : Prop := x.v887503 ∧ x.w892331 I

def w894781 (I : Finset w656522) (x : w142571 w656522) : ℝ := √(w142571.w401833 I x x)

structure w333854 (r : w879198 (w142571 w656522) (w142571 w656522)) : Prop where
  w017790 : r.w633124
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (v257026 w656522)), (∀ k, (b k).c.v887503) → (∀ i, (a i).c.v887503) →
      w663204 g →
    r.N (Tag.map (w142571.move g) ∘ b) (Tag.map (w142571.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset w656522) (x : Bool → w142571 w656522), (∀ j, (x j).v887503) → w142571.w882850 I (x false)
    (x true) →
    w180619 r (fun j => w745815 (x j)) (fun j => w745815 (x j)) fun j j' => w142571.w401833 I (x j) (x j')
  add : ∀ (I I' : Finset w656522) (x x' : w142571 w656522), w338030 I x → w338030 I' x' → Disjoint I I' →
    w180619 r (fun j => w745815 (![x, x', x.add x'] j)) (fun j => w745815 (![x, x', x.add x'] j))
      !![w142571.w401833 I x x, 0, w142571.w401833 I x x;
        0, w142571.w401833 I' x' x', w142571.w401833 I' x' x';
        w142571.w401833 I x x, w142571.w401833 I' x' x', w142571.w401833 I x x + w142571.w401833 I' x' x']

structure w448677 (r₀ : w879198 (w142571 w656522) (w142571 w656522)) (I : Finset w656522) : Type 1 where
  C : Type
  R : Type
  r : w879198 C R
  pc : w142571 w656522 → C
  pr : w142571 w656522 → R
  w592866 : w142571 w656522 → ℝ → C
  sτ : w142571 w656522 → ℝ → R
  w017790 : r.w633124
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522)) (a : ι → Tag (w142571 w656522))
    (m : Matrix κ ι ℚ), (∀ k, w338030 I (b k).c) → (∀ i, w338030 I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, w338030 I x → 0 < w894781 I x →
    w042823 r (pc w142571.v665726) (fun y => pr (w745815 x y)) (w894781 I x) b (w592866 x b)
  target : ∀ x b, w338030 I x → 0 < w894781 I x →
    w266022 r (pr w142571.v665726) (fun y => pc (w745815 x y)) (w894781 I x) b (sτ x b)
  w088060 : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ i, a i = pc w142571.v665726 ∨ ∃ x b, w338030 I x ∧ 0 < w894781 I x ∧ a i = w592866 x b) →
    (r.N (fun _ : ρ => ⟨pr w142571.v665726, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc
      w142571.v665726, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr w142571.v665726, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card
        ρ
  w185196 : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c
    : ℝ), 0 ≤ c →
    (∀ k, b k = pr w142571.v665726 ∨ ∃ x β, w338030 I x ∧ 0 < w894781 I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr w142571.v665726, 0⟩) (fun _ : ρ => ⟨pc
      w142571.v665726, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc w142571.v665726, 0⟩) v + Fintype.card
        ρ

structure w778730 (r₀ : w879198 (w142571 w656522) (w142571 w656522)) (I I' : Finset w656522) : Type 1 where
  A : w448677 r₀ I
  B : w448677 r₀ I'
  r : w879198 (A.C × B.C) (A.R × B.R)
  w017790 : r.w633124
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a
    : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522 × w142571 w656522))
    (a : ι → Tag (w142571 w656522 × w142571 w656522)) (m : Matrix κ ι ℚ), (∀ k, w338030 I (b k).c.1 ∧ w338030 I' (b
      k).c.2) →
    (∀ i, w338030 I (a i).c.1 ∧ w338030 I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  w319024 : ∀ x b u', w338030 I x → 0 < w894781 I x → r.w170130 (A.w592866 x b, u') (A.pc w142571.v665726, u')
  w592855 : ∀ x b u, w338030 I' x → 0 < w894781 I' x → r.w170130 (u, B.w592866 x b) (u, B.pc w142571.v665726)
  w495619 : ∀ x b τ', w338030 I x → 0 < w894781 I x → r.w173425 (A.sτ x b, τ') (A.pr w142571.v665726, τ')
  w815144 : ∀ x b τ, w338030 I' x → 0 < w894781 I' x → r.w173425 (τ, B.sτ x b) (τ, B.pr w142571.v665726)

abbrev w289474 {r : w879198 (w142571 w656522) (w142571 w656522)} (ρ : w256928 r) (x : w142571 w656522) (c b : ℝ) : ρ.Sub Unit
  :=
  ρ.v036057 ⟨w142571.v665726, 0⟩ (w745815 x) c b

structure w899978 {r : w879198 (w142571 w656522) (w142571 w656522)} (ρ : w256928 r) where
  W : v501792 ρ.M (ρ.U ⟨w142571.v665726, 0⟩ ⊔ ρ.K ⟨w142571.v665726, 0⟩) (ρ.K ⟨w142571.v665726, 0⟩)
  F : w142571 w656522 → W.N.F
  step : ∀ x, x.v887503 → ∀ b, (F x).step b = W.read Unit (w289474 ρ x 0 b)

def w072078 (r : w879198 (w142571 w656522) (w142571 w656522)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : w911996 w656522 ρ κ)
    (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨w142571.v665726, 0⟩) (fun i => ⟨w745815 (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end w357961.v174784
