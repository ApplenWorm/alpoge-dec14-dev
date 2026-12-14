module

public import P.M92157
public import P.M70545
public import P.M24852

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace w357961.v174784

open Classical in
def w162415 (x : w142571 w656522) : Finset ℝ :=
  if h : ∃ E, w947874 x E then h.choose.filter fun e => ∀ E, w947874 x E → e ∈ E else ∅

open Classical in
def w936871 (I : Finset w656522) (j : ℕ) (x : w142571 w656522) (E : Finset ℝ) : v879065 (w731238 I j) where
  L := Option E
  X := Option.rec (w731238 I j) fun _ => w199009 I j
  w433045 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.w501155 (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * v489123 j, 0]
  wt _ _ := 0
  w579066 := -w514920 x I j

def w928243 (I : Finset w656522) (j : ℕ) (x : w142571 w656522) : v879065 (w731238 I j) := w936871 I j x (w162415 x)

abbrev v706521 : Ultrafilter ℕ := hyperfilter ℕ

def w375746 (F : Flat) (r : w879198 (w142571 w656522) (w142571 w656522)) : Prop :=
  ∀ (I : Finset w656522) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (w142571 w656522))
    (a : ι → Tag (w142571 w656522)) (m : Matrix κ ι ℚ), (∀ k, w338030 I (b k).c) → (∀ i, w338030 I (a i).c) →
    Tendsto (fun j => (w482381 1 (fun k => (w928243 I j (b k).c).up (-(b k).h))
      (fun i => (w928243 I j (a i).c).up (a i).h) m).ex F 1) v706521 (𝓝 (r.N b a m))

open Classical in
def w890221 {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : v879065 (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  w433045 := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * v489123 j, 0]
  wt _ _ := 0
  w579066 := -(v489123 j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def w643929 {A : Type} [Fintype A] (c : v879065 A) (n : ℕ) (δ h : ℝ) : v879065 A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  w433045 := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  w579066 := n * c.w579066

def w560616 (F : Flat) (I : Finset w656522) (x : w142571 w656522) (b ε : ℝ) (Ξ j : ℕ) : v879065 (w731238 I j) :=
  let τ := w643929 ((w928243 I j x).v563462 (Ξ * (1 + ε)))
    ⌊Real.exp (Ξ ^ 2 * w894781 I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.w464261 F)

structure w495768 (F : Flat) (I : Finset w656522) (x : w142571 w656522) : Prop where
  one : ∀ y ≥ (0 : ℝ),
    Tendsto (fun j => (v908891 1 (v879065.v425603 _) (w928243 I j (w745815 x y))).ex F 1) v706521
      (𝓝 (Real.exp (y ^ 2 * w894781 I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β,
    Tendsto (fun j => (w482381 1 (fun _ : Unit => v879065.v425603 _)
      (fun o : Bool => if o then (w928243 I j (w745815 x y)).up β else v879065.v425603 _)
      fun _ _ => 1).ex F 1) v706521
    (𝓝 (w761973 (y * w894781 I x) β 0))

def v480059 {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem w489524 {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S}
    {p : D × S → Prop} :
    (∀ᶠ z in (v480059 𝒟 𝒱 : Filter (D × S)), p z) ↔
      ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end w357961.v174784
