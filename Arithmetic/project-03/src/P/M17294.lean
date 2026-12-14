module

public import P.M84332
public import P.M64137

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

open Classical in
def v747052.Sub.w668941 {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (v747052.Sub.v361912 fun _ : κ => S) ⊓
    (v747052.Sub.v361912 fun _ : ι => T).v663963 fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [w855532 N] [DecidableEq N] {K : Type} [Field K]

def w104239 {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, v747052.Sub.v345744 (fun j => (v j i : K)) (U i)

open Classical in
def w445076 {M : w322504.{u} K} (F : w142571 N → M.F) : w473935 N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (w322504.w553964 (w104239 s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def w127576 {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.w892331 I ∧ U = (F x).step a}

def w313321 {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), v747052.v968609 (w127576 Q F I) ι S → v747052.v968609 (w127576 Q F I') κ T →
    w322504.w553964 (M := M) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T

def w159699 {M : w322504.{u} K} (Q : w142571 N → Prop) (F : w142571 N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : w142571 N), Q x → Q x' → w142571.w882850 I x x' → ∀ p q r : ℝ,
    p ^ 2 = w142571.w401833 I x x → p * q = w142571.w401833 I x x' →
    q ^ 2 + r ^ 2 = w142571.w401833 I x' x' →
    ∀ a b, w322504.w553964 (M := M) ((F x).step a ⊓ (F x').step b) = w585380 p q r a b

open w903466 in
structure v827334 where
  M : w322504.{0} ℚ
  mass : M.v296260 = 1
  F : w142571 w656522 → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → w142571 w656522) (a : κ → ℝ)
    (g : Equiv.Perm (v257026 w656522)), (∀ i, (x i).v887503) → w663204 g →
    w322504.w553964 (w104239 v fun i => (F ((x i).move g)).step (a i)) =
      w322504.w553964 (w104239 v fun i => (F (x i)).step (a i))
  normal : w159699 w142571.v887503 F
  add : ∀ (I I' : Finset w656522) (x x' : w142571 w656522), x.v887503 → x'.v887503 → x.w892331 I → x'.w892331 I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : w313321 w142571.v887503 F
  Δ : ℕ → w473935 w656522
  w071617 : w988133 w142571.v887503 (w445076 F) Δ

def w016441 : Prop := Nonempty v827334

end w357961
