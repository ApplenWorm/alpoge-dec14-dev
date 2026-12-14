module
public import P.M76861

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
namespace w674267
variable {A : v746865} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

omit [Fintype ι] in
private theorem w905740 (S : A.M.Sub ι) : (fun _ : ι => (0 : A.M.W)) ∈ S.1 := S.1.zero_mem

private theorem w879810 (S : A.M.Sub ι) (T : A.M.Sub κ) : flat (w550236 S T) = T :=
  w208474 fun x => by
    rw [w799330, w081799]
    simp [w905740]

private theorem w083049 (S : A.M.Sub ι) (T : A.M.Sub κ) : w771921 (w550236 S T) = S :=
  w208474 fun x => by
    rw [w113936]
    constructor
    · rintro ⟨z, hz⟩
      exact ((w081799 _ _ _).1 hz).1
    · intro hx
      exact ⟨0, (w081799 _ _ _).2 ⟨hx, w905740 T⟩⟩

private theorem w749794 (S : A.M.Sub ι) (T : A.M.Sub κ) : w322504.w553964 (w550236 S T) = w322504.w553964 S + w322504.w553964 T := by
  have h := w711757 (w550236 S T)
  rw [w879810, w083049] at h
  linarith

theorem w081433 {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.w624801 S α s) (hT : A.w624801 T α s') :
    A.w624801 (w550236 S T) α (s + s') := by
  have h1 : A.w624801 (flat (w550236 S T)) α s' := by rw [w879810]; exact hT
  have h2 : A.w624801 (w771921 (w550236 S T)) α s := by rw [w083049]; exact hS
  exact (w624801.v239660 h1 h2).mono (by linarith [ENNReal.toReal_nonneg (a := A.w752167 (w179921 ι κ) (w550236 S T))])

def w319005 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  v639631 (Equiv.sumSumSumComm ι κ μ ν) (w550236 X (w550236 Y Z))

theorem w750905 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (w319005 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  have h : (fun j => Sum.elim x z (Equiv.sumSumSumComm ι κ μ ν (.inl j))) =
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) := by
    funext j; cases j <;> rfl
  rw [w319005, w805911, w081799, w081799, h]
  rfl

theorem w763321 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (w319005 X Y Z) = w550236 (flat X) Z :=
  w208474 fun z => by
    rw [w799330, w750905, w081799, w799330]
    simp [w905740]

theorem w280493 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    w771921 (w319005 X Y Z) = w550236 (w771921 X) Y :=
  w208474 fun x => by
    rw [w113936, w081799, w113936]
    constructor
    · rintro ⟨z, hz⟩
      rw [w750905] at hz
      exact ⟨⟨fun k => z (.inl k), hz.1⟩, hz.2.1⟩
    · rintro ⟨⟨z, hz⟩, hy⟩
      refine ⟨Sum.elim z 0, ?_⟩
      rw [w750905]
      exact ⟨hz, hy, w905740 Z⟩

private theorem w557604 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.w752167 (w179921 (ι ⊕ μ) (κ ⊕ ν)) (w319005 X Y Z) = A.w752167 (w179921 ι κ) X + A.w752167 (w179921 μ ν) (w550236 Y Z) := by
  have e1 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inl i)) = .inl (.inl i) := fun _ => rfl
  have e2 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inr i)) = .inr (.inl i) := fun _ => rfl
  have w694113 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inl i)) = .inl (.inr i) := fun _ => rfl
  have w033666 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inr i)) = .inr (.inr i) := fun _ => rfl
  have h : ∀ k i, w179921 (ι ⊕ μ) (κ ⊕ ν) ((Equiv.refl _) k) (Equiv.sumSumSumComm ι κ μ ν i) =
      Matrix.fromBlocks (w179921 ι κ) 0 0 (w179921 μ ν) k i := by
    rintro (k | k) ((i | i) | (i | i)) <;> simp only [Equiv.refl_apply] <;>
      (first | rw [e1] | rw [e2] | rw [w694113] | rw [w033666]) <;> simp [w179921, Matrix.fromBlocks] <;> split_ifs <;> simp_all
  rw [w319005, w514097 _ _ h, w405772]

theorem w876677 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.w752167 (w179921 ι κ) X ≤ A.w752167 (w179921 _ _) (w319005 X Y Z) := by
  rw [w557604]
  exact le_self_add

theorem w851874 {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.v968609 X) (hY : A.v968609 Y)
    (w512847 : A.v968609 Z) (hopen : A.w624801 (w550236 (flat X) Z) α s') (w806598 : A.w624801 (w550236 (w771921 X) Y) α s) :
    A.w624801 (w550236 X (w550236 Y Z)) α (s + s' + A.v918804 (w179921 ι κ) X) := by
  have h1 : A.w624801 (flat (w319005 X Y Z)) α s' := by rw [w763321]; exact hopen
  have h2 : A.w624801 (w771921 (w319005 X Y Z)) α s := by rw [w280493]; exact w806598
  have hfin : A.w752167 (w179921 (ι ⊕ μ) (κ ⊕ ν)) (w319005 X Y Z) ≠ ∞ := by
    rw [w557604]
    exact ENNReal.add_ne_top.2 ⟨w537740 _ hX, w537740 _ (w999643 hY w512847)⟩
  have hle := ENNReal.toReal_mono hfin (w876677 X Y Z)
  rw [← w604224 (w537740 _ hX)] at hle
  have h3 : A.w624801 (w319005 X Y Z) α (s + s' + A.v918804 (w179921 ι κ) X) :=
    (w624801.v239660 h1 h2).mono (by linarith)
  exact (v463352.symm ⟨Equiv.sumSumSumComm ι κ μ ν, rfl⟩ : v463352 (w319005 X Y Z) (w550236 X (w550236 Y Z))).w424031 h3

theorem w035989 {X : A.M.Sub (ι ⊕ κ)} (hX : A.v968609 X) (hmid : A.w624801 (w550236 (flat X) (w771921 X)) α s)
    (q : ℕ) :
    A.w624801 (w550236 (w771921 X) (w427422 q X)) α (α * w322504.w553964 (w771921 X) + q * (s + A.v918804 (w179921 ι κ) X)) := by
  induction q with
  | zero =>
    exact ((w394133 (w771921 X) (w427422 0 X)).symm.w424031 (w624801.w986273 _ α)).mono (by simp)
  | succ q ih =>
    have w770440 : A.v968609 (w771921 X) := w807091 _ hX
    have h1 := w851874 hX (w602396 q hX) w770440 hmid ih
    have hiso : v463352 (w550236 X (w550236 (w427422 q X) (w771921 X))) (w550236 (w771921 X) (w427422 (q + 1) X)) :=
      ((w077104 X (w427422 q X) (w771921 X)).symm.trans (w182462 _ _)).trans
        ((v463352.v419109 _).w550236 (w785193 q X))
    exact (hiso.w424031 h1).mono (le_of_eq (by push_cast; ring))

theorem w781360 {X : A.M.Sub (ι ⊕ κ)} (hX : A.v968609 X) (hmid : A.w624801 (w550236 (flat X) (w771921 X)) α s)
    (q : ℕ) : A.w624801 (w427422 (q + 1) X) α (α * w322504.w553964 X + q * s + (q + 1) * A.v918804 (w179921 ι κ) X) := by
  have h0 : A.w624801 (w550236 (flat X) (w427422 0 X)) α (α * w322504.w553964 (flat X)) :=
    (w394133 (flat X) (w427422 0 X)).symm.w424031 (w624801.w986273 _ α)
  have h1 := w851874 hX (w602396 q hX) (w602396 0 hX) h0 (w035989 hX hmid q)
  have hiso : v463352 (w550236 X (w550236 (w427422 q X) (w427422 0 X))) (w427422 (q + 1) X) :=
    ((v463352.v419109 X).w550236 (w394133 _ _)).trans (w785193 q X)
  have w469651 := w711757 X
  exact (hiso.w424031 h1).mono (le_of_eq (by linear_combination (-α) * w469651))

theorem w690416 {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.v160903) (hc : v463352 (w550236 (w550236 I K) (w904492.w264436 U)) (w550236 S T))
    (hl : w322504.w553964 K + w322504.w553964 I = w322504.w553964 S) (n : ℕ) (h : A.w624801 (w427422 n S) α s) :
    A.w624801 (w550236 (w427422 n K) (w427422 n I)) α (s - n * ∑ j, Real.binEntropy (w322504.w553964 (U j))) := by
  have hT : w322504.w553964 T = ∑ j, w322504.w553964 (U j) := by
    have h' := hc.w825228
    simp only [w749794, w918782] at h'
    linarith
  have h2 : A.w624801 (w550236 (w427422 n S) (w427422 n T)) α (s + α * (n * w322504.w553964 T)) := by
    have h' := w081433 h (w624801.w986273 (w427422 n T) α)
    rwa [w934685] at h'
  have w674330 : v463352 (w550236 (w427422 n S) (w427422 n T)) (w427422 n (w550236 S T)) := (w832338 n S T).symm
  have w399631 : v463352 (w427422 n (w550236 S T)) (w427422 n (w550236 (w550236 I K) (w904492.w264436 U))) := hc.symm.w427422 n
  have w514551 : v463352 (w427422 n (w550236 (w550236 I K) (w904492.w264436 U))) (w550236 (w427422 n (w550236 I K)) (w427422 n (w904492.w264436 U))) :=
    w832338 n _ _
  have w532452 : v463352 (w427422 n (w550236 I K)) (w550236 (w427422 n K) (w427422 n I)) :=
    (w832338 n I K).trans (w182462 _ _)
  have w760360 : v463352 (w550236 (w427422 n (w550236 I K)) (w427422 n (w904492.w264436 U)))
      (w550236 (w550236 (w427422 n K) (w427422 n I)) (w427422 n (w904492.w264436 U))) := w532452.w550236 (v463352.v419109 _)
  have h3 := (w674330.trans (w399631.trans (w514551.trans w760360))).w424031 h2
  rw [w259591] at h3
  have h4 := w624801.w215328 (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1) h3
  refine h4.mono (le_of_eq ?_)
  simp only [w509441, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hT]
  ring

end w674267
end v746865
end w357961
