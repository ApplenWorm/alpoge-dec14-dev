module

public import P.M76861

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
namespace w674267
variable {A : v746865} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem w081433 {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.w624801 S α s) (hT : A.w624801 T α s') :
    A.w624801 (w550236 S T) α (s + s') := by
  have h1 : flat (w550236 S T) = T := w208474 fun x => by
    rw [w799330, w081799]
    exact and_iff_right S.1.zero_mem
  have h2 : w771921 (w550236 S T) = S := w208474 fun x => by
    simp only [w113936, w081799]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (w624801.v239660 (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def w319005 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  v639631 (Equiv.sumSumSumComm ι κ μ ν) (w550236 X (w550236 Y Z))

theorem w750905 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (w319005 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [w319005, w805911, w081799, w081799]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem w763321 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (w319005 X Y Z) = w550236 (flat X) Z :=
  w208474 fun x => by
    rw [w799330, w750905, w081799, w799330]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem w280493 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    w771921 (w319005 X Y Z) = w550236 (w771921 X) Y :=
  w208474 fun x => by
    simp only [w113936, w750905, w081799]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem w876677 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.w752167 (w179921 ι κ) X ≤ A.w752167 (w179921 _ _) (w319005 X Y Z) := by
  rw [w319005, w514097 _ (.refl _) (t := Matrix.fromBlocks (w179921 ι κ) 0 0 (w179921 μ ν)), w405772]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [w179921, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [w179921, Equiv.sumSumSumComm, hi]
    all_goals simp [w179921]

theorem w851874 {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.v968609 X) (hY : A.v968609 Y)
    (w512847 : A.v968609 Z) (hopen : A.w624801 (w550236 (flat X) Z) α s') (w806598 : A.w624801 (w550236 (w771921 X) Y) α s) :
    A.w624801 (w550236 X (w550236 Y Z)) α (s + s' + A.v918804 (w179921 ι κ) X) := by
  rw [← w763321 X Y Z] at hopen
  rw [← w280493 X Y Z] at w806598
  have hw : A.v968609 (w319005 X Y Z) := w807091 _ (w999643 hX (w999643 hY w512847))
  refine (v463352.symm ⟨_, rfl⟩).w424031 ((hopen.v239660 w806598).mono ?_)
  rw [w604224 (w537740 _ hX)]
  gcongr
  · exact w537740 _ hw
  · exact w876677 X Y Z

theorem w035989 {X : A.M.Sub (ι ⊕ κ)} (hX : A.v968609 X) (hmid : A.w624801 (w550236 (flat X) (w771921 X)) α s)
    (q : ℕ) :
    A.w624801 (w550236 (w771921 X) (w427422 q X)) α (α * w322504.w553964 (w771921 X) + q * (s + A.v918804 (w179921 ι κ) X)) := by
  induction q with
  | zero => simpa using (w394133 _ (w427422 0 X)).symm.w424031 (w624801.w986273 (w771921 X) α)
  | succ q ih =>
    have h := w851874 hX (w602396 q hX) (w807091 _ hX) hmid ih
    have e : v463352 (w550236 X (w550236 (w427422 q X) (w771921 X))) (w550236 (w771921 X) (w427422 (q + 1) X)) :=
      (w077104 _ _ _).symm.trans (((w785193 q X).w550236 (.v419109 _)).trans (w182462 _ _))
    refine (e.w424031 h).mono (le_of_eq ?_)
    push_cast
    ring

theorem w781360 {X : A.M.Sub (ι ⊕ κ)} (hX : A.v968609 X) (hmid : A.w624801 (w550236 (flat X) (w771921 X)) α s)
    (q : ℕ) : A.w624801 (w427422 (q + 1) X) α (α * w322504.w553964 X + q * s + (q + 1) * A.v918804 (w179921 ι κ) X) := by
  have h := w851874 hX (w602396 q hX) (w870049 (ι := Empty))
    ((w394133 _ _).symm.w424031 (w624801.w986273 (flat X) α)) (w035989 hX hmid q)
  have e : v463352 (w550236 X (w550236 (w427422 q X) (⊥ : A.M.Sub Empty))) (w427422 (q + 1) X) :=
    ((v463352.v419109 X).w550236 (w394133 _ _)).trans (w785193 q X)
  refine (e.w424031 h).mono (le_of_eq ?_)
  rw [← w711757 X]
  ring

theorem w690416 {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.v160903) (hc : v463352 (w550236 (w550236 I K) (w904492.w264436 U)) (w550236 S T))
    (hl : w322504.w553964 K + w322504.w553964 I = w322504.w553964 S) (n : ℕ) (h : A.w624801 (w427422 n S) α s) :
    A.w624801 (w550236 (w427422 n K) (w427422 n I)) α (s - n * ∑ j, Real.binEntropy (w322504.w553964 (U j))) := by
  have hT : w322504.w553964 T = ∑ j, w322504.w553964 (U j) := by
    have := hc.w825228
    simp only [w322504.w008455, w918782] at this
    linarith
  have e : v463352 (w550236 (w427422 n S) (w427422 n T))
      (w550236 (w550236 (w427422 n K) (w427422 n I)) (w904492.w264436 fun p : μ × Fin n => U p.1)) := by
    rw [← w259591]
    exact (w832338 n S T).symm.trans <| (hc.symm.w427422 n).trans <|
      (w832338 n (w550236 I K) (w904492.w264436 U)).trans <|
        ((w832338 n I K).trans (w182462 _ _)).w550236 (.v419109 _)
  have h' := w624801.w215328 (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.w424031 (w081433 h (w624801.w986273 (w427422 n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [w509441, w934685, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end w674267
end v746865
end w357961
