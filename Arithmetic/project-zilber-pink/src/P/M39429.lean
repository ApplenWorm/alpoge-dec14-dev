module
public import P.M41338
public import P.M39329
public import P.M50951

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.w072085
open w322504
variable {K : Type} [Field K] {M : w322504.{0} K} (G : w067741 M)

private theorem w990665 {f : M.tov747052.w775052} {A : M.Sub Unit} {w : M.W} (hw : w ∈ v602622 A) :
    f.1 w ∈ v602622 (A.v945542 f) :=
  v747052.Sub.w046610.2 ⟨fun _ => w, hw, rfl⟩

theorem w104456 {f : M.tov747052.w775052} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l ≥ i, v825352 (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ v602622 (G.v494659 i)) : f.1 w ∈ v602622 S :=
  w319274 ((G.w388229 f i).trans_le (iSup₂_le h)) (w990665 hw)

theorem w628177 {f : M.tov747052.w775052} {i : ℤ} {S : M.Sub Unit}
    (h : ∀ l < i, v825352 (f * G.π l) ≤ S) {w : M.W} (hw : w ∈ v602622 (G.v269580 i)) : f.1 w ∈ v602622 S :=
  w319274 ((G.w774933 f i).trans_le (iSup₂_le h)) (w990665 hw)

theorem w315305 (S : M.Sub Unit) : v825352 (0 : M.tov747052.w775052) ≤ S :=
  (w305339.2 rfl).trans_le bot_le

theorem w486929 {i l : ℤ} (h : i ≤ l) : v825352 (G.π l) ≤ G.v494659 i := G.w773080 h
theorem w693434 {i l : ℤ} (h : l < i) : v825352 (G.π l) ≤ G.v269580 i := G.w746417 h

theorem w796817 (i : ℤ) (w : M.W) : (G.π i).1 w ∈ v602622 (G.v494659 i) :=
  w319274 (G.w773080 le_rfl) (w990665 trivial)

theorem w034781 {i : ℤ} {w : M.W} (hw : w ∈ v602622 (G.v494659 (i + 1))) (S : M.Sub Unit) :
    (G.π i).1 w ∈ v602622 S :=
  w104456 G (fun l hl => by rw [G.w775305 i l (by omega)]; exact w315305 S) hw

theorem w932291 {i : ℤ} {S : M.Sub Unit} (h₁ : G.v269580 i ≤ S) (h₂ : S ≤ G.v269580 (i + 1))
    {w : M.W} (hw : w ∈ v602622 S) : (G.π i).1 w ∈ v602622 S := by
  have w433116 : (1 - G.π i).1 w ∈ v602622 S := by
    refine w319274 h₁ (w628177 G (i := i + 1) (fun l hl => ?_) (w319274 h₂ hw))
    rw [sub_mul, one_mul]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [G.w775305 i l hl.ne', sub_zero]
      exact G.w746417 hl
    · rw [G.idem, sub_self]
      exact w315305 _
  exact sub_sub_cancel w ((G.π i).1 w) ▸ sub_mem hw w433116

theorem w511221 (s : Finset ℤ) (l : ℤ) :
    (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  simp [Finset.sum_mul, G.w425475]

theorem w810600 (T : ℤ) (w : M.W) :
    (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ v602622 (G.v494659 T ⊔ G.v269580 (-T)) := by
  refine w319274 (A := v825352 _) ?_ (w990665 trivial)
  rw [G.w357731]
  refine iSup_le fun l => ?_
  rw [sub_mul, one_mul, w511221 G]
  split_ifs with hl
  · rw [sub_self]
    exact w315305 _
  · rw [sub_zero]
    rcases lt_or_ge l (-T) with h | h
    · exact (G.w746417 h).trans le_sup_right
    · exact (G.w773080 (by simp_all)).trans le_sup_left

def w839332 (w856118 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.v494659 T ⊔ G.v269580 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.v494659 i ⊓ w856118 i

variable {w856118 : ℤ → M.Sub Unit} {T : ℤ}

theorem w721754 {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ v602622 (w856118 i)) :
    w ∈ v602622 (w839332 G w856118 T) := by
  have split : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w
      + ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w = w := by simp
  rw [← split]
  refine add_mem (w319274 le_sup_left (w810600 G T w))
    (w319274 le_sup_right (Submodule.sum_mem _ fun i hi => ?_))
  exact w319274 (Finset.le_sup (f := fun i => G.v494659 i ⊓ w856118 i) hi) ⟨w796817 G i w, h i hi⟩

theorem w322430 (h₁ : ∀ i, G.v269580 i ≤ w856118 i) (h₂ : ∀ i, w856118 i ≤ G.v269580 (i + 1))
    {J : Type} [Fintype J] {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ v602622 (G.v494659 (i + 1)) ∨ f j ∈ v602622 (w856118 i) ∨ b j = c i) :
    (G.v688623 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ v602622 (w839332 G w856118 T) := by
  refine w721754 G fun i hi => ?_
  have hπ : (G.π i).1 ((G.v688623 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    congrArg (fun g : M.tov747052.w775052 => g.1 (∑ j, f j)) (G.w459284 c i)
  rw [map_sub, hπ, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (w034781 G hj _)
  · exact Submodule.smul_mem _ _ (w932291 G (h₁ i) (h₂ i) hj)
  · simp [hj]

theorem w218374 {J : Type} (s : Finset J) (A : J → M.Sub Unit) :
    w553964 (s.sup A) ≤ ∑ j ∈ s, w553964 (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w629957]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (w617414 _ _).trans (by gcongr)

theorem w784530 :
    w553964 (w839332 G w856118 T) ≤
      w553964 (G.v494659 T) + w553964 (G.v269580 (-T)) + ∑ i ∈ Finset.Ico (-T) T, w553964 (G.v494659 i ⊓ w856118 i) :=
  (w617414 _ _).trans (add_le_add (w617414 _ _) (w218374 _ _))

end w357961.w080701.w072085
