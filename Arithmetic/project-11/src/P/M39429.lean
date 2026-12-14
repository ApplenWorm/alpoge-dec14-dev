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

theorem w104456 {f : M.tov747052.w775052} {i : ℤ} {S : M.Sub Unit} (h : ∀ l ≥ i, v825352 (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ v602622 (G.v494659 i)) : f.1 w ∈ v602622 S :=
  (G.w388229 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem w628177 {f : M.tov747052.w775052} {i : ℤ} {S : M.Sub Unit} (h : ∀ l < i, v825352 (f * G.π l) ≤ S) {w : M.W}
    (hw : w ∈ v602622 (G.v269580 i)) : f.1 w ∈ v602622 S :=
  (G.w774933 f i).le.trans (iSup₂_le h) ⟨_, hw, rfl⟩

theorem w315305 (S : M.Sub Unit) : v825352 (0 : M.tov747052.w775052) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact S.1.zero_mem

theorem w486929 {i l : ℤ} (h : i ≤ l) : v825352 (G.π l) ≤ G.v494659 i := le_iSup₂ (f := fun l (_ : l ≥ i) => v825352 (G.π l)) l h
theorem w693434 {i l : ℤ} (h : l < i) : v825352 (G.π l) ≤ G.v269580 i := le_iSup₂ (f := fun l (_ : l < i) => v825352 (G.π l)) l h

theorem w796817 (i : ℤ) (w : M.W) : (G.π i).1 w ∈ v602622 (G.v494659 i) := w486929 G le_rfl ⟨fun _ => w, trivial, rfl⟩

theorem w034781 {i : ℤ} {w : M.W} (hw : w ∈ v602622 (G.v494659 (i + 1))) (S : M.Sub Unit) : (G.π i).1 w ∈ v602622 S :=
  w104456 G (fun l hl => by rw [G.w775305 i l (by omega)]; exact w315305 S) hw

theorem w932291 {i : ℤ} {S : M.Sub Unit} (h₁ : G.v269580 i ≤ S) (h₂ : S ≤ G.v269580 (i + 1)) {w : M.W}
    (hw : w ∈ v602622 S) : (G.π i).1 w ∈ v602622 S := by
  have : (1 - G.π i).1 w ∈ v602622 S := w628177 G (fun l hl => by
    rcases eq_or_ne i l with rfl | w713276
    · rw [sub_mul, one_mul, G.idem, sub_self]; exact w315305 S
    · rw [sub_mul, one_mul, G.w775305 i l w713276, sub_zero]; exact (w693434 G (by omega)).trans h₁) (w319274 h₂ hw)
  simpa using sub_mem hw this

theorem w511221 (s : Finset ℤ) (l : ℤ) : (∑ i ∈ s, G.π i) * G.π l = if l ∈ s then G.π l else 0 := by
  rw [Finset.sum_mul, ← Finset.sum_ite_eq' s l fun _ => G.π l]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, G.idem]
  · exact G.w775305 i l h

theorem w810600 (T : ℤ) (w : M.W) : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ v602622 (G.v494659 T ⊔ G.v269580 (-T)) := by
  have : (fun _ => w) ∈ (G.v494659 T ⊔ G.v269580 T).1 := by rw [(G.v538817 T).sup_eq_top]; trivial
  obtain ⟨u, hu, v, w573381, h⟩ := v747052.Sub.v041526.1 this
  rw [← show u () + v () = w from congrFun h (), map_add]
  refine add_mem (w104456 G (fun l hl => ?_) (w690527.1 hu))
    (w628177 G (fun l hl => ?_) (w690527.1 w573381))
  · rw [sub_mul, one_mul, w511221, ite_eq_right (by simp; omega), sub_zero]
    exact (w486929 G hl).trans le_sup_left
  · rw [sub_mul, one_mul, w511221]
    split_ifs with h
    · rw [sub_self]; exact w315305 _
    · rw [sub_zero]
      exact (w693434 G (by simp at h; omega)).trans le_sup_right

def w839332 (w856118 : ℤ → M.Sub Unit) (T : ℤ) : M.Sub Unit :=
  G.v494659 T ⊔ G.v269580 (-T) ⊔ (Finset.Ico (-T) T).sup fun i => G.v494659 i ⊓ w856118 i

variable {w856118 : ℤ → M.Sub Unit} {T : ℤ}

theorem w721754 {w : M.W} (h : ∀ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ v602622 (w856118 i)) : w ∈ v602622 (w839332 G w856118 T) := by
  have h₁ : (1 - ∑ i ∈ Finset.Ico (-T) T, G.π i).1 w ∈ v602622 (w839332 G w856118 T) := w319274 le_sup_left (w810600 G T w)
  have h₂ : ∑ i ∈ Finset.Ico (-T) T, (G.π i).1 w ∈ v602622 (w839332 G w856118 T) := sum_mem fun i hi =>
    w319274 ((Finset.le_sup (f := fun i => G.v494659 i ⊓ w856118 i) hi).trans le_sup_right) ⟨w796817 G i w, h i hi⟩
  simpa using add_mem h₁ h₂

theorem w322430 (h₁ : ∀ i, G.v269580 i ≤ w856118 i) (h₂ : ∀ i, w856118 i ≤ G.v269580 (i + 1)) {J : Type} [Fintype J]
    {f : J → M.W} {b : J → K} {c : ℤ → K}
    (h : ∀ i ∈ Finset.Ico (-T) T, ∀ j, f j ∈ v602622 (G.v494659 (i + 1)) ∨ f j ∈ v602622 (w856118 i) ∨ b j = c i) :
    (G.v688623 c).1 (∑ j, f j) - ∑ j, b j • f j ∈ v602622 (w839332 G w856118 T) := by
  refine w721754 G fun i hi => ?_
  have e : (G.π i).1 ((G.v688623 c).1 (∑ j, f j)) = c i • (G.π i).1 (∑ j, f j) :=
    LinearMap.congr_fun (congrArg Subtype.val (G.w459284 c i)) _
  rw [map_sub, e, map_sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun j _ => ?_
  rw [map_smul, ← sub_smul]
  rcases h i hi j with hj | hj | hj
  · exact Submodule.smul_mem _ _ (w034781 G hj _)
  · exact Submodule.smul_mem _ _ (w932291 G (h₁ i) (h₂ i) hj)
  · rw [hj, sub_self, zero_smul]; exact zero_mem _

theorem w218374 {J : Type} (s : Finset J) (A : J → M.Sub Unit) : w553964 (s.sup A) ≤ ∑ j ∈ s, w553964 (A j) := by
  induction s using Finset.cons_induction with
  | empty => exact w629957.le
  | cons j s hj ih => rw [Finset.sup_cons, Finset.sum_cons]; exact (w617414 _ _).trans (add_le_add le_rfl ih)

theorem w784530 : w553964 (w839332 G w856118 T) ≤ w553964 (G.v494659 T) + w553964 (G.v269580 (-T)) + ∑ i ∈ Finset.Ico (-T) T, w553964 (G.v494659 i ⊓ w856118 i) :=
  (w617414 _ _).trans (add_le_add (w617414 _ _) (w218374 _ _))

end w357961.w080701.w072085
