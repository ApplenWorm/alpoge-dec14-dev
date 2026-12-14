module

public import P.M14884
public import P.M06834
public import P.M80787
public import P.M57646
public import P.M47497
public import P.M29584
public import P.M19127

@[expose] public section

noncomputable section

namespace w920300.w403676.w978382.w490973

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676 w920300.w403676.w978382

variable {A : v746865} {k : ℕ}

theorem w196438 (c : ℤ) : (w837720 ℚ (w320320 c))⁻¹ = !![1, (c : ℚ); 0, 1] := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w320320, w837720, Matrix.mul_apply, Fin.sum_univ_two]

theorem w137539 (c : ℤ) (e : ℕ) : w741098 !![1, (c : ℚ); 0, 1] e = w837720 ℚ (w786356 c e) := by
  ext m n
  rw [w339620.w073339]
  simp [w786356, w837720]

theorem w055167 {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (hd : d < N) (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin (d + 1)) :
    v089970 W (w837720 ℚ (w786356 c N)) y (Fin.castLE hd m) =
      v089970 W (w837720 ℚ (w786356 c (d + 1))) (fun n => y (Fin.castLE hd n)) m := by
  rw [w357961.w830422, w357961.w830422,
    ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hd))), Finset.sum_map]
  · simp [w786356, w837720]
  · intro n _ hn
    have hdn : d < (n : ℕ) := by
      by_contra h
      exact hn (Finset.mem_map.2 ⟨⟨n, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hy n hdn]

theorem w947867 {W : Type*} [AddCommGroup W] [Module ℚ W] (c : ℤ) {N d : ℕ} (y : Fin N → W)
    (hy : ∀ n : Fin N, d < n → y n = 0) (m : Fin N) (hm : d < (m : ℕ)) :
    v089970 W (w837720 ℚ (w786356 c N)) y m = 0 := by
  rw [w357961.w830422]
  refine Finset.sum_eq_zero fun n _ => ?_
  by_cases h : d < (n : ℕ)
  · simp [hy n h]
  · simp [w786356, w837720, Nat.choose_eq_zero_of_lt (show (n : ℕ) < m by omega)]

theorem w176946 (E : w494126 A k) (node : Fin k → ℤ) (hg : ∀ v, E.w858857 v = w320320 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) (e : ℕ) (y : Fin e → A.M.W) :
    y ∈ (E.w915440 e).1 ↔ ∀ v (m : Fin e),
      (fun _ : Unit => v089970 A.M.W (w837720 ℚ (w786356 (node v) e)) y m) ∈ ((E.z v).step ((R : ℝ) - (m : ℕ))).1 := by
  rw [w339620.w344192, w904492.w042289.v048871]
  refine forall_congr' fun v => ?_
  rw [w339620.v272779, w904492.w942256.w098162 (E.det v), v747052.Sub.v205885, w339620.v010477,
    w904492.w380618, hR v, E.cast v, hg v, w196438, w137539]

theorem w666343 (E : w494126 A k) (node : Fin k → ℤ) (hg : ∀ v, E.w858857 v = w320320 (node v)) {R : ℕ}
    (hR : ∀ v, E.R v = R) {N d : ℕ} (hd : d < N) (y : Fin N → A.M.W) (hy : ∀ n : Fin N, d < n → y n = 0) :
    y ∈ (E.w915440 N).1 ↔ (fun m : Fin (d + 1) => y (Fin.castLE hd m)) ∈ (E.w915440 (d + 1)).1 := by
  rw [w176946 E node hg hR, w176946 E node hg hR]
  refine forall_congr' fun v => ⟨fun h m => ?_, fun h m => ?_⟩
  · have hm := h (Fin.castLE hd m)
    rwa [w055167 _ hd y hy] at hm
  · by_cases w424745 : (m : ℕ) ≤ d
    · have hm := h ⟨m, by omega⟩
      rw [← w055167 _ hd y hy] at hm
      exact hm
    · rw [w947867 _ y hy m (by omega)]
      exact zero_mem _


end w920300.w403676.w978382.w490973
