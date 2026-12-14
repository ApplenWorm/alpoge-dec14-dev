import P.M33132
import P.M83655
import P.M16263

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 w439130.w906888 w439130.v274497
open w351061 (ht)

namespace w982268

theorem w881895 : Monotone (w522146 0) := fun a b h => by
  unfold w522146
  exact Nat.pow_le_pow_left (by omega) _

theorem w705705 (b : ℕ) : b ≤ w522146 0 b := by
  unfold w522146
  exact le_trans (by omega) (Nat.le_self_pow (by norm_num) (0 + b + 2))

theorem w496146 {i j : ℕ} (b : ℕ) (h : i ≤ j) : (w522146 0)^[i] b ≤ (w522146 0)^[j] b :=
  Monotone.monotone_iterate_of_le_map w881895 (w705705 b) h

theorem w333499 (g : ℕ) : (g + 1) ^ 3 ≤ w522146 0 g := by
  unfold w522146
  calc (g + 1) ^ 3 ≤ (0 + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (0 + g + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w625761 (g : ℕ) : v538031 0 1 ((g + 1) ^ 3) ≤ (w522146 0)^[10] g := by
  unfold v538031
  rw [show (9 : ℕ) ^ 1 = 9 by norm_num, Function.iterate_succ_apply]
  exact w881895.iterate 9 (w333499 g)

theorem w729316 (X : ℕ) : X * (X * (X * (X + 1) + 1) + 2) ≤ w522146 0 X := by
  unfold w522146
  calc X * (X * (X * (X + 1) + 1) + 2) ≤ (0 + X + 2) ^ 4 := by ring_nf; nlinarith [Nat.zero_le X]
    _ ≤ (0 + X + 2) ^ (0 + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem w373045 {k N g : ℕ} (hk : k ≤ g) (hN : N ≤ g) :
    k * (N * (v538031 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2) ≤ v538031 0 2 g := by
  set X := (w522146 0)^[10] g with hX
  have w711106 : g ≤ X := w496146 (i := 0) g (Nat.zero_le 10)
  have h₁ : v538031 0 1 ((g + 1) ^ 3) ≤ X := w625761 g
  calc k * (N * (v538031 0 1 ((g + 1) ^ 3) * (N + 1) + 1) + 2)
      ≤ X * (X * (X * (X + 1) + 1) + 2) := by gcongr <;> omega
    _ ≤ w522146 0 X := w729316 X
    _ = (w522146 0)^[11] g := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ v538031 0 2 g := w496146 g (by norm_num)

theorem w109083 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (t : 𝓞 F) :
    w (t : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) t

theorem w868878 {F : Type} [Field F] [NumberField F] (w : InfinitePlace F)
    (t : 𝓞 F) : w (t : F) ≤ Real.exp (v896959.w168457 t) := by
  unfold v896959.w168457
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← InfinitePlace.norm_embedding_eq]
  exact le_trans (norm_embedding_le_house _ _) (le_max_right _ _)

theorem w879351 {F : Type} [Field F] [NumberField F] (a b : F) : ht (a / b) ≤ ht a + ht b := by
  unfold w351061.ht
  rw [← add_div, div_eq_mul_inv a b]
  gcongr
  exact le_trans (Height.logHeight₁_mul_le _ _) (by rw [Height.logHeight₁_inv])

theorem w083531 (F : Type) [Field F] [NumberField F] : 0 ≤ w697787 F := by
  unfold w697787
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hR : 0 ≤ w836812 F := by
    unfold w836812
    exact div_nonneg (Real.log_nonneg hD) (by positivity)
  linarith [Real.log_nonneg hd]

theorem w552000 {F : Type} [Field F] [NumberField F] (a : F) : 0 ≤ ht a := by
  unfold w351061.ht
  exact div_nonneg (Height.zero_le_logHeight₁ a) (Nat.cast_nonneg _)

end w982268

open w982268 in
theorem w469595 : w982268 := by
  intro _ w054748 w362630 F _ _ k s r g 𝓛 c x V A J hk hs w105152 hsr _ hV w513829 w740289
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  apply w740289
  have w967363 : (k : ℝ) * (((s + r : ℕ) : ℝ) * ((v538031 0 1 ((g + 1) ^ 3) : ℕ) * ((s + r : ℕ) + 1) + 1)
      + 2) ≤ (v538031 0 2 g : ℕ) := by exact_mod_cast w373045 w105152 hsr
  have w914767 : 0 < ((v538031 0 2 g : ℕ) : ℝ) := by
    have h₁ : 0 < w522146 0 g := by unfold w522146; positivity
    exact_mod_cast lt_of_lt_of_le h₁ (w496146 (i := 1) g (by norm_num : 1 ≤ 9 ^ 2))
  set G : ℝ := ((v538031 0 2 g : ℕ) : ℝ) with w281082
  set G₁ : ℝ := ((v538031 0 1 ((g + 1) ^ 3) : ℕ) : ℝ) with w930473
  set N : ℝ := ((s + r : ℕ) : ℝ) with w902749
  have hG₁ : 0 ≤ G₁ := Nat.cast_nonneg _
  have hN : 0 ≤ N := Nat.cast_nonneg _
  clear_value G G₁ N
  have hfe := w083531 F
  have w270960 : 1 ≤ v319926 c := by
    unfold v319926
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => w552000 (c k)]
  rw [mul_add] at w513829
  have w899572 : G * v319926 c ≤ J := by nlinarith
  have w050845 : G * w697787 F ≤ J := by nlinarith
  have w632629 : 0 ≤ J := by nlinarith
  have hS : G * ∑ l, ht (x l) ≤ N * J := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (x l) ≤ ∑ _l : Fin s ⊕ Fin r, J := Finset.sum_le_sum fun l _ => (hcon l).le
      _ = N * J := by simp [w902749]
  let i₀ : Fin s := ⟨0, hs⟩
  have hVl : ∀ l, ht (V i₀ l) ≤ G₁ * (v319926 c + ∑ l, ht (x l)) := by
    intro l
    have h := w362630 ((g + 1) ^ 3) F (𝓛.γ ⊕ (Fin s ⊕ Fin r)) (Sum.elim c x) (V i₀ l) (hV i₀ l)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr] at h
    rw [← w930473] at h
    calc ht (V i₀ l) ≤ _ := h
      _ = G₁ * (v319926 c + ∑ l, ht (x l)) := by unfold v319926; ring
  have w352298 : ∀ l, G * ht (V i₀ l / x l) ≤ (G₁ * (N + 1) + 1) * J := by
    intro l
    have h₁ := w879351 (V i₀ l) (x l)
    have h₂ := hVl l
    have h₃ := (hcon l).le
    calc G * ht (V i₀ l / x l) ≤ G * (G₁ * (v319926 c + ∑ l, ht (x l)) + ht (x l)) := by
          gcongr; linarith
      _ = G₁ * (G * v319926 c + G * ∑ l, ht (x l)) + G * ht (x l) := by ring
      _ ≤ G₁ * (J + N * J) + J := by gcongr
      _ = (G₁ * (N + 1) + 1) * J := by ring
  have hsum : G * ∑ l, ht (V i₀ l / x l) ≤ N * ((G₁ * (N + 1) + 1) * J) := by
    rw [Finset.mul_sum]
    calc ∑ l, G * ht (V i₀ l / x l) ≤ ∑ _l : Fin s ⊕ Fin r, (G₁ * (N + 1) + 1) * J :=
          Finset.sum_le_sum fun l _ => w352298 l
      _ = N * ((G₁ * (N + 1) + 1) * J) := by simp [w902749]
  have hB : (k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F) ≤ J := by
    have w297803 : G * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F) ≤
        (N * (G₁ * (N + 1) + 1) + 2) * J := by
      calc G * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F)
          = G * ∑ l, ht (V i₀ l / x l) + 2 * (G * w697787 F) := by ring
        _ ≤ N * ((G₁ * (N + 1) + 1) * J) + 2 * J := by gcongr
        _ = (N * (G₁ * (N + 1) + 1) + 2) * J := by ring
    have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    refine le_of_mul_le_mul_left ?_ w914767
    calc G * ((k : ℝ) * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F))
        = k * (G * (∑ l, ht (V i₀ l / x l) + 2 * w697787 F)) := by ring
      _ ≤ k * ((N * (G₁ * (N + 1) + 1) + 2) * J) := by gcongr
      _ = (k * (N * (G₁ * (N + 1) + 1) + 2)) * J := by ring
      _ ≤ G * J := by gcongr
  have w421561 : ∑ l, ht (V i₀ l / x l) + 2 * w697787 F ≤ J / k := by
    rw [le_div_iff₀ (by exact_mod_cast hk), mul_comm]
    exact hB
  obtain ⟨m, y, hm0, -, hy⟩ := w054748 F (Fin s ⊕ Fin r) Finset.univ fun l => V i₀ l / x l
  have w721131 : ∀ l, Matrix.vecMul (Pi.single i₀ (m : F)) V l / x l = (y l : F) := by
    intro l
    rw [Matrix.single_vecMul, (hy l (Finset.mem_univ _)).1]
    simp [Matrix.row, mul_div_assoc]
  refine ⟨Pi.single i₀ (m : F), ?_, ?_, ?_⟩
  · intro h
    apply hm0
    have h' := congr_fun h i₀
    simpa using h'
  · intro w
    refine ⟨0, by simp, fun l => ?_⟩
    rw [w721131, zero_mul, sub_zero]
    exact w109083 w _
  · intro w l
    rw [w721131]
    exact le_trans (w868878 w _)
      (Real.exp_le_exp.mpr (le_trans (hy l (Finset.mem_univ _)).2 w421561))

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V.v817492 w439130.w906888 w439130.v274497
open w351061 (ht)

private theorem w552000 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w488754 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ v319926 c := by
  unfold v319926
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w552000 (c j)]

private theorem w904142 (K : Type) [Field K] [NumberField K] : 0 ≤ w836812 K := by
  unfold w836812
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem w083531 (K : Type) [Field K] [NumberField K] : 0 ≤ w697787 K := by
  unfold w697787
  linarith [Real.log_natCast_nonneg (finrank ℚ K), w904142 K]

private theorem w994606 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem w351970 (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem w096368 : w075433 := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK w602375 hKW hT w948687 w513829
  refine ⟨(w351970 k K s y).trans (hT.trans (w602375.trans w948687)),
    hK.trans ((w994606 K).trans (hKW.trans w948687)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (w488754 c) (w083531 F))).trans w513829

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open Matrix

namespace w660634
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem w427331 (d : w329416 F s r) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (hx : ∀ l, d.x l ≠ 0) (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0)
    {C : Matrix (Fin s) (Fin s) F} (hC : C.det ≠ 0) (hν : d.ν = w587613 d.x V * C) :
    ((d.v761929 finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  have w150941 : ((d.v761929 finSumFinEquiv.symm s).submatrix finSumFinEquiv.symm id).submatrix
      finSumFinEquiv finSumFinEquiv = fromBlocks (diagonal (fun i => (d.x (.inl i))⁻¹) * C) 0
        (d.ν.submatrix Sum.inr id) 1 := by
    ext (a | m) (k | m')
    · simp [w329416.v761929, hν, w587613, Matrix.mul_apply, hV, diagonal_apply, div_eq_inv_mul]
    · simp [w329416.v761929]
    · simp [w329416.v761929]
    · simp [w329416.v761929, one_apply]
  rw [← det_submatrix_equiv_self finSumFinEquiv, w150941, det_fromBlocks_zero₁₂, det_one, mul_one,
    det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hx _)) hC

theorem w537432 (d : w329416 F s r) {j : ℕ} (hj : j < s)
    {π : Fin (s + r) → Fin s ⊕ Fin r}
    (hπ : ((d.v761929 π (j + 1)).submatrix finSumFinEquiv.symm id).det ≠ 0) :
    ∃ π' : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.v761929 π' j).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
  set A := (d.v761929 π (j + 1)).submatrix finSumFinEquiv.symm id with hA
  set k : Fin (s + r) := ⟨j, by omega⟩ with hk
  obtain ⟨i, hi⟩ : ∃ i, A.adjugate k i ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    have h0 : A.adjugate.det = 0 := det_eq_zero_of_row_eq_zero k h
    rw [det_adjugate] at h0
    exact hπ (pow_eq_zero_iff'.mp h0).1
  refine ⟨Function.update π k (finSumFinEquiv.symm i), ?_⟩
  have hcol : (d.v761929 (Function.update π k (finSumFinEquiv.symm i)) j).submatrix
      finSumFinEquiv.symm id = A.updateCol k (Pi.single i 1) := by
    ext a c
    by_cases hc : c = k
    · subst hc
      simp [hk, w329416.v761929, Pi.single_apply]
    · have hiff : ((c : ℕ) < j ∧ (c : ℕ) < s) ↔ ((c : ℕ) < j + 1 ∧ (c : ℕ) < s) := by
        have : (c : ℕ) ≠ j := fun h => hc (Fin.ext h)
        omega
      simp only [hA, submatrix_apply, w329416.v761929, updateCol_ne hc,
        Function.update_of_ne hc, id, hiff]
  rw [hcol, ← cramer_apply, cramer_eq_adjugate_mulVec, mulVec_single_one]
  simpa using hi

end w660634

open w660634 in
theorem w679656 : w660634 := by
  intro F _ _ s r d V hx hV ⟨C, hC, hν⟩
  have key : ∀ t ≤ s, ∃ π : Fin (s + r) → Fin s ⊕ Fin r,
      ((d.v761929 π (s - t)).submatrix finSumFinEquiv.symm id).det ≠ 0 := by
    intro t
    induction t with
    | zero => intro _; exact ⟨_, by simpa using w427331 d V hx hV hC hν⟩
    | succ t ih =>
      intro ht
      obtain ⟨π, hπ⟩ := ih (by omega)
      rw [show s - t = s - (t + 1) + 1 by omega] at hπ
      exact w537432 d (by omega) hπ
  choose π hπ using key
  refine ⟨fun j => if h : j ≤ s then π (s - j) (Nat.sub_le s j) else finSumFinEquiv.symm,
    fun j => ?_⟩
  have hj : (j : ℕ) ≤ s := Nat.lt_succ_iff.mp j.isLt
  simp only [hj, ↓reduceDIte]
  have h := hπ (s - j) (Nat.sub_le s j)
  rwa [Nat.sub_sub_self hj] at h

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField w439130.v274497 w439130.v274497.w434779

namespace w735159
variable {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]

def w211331 (i₀ : ι) (e : ι → ℤ) (u : F) : Matrix ι ι F :=
  Matrix.updateCol 1 i₀ fun l => if l = i₀ then u / e i₀ else -(e l : F) / e i₀

theorem w765953 (i₀ : ι) (a t : ι → F) (l : ι) :
    (Matrix.updateCol (1 : Matrix ι ι F) i₀ a).mulVec t l =
        (if l = i₀ then 0 else t l) + a l * t i₀ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.updateCol_apply, Matrix.one_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_congr rfl (g := fun k => if l = k then t k else 0) fun k hk => by
      simp [Finset.ne_of_mem_erase hk], Finset.sum_ite_eq]
  by_cases h : l = i₀ <;> simp [h, add_comm]

theorem w042962 {i₀ : ι} {e : ι → ℤ} {u : F} (he : (e i₀ : F) ≠ 0) (hu : u ≠ 0) :
    Matrix.updateCol (1 : Matrix ι ι F) i₀ (fun l => (e l : F) / u) * w211331 i₀ e u = 1 := by
  ext i j
  change (Matrix.updateCol (1 : Matrix ι ι F) i₀ _).mulVec (fun k => w211331 i₀ e u k j) i = _
  rw [w765953]
  by_cases hj : j = i₀
  · subst hj
    by_cases hi : i = j
    · subst hi
      simp [w211331]
      field_simp
    · simp [w211331, hi]
      field_simp
      ring
  · have hj' : i₀ ≠ j := Ne.symm hj
    by_cases hi : i = i₀ <;> simp [w211331, hi, hj, hj', Matrix.one_apply]

variable [NumberField F]

theorem w066891 {w : FinitePlace F} {y u : F} {k : ℤ} (hy : y ≠ 0) (hu : u ≠ 0)
    (w074567 : order w u = 1) (h₁ : w (y * u ^ (-k)) ≤ 1) (h₂ : w (u ^ k / y) ≤ 1) : order w y = k := by
  have hL := w719291 w
  have w978985 : 0 < w y := FinitePlace.pos_iff.2 hy
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  rw [map_mul, map_zpow₀] at h₁
  rw [map_div₀, map_zpow₀] at h₂
  have a₁ := Real.log_nonpos (by positivity) h₁
  have a₂ := Real.log_nonpos (by positivity) h₂
  rw [Real.log_mul w978985.ne' (by positivity), Real.log_zpow, w105172 w hy, w105172 w hu, w074567] at a₁
  rw [Real.log_div (by positivity) w978985.ne', Real.log_zpow, w105172 w hy, w105172 w hu, w074567] at a₂
  push_cast at a₁ a₂
  have b₁ : (k : ℝ) ≤ order w y := le_of_mul_le_mul_right (by linarith) hL
  have b₂ : (order w y : ℝ) ≤ k := le_of_mul_le_mul_right (by linarith) hL
  exact_mod_cast le_antisymm b₂ b₁

theorem w844546 {w : FinitePlace F} {u : F} (hu : u ≠ 0) (w074567 : order w u = 1) :
    w u = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  have pu : 0 < w u := FinitePlace.pos_iff.2 hu
  have w069785 : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) :=
    Nat.cast_pos.2 (lt_trans one_pos (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have h := w105172 w hu
  rw [w074567, Int.cast_one, one_mul, w724445, ← Real.log_inv] at h
  exact Real.log_injOn_pos pu (inv_pos.2 w069785) h

end w735159
open w735159

theorem w055131 : w735159 := by
  intro F ι _ _ _ _ K D W x J u w568087 κ₁ S hx hK w
  obtain ⟨hu, -, h₁, -⟩ := hK
  obtain ⟨⟨-, -, w068746⟩, -, hS, huw, w354342, w313712⟩ := h₁ w
  have w407711 := (hu false).1
  by_cases hk : (κ₁ w).kind = 1
  · have he : ((κ₁ w).e (κ₁ w).i₀ : F) ≠ 0 := Int.cast_ne_zero.2 (w068746 hk)
    obtain ⟨w074567, hwe⟩ := w313712 hk
    have hM := w042962 he w407711
    show (w633279 (κ₁ w) (u false)).det ≠ 0 ∧ _
    simp only [w633279, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM]
    refine ⟨?_, fun i l => ?_, fun hw => absurd (hS hw) (by simp [hk]), fun v w573381 => ?_⟩
    · exact right_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hM, Matrix.det_one])
    · simp only [w211331, Matrix.updateCol_apply]
      split_ifs with hl hi
      · rw [map_div₀, hwe, div_one]
        exact huw
      · rw [show -((κ₁ w).e i : F) = ((-(κ₁ w).e i : ℤ) :
            F) by push_cast; rfl, map_div₀, hwe, div_one]
        exact w562421 w _
      · rw [Matrix.one_apply]
        split_ifs <;> simp
    · set y : ι → F := fun l => v l / x l
      set t := (w211331 (κ₁ w).i₀ (κ₁ w).e (u false)).mulVec y
      have hy : ∀ l, y l = (if l = (κ₁ w).i₀ then 0 else t l) + (κ₁ w).e l / u false * t
          (κ₁ w).i₀ := by
        intro l
        rw [← w765953 (κ₁ w).i₀ (fun l => ((κ₁ w).e l : F) / u false) t l]
        simp only [t, Matrix.mulVec_mulVec, hM, Matrix.one_mulVec]
      refine ⟨t (κ₁ w).i₀ / u false, ?_, fun l => ?_⟩
      · rw [map_div₀, w844546 w407711 w074567, div_inv_eq_mul]
        exact le_trans (mul_le_mul_of_nonneg_right (w573381 _) (Nat.cast_nonneg _)) (one_mul _).le
      · have ho : order w (x l) = (κ₁ w).e l :=
          w066891 (hx l) w407711 w074567 (w354342 l).1 (by simpa [hk] using (w354342 l).2)
        rw [ho]
        change w (y l - _) ≤ 1
        rw [hy l, show ∀ a b c d : F, a + b / c * d - d / c * b = a by intros; ring]
        split_ifs
        · simp
        · exact w573381 l
  · have h1 : w633279 (κ₁ w) (u false) = 1 := by simp [w633279, hk]
    simp only [h1]
    refine ⟨by simp, fun i l => ?_, fun _ => trivial, fun v w573381 =>
        ⟨0, by simp, fun l => by simpa using w573381 l⟩⟩
    rw [Matrix.one_apply]
    split_ifs <;> simp

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.v274497
open w351061 (ht)

theorem w851720 : w860843 := by
  intro w890221 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w552858, -, -, -, -, hK, -, -, ht₀⟩ := hP
  have w353262 : ∀ κ, κ.w225876 d.W → ∀ τ, ch.shape (ch.cls κ τ) = κ :=
    fun κ hκ τ => (hC.2.1 κ hκ τ).1
  have hsum := w890221 F (Fin s ⊕ Fin r) φ d.K d.D d.W d.x d.J d.u d.w568087 d.κ₁ S ch.shape
    (d.w546580 ch) (d.w074855 ch) ch.l₁ e d.t w552858.ne_zero hK
    (fun w => w353262 _ (hK.2.1 w).1 _) (fun w => w353262 _ (hK.2.2.1 w).1 _)
  have w513829 : d.J ≤ (d.t : ℝ) * ht (d.x ch.l₁) := by
    rw [ht₀]; exact hC.2.2.2
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  calc finrank ℚ F * d.J ≤ finrank ℚ F * ((d.t : ℝ) * ht (d.x ch.l₁)) :=
        mul_le_mul_of_nonneg_left w513829 hd
    _ = finrank ℚ F * d.t * ht (d.x ch.l₁) := by ring
    _ ≤ _ := hsum

end w439130.w078010

end
