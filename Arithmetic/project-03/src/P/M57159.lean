module
public import P.M83363
public import P.M36008
public import P.M35996

public section

namespace w387988.w623502

open Polynomial w387988.w113691 w387988.w897473 w387988.w295499 w387988.w233111 w439130.V.w618655

theorem w738035 :
    w405496 (X ^ 2 - C X : ℚ[X][X]) ![((1 : ℚ), (1 : ℚ)), (4, 2)] := by
  have w795580 : (X ^ 2 - C X : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have w585416 : ∀ x : ℚ, x ≠ 0 → w756882 (X ^ 2 - C X : ℚ[X][X]) x := fun x hx => by
    have w428092 : (X ^ 2 - C X : ℚ[X][X]).map (evalRingHom x) = X ^ 2 - C x := by simp
    rw [w756882, w428092, w795580]
    exact ⟨natDegree_X_pow_sub_C, separable_X_pow_sub_C x (by norm_num) hx⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨by simp [evalEval_pow, evalEval_C], w585416 _ (by norm_num)⟩
    · exact ⟨by simp [evalEval_pow, evalEval_C]; norm_num, w585416 _ (by norm_num)⟩
  · fin_cases i <;> fin_cases j <;> simp_all [evalEval_pow, evalEval_C] <;> norm_num

theorem w911438.mono {N N' : ℕ} (h : w911438 N) (hN : N ≤ N') :
    w911438 N' := fun S hS hlt =>
  h S hS (lt_of_le_of_lt (by exact_mod_cast hN) hlt)

theorem w457166.mono {N N' : ℕ} (h : w457166 N) (hN : N ≤ N') :
    w457166 N' := fun S hS h₃ h₄ =>
  (h S hS h₃ h₄).trans (by exact_mod_cast hN)

structure w285726 : Prop where
  w946033 : ∀ B m t R C : ℕ, B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 →
    w891021 (m ^ 2) 2 t R C → w133848 B (m ^ 2) (2 * m) R (C + 10)
  w261086 : ∀ B M n R C : ℕ, w133848 B M n R C → w391739 B n (w666636 M R C)
  w375612 : ∀ n d U : ℕ, w541641 (4 * (4 * n + 1) ^ 3) d U →
    w390786 n d (w806049 n U)
  cluster : ∀ B n N N' : ℕ, w391739 B n N → w390786 n 2 N' →
    w357445 B (N + 2 * n * (B + N') + 1)
  w817902 : ∀ B : ℕ, w254601 B → w847585 (B + 2)
  w284285 : ∀ B N : ℕ, w357445 B N → w847585 B → w911438 (B + N + 1)
  w225906 : ∀ N : ℕ, w911438 N → w457166 (N + 7)

theorem w285726.w321093 (h : w285726) {R C : ℕ → ℕ → ℕ} {U : ℕ → ℕ} {B : ℕ}
    (hE : ∀ M t, 0 < M → w891021 M 2 t (R M t) (C M t))
    (hU : ∀ c, w541641 c 2 (U c)) (hB : w254601 B) :
    w911438 (w946203 R C U B) := by
  have hm : 10200 ≤ w299426 (B + 2) := Nat.le_add_left _ _
  have hlt : B + 2 < w299426 (B + 2) ^ 2 :=
    lt_of_lt_of_le (by simp [w299426]) (Nat.le_self_pow two_ne_zero _)
  exact h.w284285 _ _ (h.cluster _ _ _ _ (h.w261086 _ _ _ _ _ (h.w946033 _ _ _ _ _ hlt hm
    (Nat.le_succ _) (hE _ _ (by omega)))) (h.w375612 _ _ _ (hU _))) (h.w817902 B hB)

theorem w527582 (h : w301606) (c d : ℕ) : ∃ U, w541641 c d U := by
  choose! U hU using fun g (hg : 2 ≤ g) => h g hg d
  refine ⟨∑ g ∈ Finset.range (c + 1), U g, fun F _ _ hF K _ _ hK h₂ hc => ?_⟩
  refine (hU _ h₂ F hF K hK rfl).trans ?_
  exact_mod_cast Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))

theorem w285726.w562623 (h : w285726) (w706694 : w409372)
    (w681546 : ∀ M d t n C : ℕ, w902169 M ((4 * M + 3) * (t + 1)) d t n C →
      w891021 M d t (n + M) (4 * M ^ 2 + C)) : w295499.v918386 := by
  intro hP hH hU
  choose n C w929843 using fun M t => w706694 hP M ((4 * M + 3) * (t + 1)) 2 t
  choose U hU using fun c => w527582 hU c 2
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  have key := h.w321093 (fun M t _ => w681546 M 2 t _ _ (w929843 M t)) hU
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq
  exact ⟨⟨_, key⟩, ⟨_, h.w225906 _ key⟩⟩

theorem w466097 {G : ℕ → ℕ} (h : w767388 G) : w324887 G + 7 ≤ G^[90] 0 := by
  have num : ∀ {i n : ℕ}, n ≤ 10 ^ 9 → 3 ≤ i → n ≤ G^[i] 0 := fun hn hi =>
    h.up (hn.trans (h.w001703 0)) hi
  have hB : G 7 + 2 ≤ G^[5] 0 := h.v707039 (h.v073861 (num (by norm_num) le_rfl))
    (num (by norm_num) (by norm_num))
  have hm : w299426 (G 7 + 2) ≤ G^[6] 0 := h.v707039 hB (num (by norm_num) (by norm_num))
  unfold w324887 w946203 w054618 w666636 w806049 w532846
    w738265 w335829
  beta_reduce
  generalize w299426 (G 7 + 2) = m at hm
  generalize G 7 + 2 = B at hB
  repeat' first
    | (with_reducible apply h.up hm; omega) | (with_reducible apply h.up hB; omega)
    | (apply num <;> omega)
    | with_reducible first | apply h.v707039 | apply h.v904578 | apply h.v049081 | apply h.v073861

theorem w285726.w849515 (h : w285726) (w681546 : w259447)
    (w987488 : ∀ G : ℕ → ℕ, w174758 G → w254601 (G 7)) {G : ℕ → ℕ}
    (hG : Monotone G) (hF : w607234 G) (hD : w101778 G)
    (hP : w174758 G) :
    w911438 (w324887 G) ∧ w457166 (w324887 G + 7) := by
  have key : w911438 (w324887 G) :=
    h.w321093 (fun M t hM => w681546 G M t hM hF)
      (fun c F _ _ hF K _ _ hK h₂ hc => (hD F K hK h₂).trans
        (by exact_mod_cast hG (by omega))) (w987488 G hP)
  exact ⟨key, h.w225906 _ key⟩

theorem w285726.v780606 (h : w285726) (w681546 : w259447)
    (w987488 : ∀ G : ℕ → ℕ, w174758 G → w254601 (G 7)) {G G' : ℕ → ℕ}
    (hL : Lift G G') (hF : w607234 G) (hD : w101778 G)
    (hP : w174758 G) :
    w295499.w911438 (G' 0) ∧ w295499.w457166 (G' 0) := by
  obtain ⟨h₁, h₂⟩ := h.w849515 w681546 w987488 hL.1.1 hF hD hP
  have hle := (hL.1.up (w466097 hL.1) (by norm_num)).trans (hL.2 0)
  exact ⟨h₁.mono (by omega), h₂.mono hle⟩

theorem w285726.w671944 (h : w285726) (w681546 : w259447)
    (w987488 : ∀ G : ℕ → ℕ, w174758 G → w254601 (G 7)) :
    w295499.w602133 := fun _ _ w513829 hF hD hP =>
  h.v780606 w681546 w987488
    ⟨w513829.1, fun b => (w513829.1.w519721 (w513829.1.w877084 99 b |>.trans' (by omega))).trans
      (w513829.2 b)⟩ hF hD hP

end w387988.w623502
