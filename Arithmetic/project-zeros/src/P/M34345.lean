module
public import P.M37875
public import P.M19127
public import P.M17947
public import P.M47759
public import P.M44585
public import P.M59505

@[expose] public section

noncomputable section

namespace w920300.w403676.v774328.w175802

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466

variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w711432 {z : M.F} {w669257 : ℕ} (hz : w327685 z w669257) {a : ℝ} (ha : (w669257 : ℝ) + 1 ≤ a) :
    z.step a = ⊥ := by
  have h := z.anti ha
  rw [hz.2.2] at h
  exact le_bot_iff.1 h

theorem w903855 {z : M.F} {w669257 : ℕ} (hz : w327685 z w669257) {a : ℝ} (ha : a ≤ -(w669257 : ℝ)) :
    z.step a = ⊤ := by
  have h := z.anti ha
  rw [hz.2.1] at h
  exact top_le_iff.1 h

theorem w026456 (z : M.F) (w669257 q : ℕ) (a : ℝ) :
    (w459726 (z.v933416 w669257) q).step a = w264436 fun i : Fin q => z.step (a - (i : ℕ) - w669257) := by
  rw [w894653]
  congr 1

theorem w161923 (k e q : ℕ) (y : Fin e → M.W) (i : Fin q) :
    v089970 M.W (w165934 ((X : K[X]) ^ k) e q) y i =
      if h : k ≤ (i : ℕ) ∧ (i : ℕ) - k < e then y ⟨(i : ℕ) - k, h.2⟩ else 0 := by
  rw [w830422]
  simp only [w165934, ← pow_add, coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - k, h.2⟩]
    · rw [if_pos (by simp only; omega), one_smul]
    · intro j _ hj
      rw [if_neg, zero_smul]
      intro hij
      apply hj
      ext
      simp only
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, zero_smul]
    intro hij
    exact h ⟨by omega, by have := j.isLt; omega⟩

theorem w522286 {S : M.Sub Unit} (hS : S = ⊥) {w : M.W} (hw : (fun _ : Unit => w) ∈ S.1) :
    w = 0 := by
  subst hS
  exact congrFun (v747052.Sub.v860310.1 hw) ()

theorem w005511 {z : M.F} {w669257 : ℕ} (hz : w327685 z w669257) {q c : ℕ} (hc : 2 * w669257 ≤ c) (w173639 : c ≤ q) :
    (w459726 (z.v933416 w669257) q).step (c : ℝ) = w223023 q w669257 (c - 2 * w669257) (w022620 z w669257) := by
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 * w669257 := ⟨c - 2 * w669257, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold w223023 w022620
  rw [w026456, w894653]
  apply v747052.Sub.w998530
  intro x
  rw [w904492.w380618, v747052.Sub.v041526]
  constructor
  · intro hx
    refine ⟨v089970 M.W (w165934 ((X : K[X]) ^ k) (2 * w669257) q)
      (fun j => if h : k + (j : ℕ) < q then x ⟨k + j, h⟩ else 0), ?_,
      fun i => if k + 2 * w669257 ≤ (i : ℕ) then x i else 0, ?_, ?_⟩
    · refine Submodule.mem_map_of_mem ((w904492.w380618 _ _).2 fun j => ?_)
      have h : k + (j : ℕ) < q := by have := j.isLt; omega
      have hj := hx ⟨k + j, h⟩
      have e : ((k + 2 * w669257 : ℕ) : ℝ) - (((⟨k + j, h⟩ : Fin q) : ℕ) : ℝ) - w669257 = w669257 - ((j : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e] at hj
      simpa only [dif_pos h] using hj
    · rw [w904492.w380618]
      intro i
      by_cases hi : k + 2 * w669257 ≤ (i : ℕ)
      · have hle : ((k + 2 * w669257 : ℕ) : ℝ) - ((i : ℕ) : ℝ) ≤ 0 := by
          have : ((k + 2 * w669257 : ℕ) : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi
          linarith
        rw [w560912.w767154, if_pos hle]
        exact v747052.Sub.v900321 _
      · simp only [if_neg hi]
        exact Submodule.zero_mem _
    · funext i
      rw [Pi.add_apply, w161923]
      by_cases hi : k + 2 * w669257 ≤ (i : ℕ)
      · rw [dif_neg (by omega), if_pos hi, zero_add]
      · rw [if_neg hi, add_zero]
        by_cases hk : k ≤ (i : ℕ)
        · rw [dif_pos ⟨hk, by omega⟩, dif_pos (by omega)]
          congr 1
          ext
          simp only
          omega
        · rw [dif_neg (by omega)]
          refine (w522286 (w711432 hz ?_) (hx i)).symm
          have : ((i : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (i : ℕ) + 1 ≤ k)
          push_cast
          linarith
  · rintro ⟨u, hu, w, hw, rfl⟩ i
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hu
    rw [w904492.w380618] at hy hw
    have hsplit : (fun _ : Unit => (v089970 M.W (w165934 ((X : K[X]) ^ k) (2 * w669257) q) y + w) i) =
        (fun _ : Unit => v089970 M.W (w165934 ((X : K[X]) ^ k) (2 * w669257) q) y i) + fun _ : Unit => w i := rfl
    rw [hsplit]
    refine Submodule.add_mem _ ?_ ?_
    · rw [w161923]
      split_ifs with h
      · have w931535 := hy ⟨(i : ℕ) - k, h.2⟩
        have e : (w669257 : ℝ) - (((⟨(i : ℕ) - k, h.2⟩ : Fin (2 * w669257)) : ℕ) : ℝ) =
            ((k + 2 * w669257 : ℕ) : ℝ) - ((i : ℕ) : ℝ) - w669257 := by
          simp only [Nat.cast_sub h.1]
          push_cast
          ring
        rw [e] at w931535
        exact w931535
      · exact Submodule.zero_mem _
    · have hle : (0 : M.F).step (((k + 2 * w669257 : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ≤
          z.step (((k + 2 * w669257 : ℕ) : ℝ) - ((i : ℕ) : ℝ) - w669257) := by
        rw [w560912.w767154]
        split_ifs with h0
        · rw [w903855 hz (by linarith)]
        · exact bot_le
      exact v747052.Sub.w432579.1 hle _ (hw i)

theorem w590277 {z : M.F} {w669257 : ℕ} (hz : w327685 z w669257) (q : ℕ) (a : ℝ) :
    (w459726 (z.v933416 w669257) q).step a = (w459726 (z.v933416 w669257) q).step ((⌈a⌉ : ℤ) : ℝ) := by
  rw [w026456, w026456]
  congr 1
  funext i
  rw [hz.1 (a - ((i : ℕ) : ℝ) - w669257), hz.1 (((⌈a⌉ : ℤ) : ℝ) - ((i : ℕ) : ℝ) - w669257)]
  simp only [Int.ceil_sub_natCast, Int.ceil_intCast]

end w920300.w403676.v774328.w175802
