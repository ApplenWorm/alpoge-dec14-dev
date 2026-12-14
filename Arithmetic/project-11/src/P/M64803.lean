import P.M81703
import P.M19416
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem w350828 (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : w820413 x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have w713276 : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) w713276

omit [NumberField K] in
private theorem w937294 (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : w820413 x) (r : Fin (n + 1)) :
    w865166 n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : w865166 (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [w865166, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (w350828 hn hx 0)
  | succ k =>
    have e : w865166 (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [w865166, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact w350828 hn hx _

private theorem w906171 :
    w107569 (fun r j => ((1 : ℕ) : K) * w865166 (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + w224273 (w865166 (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold w865166
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

theorem w239715 : w329151 := by
  intro G C₃ C₇ w694788 hMin hMk w902584 hSP w060308 hSub n d t hn K _ _ hd x hs w867565 hA T w254510 w461042 hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    w350828 hn w867565 (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases w847313 G C₃ C₇ (fun _ _ _ => 0) w694788 hMin hMk w902584 hSP w060308 hn hd
      (w865166 n) (fun _ => 1) (fun _ => Nat.one_pos) w906171 (fun _ => by simp)
      T w254510 w461042 hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (w937294 hn hs w867565 r)
  · exact absurd w867565 (hSub n K U hU x hs hyU)
  · exact h

end w403962.w560503
