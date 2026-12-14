import P.M94889
import P.M63507

open Equiv w439130.w705092.Order w439130.w705092.v256363 w439130.w705092.v256363.w438592.v050344.w178073

namespace w439130.w705092.w494574.w459383

section Parity
variable {d : ℕ}

private def w104158 (p : Fin d) : Order.v895175 d →* Multiplicative (ZMod 2) :=
  PresentedGroup.toGroup (f := fun i => if i = p then Multiplicative.ofAdd 1 else 1) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem w941052 (p i : Fin d) :
    w104158 p (gen i) = if i = p then Multiplicative.ofAdd 1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem w723696 {p : Fin d} {S : Finset (Fin d)} (hp : p ∉ S) {g : Order.v895175 d}
    (hg : g ∈ v121055 S) : w104158 p g = 1 := by
  have hle : v121055 S ≤ (w104158 p).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, rfl⟩
    have hip : i ≠ p := by rintro rfl; exact hp hi
    simp [w941052, hip]
  exact hle hg

private theorem w123961 (l : List (Fin d)) : v333374 l ∈ v121055 l.toFinset := by
  unfold v333374
  apply Subgroup.list_prod_mem (K := v121055 l.toFinset)
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using hi, rfl⟩

end Parity

section Paths
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

private theorem w404283 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) {p : Fin (d + 2)}
    {l : List (Fin (d + 2))} (hp : p ∉ l) (y : V) : w104158 p (v809484 ε y (v333374 l)) = 1 :=
  w723696 (by simpa using hp)
    (((hW d V ε y).2.2.2.2 (v333374 l)).2.2.2.2.2 _ (w123961 l)).1

private theorem w721543 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (w : V) {z : ℤ}
    (hz : z ≠ 0) (h : v809484 ε w (v394181 Finset.univ ^ z) = 1) : v556251 ε Finset.univ w := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · refine ⟨(-z).toNat, by omega, ?_⟩
    have hd : v380217 ε w (v394181 Finset.univ ^ z) = w := by rw [← w820642 hW, h, w009401 hW]
    have h1 := w506099 hW ε w (v394181 Finset.univ ^ z) (v394181 Finset.univ ^ (-z))
    rw [← zpow_add, add_neg_cancel, zpow_zero, w382289 hW, h, hd, one_mul] at h1
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h1.symm
  · refine ⟨z.toNat, by omega, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    exact h

private theorem w615051 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (g δ : Order.v895175 (d + 2))
    (h : ∀ x, ∃ m : ℤ, v809484 ε x g = v809484 ε x (δ ^ m)) (x : V) (n : ℕ) :
    ∃ M : ℤ, v809484 ε x (g ^ n) = v809484 ε x (δ ^ M) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    obtain ⟨m, hm⟩ := h (v380217 ε x (g ^ n))
    have hd : v380217 ε x (g ^ n) = v380217 ε x (δ ^ M) := by
      rw [← w820642 hW ε x (g ^ n), hM, w820642 hW]
    refine ⟨M + m, ?_⟩
    rw [pow_succ, w506099 hW, hM, hm, hd, zpow_add, w506099 hW ε x (δ ^ M)]

end Paths

theorem w803601 : w981532 := by
  intro w395860 erase d D V _ _ j ε ε' w855606 col v hcyc hnc hcol H
  have hW := w395860.w631696
  obtain ⟨π, σ, -, -, w005232, w573381⟩ := erase d D V j ε ε' w855606
  have w432491 : π (v394181 (Finset.univ : Finset (Fin (D + 2)))) = v394181 (Finset.univ : Finset (Fin (d + 2))) := by
    rw [w005232]; congr 1; ext; simp
  have w519863 : ∀ x g, v380217 ε' x g = v380217 ε x (π g) := fun x g => ((w573381 x).1 g).1.symm
  have w450383 : ∀ x g, π (v809484 ε' x g) = v809484 ε x (π g) := fun x g => ((w573381 x).1 g).2.symm
  refine ⟨fun n t hoff => ?_, fun p hp => ?_⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℤ, v809484 ε' v (v394181 Finset.univ ^ n * v394181 {q | col q ≤ t}) =
        v809484 ε' v (v394181 Finset.univ ^ z) := by
      have h := H n t
      simp only [w932892, not_forall, not_not] at h
      exact h
    apply hoff z
    have hπ : π (v394181 Finset.univ ^ n * v394181 {q | col q ≤ t}) =
        v394181 Finset.univ ^ n * v394181 {i | col (j i) ≤ t} := by
      rw [map_mul, map_pow, w432491, w005232]; congr 2; ext; simp
    rw [← hπ, ← w450383, hz, w450383, map_zpow, w432491]
  · by_contra w264725
    push Not at w264725
    have w720339 : π (v394181 ({q | col q = col p} : Finset (Fin (D + 2)))) = v394181 {i | col (j i) = col p} := by
      rw [w005232]; congr 1; ext; simp
    have w907166 : ∀ n t : ℕ, ∃ z : ℤ, v809484 ε' v (v394181 Finset.univ ^ n * v394181 {q | col q < t}) =
        v809484 ε' v (v394181 Finset.univ ^ z) := by
      intro n t
      cases t with
      | zero =>
        refine ⟨n, ?_⟩
        have he : ({q | col q < 0} : Finset (Fin (D + 2))) = ∅ := by ext; simp
        rw [he, w277734, mul_one, zpow_natCast]
      | succ k =>
        have he : (v394181 {q | col q < k + 1} : Order.v895175 (D + 2)) = v394181 {q | col q ≤ k} := by
          congr 1; ext; simp
        have h := H n k
        simp only [w932892, not_forall, not_not] at h
        rw [he]
        exact h
    have w150941 : ∀ x, ∃ m : ℤ, v809484 ε' x (v394181 ({q | col q = col p} : Finset (Fin (D + 2)))) =
        v809484 ε' x (v394181 Finset.univ ^ m) := by
      intro x
      obtain ⟨n, hn⟩ := hcyc v (v380217 ε' x (v394181 ({q | col q < col p} : Finset (Fin (D + 2))))⁻¹)
      have hx : v380217 ε' v (v394181 Finset.univ ^ n * v394181 ({q | col q < col p} : Finset (Fin (D + 2)))) = x := by
        rw [w706852 hW, w519863 v (v394181 Finset.univ ^ n), map_pow, w432491, hn, ← w706852 hW, inv_mul_cancel,
          w009401 hW]
      obtain ⟨w617143, h1⟩ := w907166 n (col p)
      obtain ⟨w020316, h2⟩ := w907166 n (col p + 1)
      rw [w752731 hcol, ← mul_assoc, w506099 hW, hx, h1] at h2
      have w110546 : v380217 ε' v (v394181 Finset.univ ^ w617143) = x := by
        rw [← w820642 hW, ← h1, w820642 hW, hx]
      refine ⟨w020316 - w617143, mul_left_cancel (h2.trans ?_)⟩
      rw [← w110546, ← w506099 hW, ← zpow_add, add_sub_cancel]
    obtain ⟨u, hu⟩ : ∃ u, Sym2.diag u = ε' p := ⟨_, Sym2.diag_diagElem (w855606.2 p hp)⟩
    obtain ⟨s, t, hst⟩ := List.append_of_mem (a := p)
      (l := (List.finRange (D + 2)).filter (· ∈ ({q | col q = col p} : Finset (Fin (D + 2))))) (by simp)
    have hnd : (s ++ p :: t).Nodup := hst ▸ (List.nodup_finRange _).filter _
    rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
    have hC : v394181 ({q | col q = col p} : Finset (Fin (D + 2))) = v333374 s * gen p * v333374 t := by
      unfold v394181
      rw [hst]
      simp [v333374, List.prod_append, mul_assoc]
    have w484628 : ∀ y, w104158 p (v809484 ε' y (v394181 ({q | col q = col p} : Finset (Fin (D + 2))))) =
        if v380217 ε' y (v333374 s) = u then Multiplicative.ofAdd 1 else 1 := by
      intro y
      rw [hC, w506099 hW, w506099 hW, map_mul, map_mul, w404283 hW ε' hnd.1.1,
        w404283 hW ε' hnd.1.2, one_mul, mul_one, ((hW D V ε' _).2.2.2.1 p).2, ← hu]
      by_cases h : v380217 ε' y (v333374 s) = u
      · simp [h, Sym2.diag, w941052]
      · simp [h, Sym2.diag]
    obtain ⟨w₀, hw₀⟩ : ∃ w₀, v380217 ε' w₀ (v333374 s) = u :=
      ⟨v380217 ε' u (v333374 s)⁻¹, by rw [← w706852 hW, inv_mul_cancel, w009401 hW]⟩
    obtain ⟨K, hK, w184301⟩ := w264725 w₀
    have w243701 : v380217 ε w₀ (v394181 {i | col (j i) = col p} ^ K) = w₀ := by
      rw [← w820642 hW, w184301, w009401 hW]
    classical
    have w596202 : ∃ n, 0 < n ∧ v380217 ε' w₀ (v394181 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n) = w₀ :=
      ⟨K, hK, by rw [w519863, map_pow, w720339, w243701]⟩
    have hodd : ∀ n, 0 < n → n ≤ Nat.find w596202 →
        w104158 p (v809484 ε' w₀ (v394181 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) =
          Multiplicative.ofAdd 1 := by
      intro n hn hle
      induction n with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [pow_one, w484628]
          simp [hw₀]
        · have w713276 : v380217 ε' (v380217 ε' w₀ (v394181 ({q | col q = col p} : Finset (Fin (D + 2))) ^ n)) (v333374 s) ≠ u :=
            fun heq => Nat.find_min w596202 (show n < Nat.find w596202 by omega)
              ⟨hpos, (w075462 hW ε' (v333374 s)).injective (heq.trans hw₀.symm)⟩
          rw [pow_succ, w506099 hW, map_mul, ih hpos (by omega), w484628]
          simp [w713276]
    obtain ⟨hℓ, w798715⟩ := Nat.find_spec w596202
    obtain ⟨M, hM⟩ := w615051 hW ε' _ _ w150941 w₀ (Nat.find w596202)
    have hE : v809484 ε w₀ (v394181 {i | col (j i) = col p} ^ Nat.find w596202) =
        v809484 ε w₀ (v394181 Finset.univ ^ M) := by
      rw [← w720339, ← map_pow, ← w450383, hM, w450383, map_zpow, w432491]
    have w177687 : v380217 ε w₀ (v394181 {i | col (j i) = col p} ^ Nat.find w596202) = w₀ := by
      rw [← w720339, ← map_pow, ← w519863, w798715]
    have hdU : v380217 ε w₀ (v394181 Finset.univ ^ M) = w₀ := by
      rw [← w820642 hW, ← hE, w820642 hW, w177687]
    have w315479 : v809484 ε w₀ (v394181 Finset.univ ^ (M * K)) = 1 := by
      calc v809484 ε w₀ (v394181 Finset.univ ^ (M * K)) = v809484 ε w₀ ((v394181 Finset.univ ^ M) ^ K) := by
            rw [zpow_mul, zpow_natCast]
        _ = v809484 ε w₀ (v394181 {i | col (j i) = col p} ^ Nat.find w596202) ^ K := by
            rw [w543914 hW ε _ w₀ hdU, hE]
        _ = v809484 ε w₀ ((v394181 {i | col (j i) = col p} ^ K) ^ Nat.find w596202) := by
            rw [← w543914 hW ε _ w₀ w177687, ← pow_mul, ← pow_mul, mul_comm]
        _ = 1 := by rw [w543914 hW ε _ w₀ w243701, w184301, one_pow]
    have w646646 : M = 0 := by
      by_contra w646646
      exact w794508 hW ⟨fun i => (w855606.1 i).2, hcyc⟩ hnc w₀
        (w721543 hW ε w₀ (mul_ne_zero w646646 (by exact_mod_cast hK.ne')) w315479)
    have h1 := hodd _ hℓ le_rfl
    rw [hM, w646646, zpow_zero, w382289 hW, map_one] at h1
    exact absurd h1 (by decide)

end w439130.w705092.w494574.w459383
