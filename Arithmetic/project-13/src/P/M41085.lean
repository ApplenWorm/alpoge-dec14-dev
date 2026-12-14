module

public import P.M33961
public import P.M70407

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701
open v747052
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w457618 [Infinite K] {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ} {c : ℕ → V}
    (h : ∀ α : K, ∑ l ∈ Finset.range n, α ^ l • c l = 0) {l : ℕ} (hl : l < n) : c l = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have zero : (∑ l ∈ Finset.range n, Polynomial.monomial l (φ (c l))) = 0 := by
    refine Polynomial.zero_of_eval_zero _ fun α => ?_
    simpa [Polynomial.eval_finsetSum, mul_comm] using congrArg φ (h α)
  simpa [Polynomial.coeff_monomial, hl] using congrArg (Polynomial.coeff · l) zero

structure w507429 (G : w067741 M) (ε : ℤ) (U : ℕ → M.tov747052.w775052) (u : K → M.tov747052.w775052) : Prop where
  sign : ε = 1 ∨ ε = -1
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + ε * l)
  w683382 : ∀ α i (l : ℕ), G.π i * u α * G.π (i + ε * l) = α ^ l • (U l * G.π (i + ε * l))
  off : ∀ α i j, ε * (j - i) < 0 → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β

theorem w968921.w326896 (S : w968921 M) : w507429 S.tow067741 1 S.U S.u where
  sign := .inl rfl
  zero := S.U_zero
  deg i l := by rw [one_mul, S.w575865]
  w683382 α i l := by rw [one_mul, S.w357999]
  off α i j h := S.w764601 α i j (by omega)
  add := S.w405770

theorem w968921.w263446 (S : w968921 M) : w507429 S.tow067741 (-1) S.V S.v where
  sign := .inr rfl
  zero := S.w912828
  deg i l := by simpa using S.w405853 (i + -1 * l) l
  w683382 α i l := by simpa using S.w728165 α (i + -1 * l) l
  off α i j h := S.w317336 α i j (by omega)
  add := S.w315343

namespace w507429
variable {G : w067741 M} {ε : ℤ} {U : ℕ → M.tov747052.w775052} {u : K → M.tov747052.w775052} (h : w507429 G ε U u)
include h

theorem cases (i j : ℤ) : ε * (j - i) < 0 ∨ ∃ l : ℕ, j = i + ε * l := by
  rcases lt_or_ge (ε * (j - i)) 0 with hlt | w112245
  · exact .inl hlt
  · refine .inr ⟨(ε * (j - i)).toNat, ?_⟩
    rw [Int.toNat_of_nonneg w112245]
    rcases h.sign with rfl | rfl <;> ring

theorem v930599 (α : K) (i : ℤ) : G.π i * u α * G.π i = G.π i := by
  simpa [h.zero] using h.w683382 α i 0

theorem w886436 : u 0 = 1 := by
  refine G.w887587 fun i j => ?_
  rw [mul_one]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, G.w775305 i j (by rintro rfl; simp at hlt)]
  · rcases l with _ | l
    · simp [h.v930599, G.idem]
    · rw [h.w683382, zero_pow l.succ_ne_zero, zero_smul, G.w775305]
      rcases h.sign with rfl | rfl <;> omega

def v791575 (α : K) : M.tov747052.w775052ˣ where
  val := u α
  inv := u (-α)
  val_inv := by rw [← h.add, add_neg_cancel, h.w886436]
  inv_val := by rw [← h.add, neg_add_cancel, h.w886436]

theorem w329248 (α β : K) : h.v791575 (α + β) = h.v791575 α * h.v791575 β := Units.ext (h.add α β)

theorem w790008 : h.v791575 0 = 1 := Units.ext h.w886436

theorem w449052 (α : K) : h.v791575 (-α) = (h.v791575 α)⁻¹ := Units.ext rfl

theorem w470482 {τ : ℤ → K} {t : K} (hτ : ∀ i (l : ℕ), τ (i + ε * l) = τ i * t ^ l) (α : K) :
    G.v688623 τ * u (α * t) = u α * G.v688623 τ := by
  refine G.w887587 fun i j => ?_
  rw [G.w181992, G.w045089]
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt, h.off _ _ _ hlt, smul_zero, smul_zero]
  · rw [h.w683382, h.w683382, smul_smul, smul_smul, hτ, mul_pow]
    congr 1
    ring

theorem w006465 {T : M.Sub Unit} (hπ : ∀ i, Stab (G.π i) T) (hU : ∀ l, Stab (U l) T) (α : K) : Stab (u α) T := by
  refine G.w505550 (fun i j => ?_) hπ
  rcases h.cases i j with hlt | ⟨l, rfl⟩
  · rw [h.off _ _ _ hlt]
    exact Stab.v665726 T
  · rw [h.w683382]
    exact ((hU l).mul (hπ _)).smul _

theorem w687994 (α β : K) (i : ℤ) (n : ℕ) : G.π i * (u α * u β) * G.π (i + ε * n) =
    ∑ l ∈ Finset.range (n + 1), (α ^ l * β ^ (n - l)) • (U l * U (n - l) * G.π (i + ε * n)) := by
  have inj : Function.Injective fun l : ℕ => i + ε * l := fun a b e => by
    rcases h.sign with rfl | rfl <;> simp only at e <;> omega
  rw [← mul_assoc, mul_assoc, G.w026292 ((Finset.range (n + 1)).map ⟨_, inj⟩), Finset.sum_map]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have e : i + ε * n = i + ε * l + ε * (n - l : ℕ) := by
      rw [Nat.cast_sub (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
      ring
    calc G.π i * u α * G.π (i + ε * l) * (u β * G.π (i + ε * n))
        = α ^ l • (U l * (G.π (i + ε * l) * u β * G.π (i + ε * n))) := by
          rw [h.w683382, smul_mul_assoc, mul_assoc, mul_assoc]
      _ = _ := by rw [e, h.w683382, mul_smul_comm, smul_smul, mul_assoc]
  · intro m hm
    rcases h.cases i m with hlt | ⟨l, rfl⟩
    · exact .inl (h.off _ _ _ hlt)
    · have hl : n < l := by
        by_contra hl
        exact hm (Finset.mem_map.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
      refine .inr ((mul_assoc _ _ _).symm.trans (h.off _ _ _ ?_))
      rcases h.sign with rfl | rfl <;> omega

theorem mul [Infinite K] (l m : ℕ) : U l * U m = ((l + m).choose m : K) • U (l + m) := by
  refine G.w061948 fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + ε * (l + m : ℕ) := ⟨j - ε * (l + m : ℕ), by ring⟩
  have key := w457618 (K := K) (n := l + m + 1) (l := l)
    (c := fun k => U k * U (l + m - k) * G.π (i + ε * (l + m : ℕ)) -
      ((l + m).choose k : K) • (U (l + m) * G.π (i + ε * (l + m : ℕ)))) (fun α => ?_) (by omega)
  · rw [sub_eq_zero, Nat.add_sub_cancel_left, Nat.choose_symm_add] at key
    rw [key, smul_mul_assoc]
  · have e := h.w687994 α 1 i (l + m)
    rw [← h.add, h.w683382, add_pow, Finset.sum_smul] at e
    simp only [one_pow, mul_one] at e
    simp only [smul_sub, Finset.sum_sub_distrib, smul_smul]
    exact sub_eq_zero.2 e.symm

theorem w443793 (s : Set ℤ) :
    ⨆ i, ((G.v382616 s).v945542 (u 1)).v945542 (G.π i) = ⨆ l ∈ s, ⨆ m, v825352 (U m * G.π l) := by
  simp only [← Sub.w135733]
  simp only [G.w262908]
  refine le_antisymm (iSup_le fun i => iSup₂_le fun l hl => ?_) (iSup₂_le fun l hl => iSup_le fun m => ?_)
  · rcases h.cases i l with hlt | ⟨m, rfl⟩
    · rw [h.off _ _ _ hlt, w960338]
      exact bot_le
    · rw [h.w683382]
      exact (w767419 _ _).trans (le_iSup₂_of_le _ hl (le_iSup (fun k => v825352 (U k * G.π (i + ε * m))) m))
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + ε * m := ⟨l - ε * m, by ring⟩
    refine le_iSup_of_le i (le_iSup₂_of_le _ hl (le_of_eq ?_))
    rw [h.w683382, one_pow, one_smul]

theorem w336366 [Infinite K] (s : Set ℤ) :
    (∀ i, Stab (G.π i) (⨆ l ∈ s, ⨆ m, v825352 (U m * G.π l))) ∧ ∀ k, Stab (U k) (⨆ l ∈ s, ⨆ m, v825352 (U m * G.π l)) := by
  have le : ∀ l ∈ s, ∀ m, v825352 (U m * G.π l) ≤ ⨆ l ∈ s, ⨆ m, v825352 (U m * G.π l) := fun l hl m =>
    le_iSup₂_of_le l hl (le_iSup (fun m => v825352 (U m * G.π l)) m)
  simp only [Stab, w322504.w989222, ← w613999]
  refine ⟨fun i => iSup₂_le fun l hl => iSup_le fun m => ?_, fun k => iSup₂_le fun l hl => iSup_le fun m => ?_⟩
  · rw [← mul_assoc, h.deg, mul_assoc, G.w425475]
    split_ifs with e
    · rw [e]
      exact le l hl m
    · rw [mul_zero, w960338]
      exact bot_le
  · rw [← mul_assoc, h.mul, smul_mul_assoc]
    exact (w767419 _ _).trans (le l hl _)
end w507429
end w357961.w080701
