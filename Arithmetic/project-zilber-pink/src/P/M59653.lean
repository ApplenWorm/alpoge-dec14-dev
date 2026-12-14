import Mathlib
import P.M16618

set_option autoImplicit false
namespace w230523

private theorem w288926 (ι : Type) [Fintype ι] [DecidableEq ι]
    (L : AddSubgroup (ι → ℤ)) (M : ℕ) (hM : 0 < M) :
    ∃ P : Finset (ι → ℤ), P.card ≤ M ^ Fintype.card ι ∧
      ∀ a ∈ L, ∃ p ∈ P, ∃ b ∈ L, a = p + M • b := by
  obtain ⟨k, bas⟩ := Submodule.basisOfPid (Pi.basisFun ℤ ι) (AddSubgroup.toIntSubmodule L)
  have hk : k ≤ Fintype.card ι := by
    have h1 := Submodule.finrank_le (AddSubgroup.toIntSubmodule L)
    rwa [Module.finrank_eq_card_basis bas, Fintype.card_fin,
      Module.finrank_fintype_fun_eq_card] at h1
  have hmem : ∀ i, ((bas i : AddSubgroup.toIntSubmodule L) : ι → ℤ) ∈ L := fun i => (bas i).2
  let f : (Fin k → Fin M) → (ι → ℤ) := fun c => ∑ i, ((c i : ℕ) : ℤ) • (bas i : ι → ℤ)
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · calc (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin k → Fin M)).card :=
          Finset.card_image_le
      _ = M ^ k := by simp
      _ ≤ M ^ Fintype.card ι := Nat.pow_le_pow_right hM hk
  · intro a ha
    let x : AddSubgroup.toIntSubmodule L := ⟨a, ha⟩
    let co := bas.repr x
    have w229801 : (0 : ℤ) < M := by exact_mod_cast hM
    have hnn : ∀ i, 0 ≤ co i % M := fun i => Int.emod_nonneg _ w229801.ne'
    have hlt : ∀ i, (co i % M).toNat < M := fun i => by
      have := Int.emod_lt_of_pos (co i) w229801
      omega
    refine ⟨f fun i => ⟨(co i % M).toNat, hlt i⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ∑ i, (co i / M) • (bas i : ι → ℤ),
      AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hmem i) _, ?_⟩
    have hx : a = ∑ i, co i • (bas i : ι → ℤ) := by
      have := congrArg Subtype.val (bas.sum_repr x)
      rw [Submodule.coe_sum] at this
      simp only [Submodule.coe_smul] at this
      exact this.symm
    rw [hx, ← natCast_zsmul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← add_smul]
    congr 1
    show co i = (((co i % M).toNat : ℕ) : ℤ) + M * (co i / M)
    rw [Int.toNat_of_nonneg (hnn i)]
    exact (Int.emod_add_mul_ediv (co i) M).symm

private theorem w722281 (N : ℕ) (hN : 0 < N) (y : ZMod (2 * N ^ 2))
    (hy : 2 • y = 0) : y = 0 ∨ y = ((N ^ 2 : ℕ) : ZMod (2 * N ^ 2)) := by
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  have h : -y = y := by rw [neg_eq_iff_add_eq_zero, ← two_nsmul, hy]
  rcases (ZMod.neg_eq_self_iff y).1 h with h0 | h2
  · exact Or.inl h0
  · right
    rw [← ZMod.natCast_zmod_val y]
    congr 1
    omega

private theorem w618028 (N : ℕ) (hN : 0 < N) : ((N ^ 2 : ℕ) : ZMod (2 * N ^ 2)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have := Nat.le_of_dvd (by positivity) h
  have : 0 < N ^ 2 := by positivity
  omega

private theorem w707694 (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (hN : 0 < N) :
    Nat.card {x : ι → ZMod (2 * N ^ 2) // 2 • x = 0} ≤ 2 ^ Fintype.card ι := by
  let g : {x : ι → ZMod (2 * N ^ 2) // 2 • x = 0} → (ι → Bool) := fun x i => decide (x.1 i = 0)
  have hg : Function.Injective g := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    ext i
    show x i = x' i
    have e : x i = 0 ↔ x' i = 0 := by simpa [g] using congrFun h i
    have hi := w722281 N hN (x i) (by simpa using congrFun hx i)
    have hi' := w722281 N hN (x' i) (by simpa using congrFun hx' i)
    rcases hi with h0 | h1 <;> rcases hi' with w918091 | w860464
    · rw [h0, w918091]
    · exact absurd (w860464 ▸ e.1 h0) (w618028 N hN)
    · exact absurd (h1 ▸ e.2 w918091) (w618028 N hN)
    · rw [h1, w860464]
  calc Nat.card _ ≤ Nat.card (ι → Bool) := Nat.card_le_card_of_injective g hg
    _ = 2 ^ Fintype.card ι := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool]

theorem w381601 : w980996 := fun ι _ _ =>
  ⟨fun L M hM => w288926 ι L M hM, fun N hN => w707694 ι N hN⟩

end w230523
