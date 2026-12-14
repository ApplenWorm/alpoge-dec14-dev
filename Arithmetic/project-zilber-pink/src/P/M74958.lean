import P.M34189
import P.M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open w399838.X
set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix w581521.L LieModule LieAlgebra
section w052580
variable {n : ℕ} (L : w148367 n)
end w052580
section Decomp
variable {n : ℕ} (L : w148367 n)
variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Decomp
section Roots
open LieAlgebra.IsKilling
variable {n : ℕ} {L : w148367 n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}
end Roots
section w462757
open Polynomial
variable {n : ℕ}
end w462757
section Delta
open Polynomial
variable {n : ℕ} (δ : w427199 n ℚ)
end Delta
section w632472
variable {n : ℕ}
end w632472
section Setup
open Polynomial
variable {n : ℕ} (L : w148367 n) (δ : w427199 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))
variable {L δ 𝔱}
end Setup
section w850933
open Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end w850933
section w070497
open Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end w070497
section Pos
open Complex
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pos
section Pair
open w581521
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Pair
section w806347
open w581521
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end w806347
section Maps
open w581521 Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end Maps
section w647378
open w581521 Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end w647378
section w235750
open w581521 Polynomial
variable {n : ℕ} {δ : w427199 n ℚ} {N : ℕ} {A : w427199 n ℤ}
end w235750
section Res
open w581521 Polynomial
variable {n : ℕ} {δ : w427199 n ℚ} {N : ℕ} {A : w427199 n ℤ}
end Res
section w994873
open w581521 Polynomial
variable {n : ℕ} {δ : w427199 n ℚ} {N : ℕ} {A : w427199 n ℤ}
end w994873
section w265480
open w581521
variable {n : ℕ} {L : w148367 n} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end w265480
section w296332
open w581521 Polynomial
variable {n : ℕ} {L : w148367 n} {δ : w427199 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}
end w296332
section Main
open w581521 Polynomial
theorem w200210 [w399838.T.Sc] [w399838.T.v686540 w063846] [w094225] : w581521.w608183.T.w096297 := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, w362383, w853996⟩, ⟨hhom, ⟨N, w986768, w547519⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (w825663 D.L ℚ).det ≠ 0 := w084195 D.mem
  have w633647 : (w825663 D.L ℂ).det ≠ 0 := w084195 D.mem
  obtain ⟨w595136, w557112, A, -, hA, -⟩ := w547519
  have hs : w879198.v568754 D.L δ 𝔱 := ⟨hk, hhom.1, w557112, w853996, w362383, hsep, hreg, hn⟩
  have hxp : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := w879198.v062926 w853996 hadm.2.2
  have hu : ∀ l ∈ w879198.v657442 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, w961853, w573381⟩ := w879198.w603000 δ hl
    exact w879198.v892633 hs x hxp hfix w961853 w573381
  have hy : w879198.w947202 D.L δ 𝔱 := ⟨hs, w633647, hu⟩
  obtain ⟨r, hr0, w858070, w032328⟩ := w879198.v163401 hA w595136 hsep hn hu
  have w795580 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ w879198.v657442 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => w879198.w525248 μ h
  have hst : ∀ i, (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map star =
      w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ (w879198.w571971 δ i)) := by
    intro i
    rw [show (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map star =
      (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, w879198.w005483 hs _ (w879198.w025532 i),
      w879198.w050949 hy]
    rfl
  refine ⟨w879198.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos w595136 hr0, w879198.v888293 hy D.mem⟩, fun i => ?_, ?_⟩, w795580, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((w879198.v657442 δ).card * (w879198.v657442 δ).card) := by exact_mod_cast w858070
    have hd : (w879198.v657442 δ).card ≤ D.n := by rw [w879198.w680342 δ hsep]; exact     w795580
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((w879198.v657442 δ).card * (w879198.v657442 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨w879198.w141434 _, fun p j => ?_, fun p j => w879198.w731404 _ hK (w879198.w025532 i) p j, fun j => w879198.w226548 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have w451192 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact w451192.mul (w032328 _ (w879198.w025532 i) p j)
    · have hσ : σ (w879198.lam δ i) ∈ w879198.v532899 δ := by
        refine Finset.mem_erase.2 ⟨fun h => w879198.w942575 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact w879198.w873726 σ.toRingHom (w879198.w025532 i)
      obtain ⟨j, hj⟩ := w879198.w701297 hσ
      refine ⟨j, ?_⟩
      show (w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ i)).map σ = w879198.v424999 (w879198.w685942 δ) (w879198.v657442 δ) (w879198.lam δ j)
      rw [w879198.w005483 hs σ (w879198.w025532 i), ← hj]
  · intro c a ha hz
    exact w879198.w779923 (w879198.R hy) D.mem (fun i => w879198.w576983 hy i) hst _ (fun i p j => w879198.w731404 _ hK (w879198.w025532 i) p j) c a ha hz
  · intro χ hχ
    rw [w879198.w760282, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (w879198.w720443 hA hχ)
end Main
end w581521.w608183
