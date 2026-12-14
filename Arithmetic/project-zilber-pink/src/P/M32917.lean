import P.M15545
import P.M28334

set_option autoImplicit false

noncomputable section
namespace w228282.w557246
open Matrix w810138 w810138.w557246
open w228282.w205746 (w236842)
variable {g r : ℕ}

def w283160 {R : Type} (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R) (j k : Fin r) : v460876 g R := of fun i i' => P (i, j) (i', k)
lemma w401814 {R : Type} [CommRing R] (A : v460876 g R) (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R) (p q : w613553 g × Fin r) :
    (w236842 (Fin r) A * P) p q = (A * w283160 P p.2 q.2) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, w236842, blockDiagonal_apply, w283160, of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
lemma w856877 {R : Type} [CommRing R] (A : v460876 g R) (P : Matrix (w613553 g × Fin r) (w613553 g × Fin r) R) (p q : w613553 g × Fin r) :
    (P * w236842 (Fin r) A) p q = (w283160 P p.2 q.2 * A) p.1 q.1 := by
  simp only [mul_apply, Fintype.sum_prod_type, w236842, blockDiagonal_apply, w283160, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
lemma w840123 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ ℤ} (h : ∀ N : ℕ, 0 < N →
    (Int.castRingHom (ZMod N)).mapMatrix A = (Int.castRingHom (ZMod N)).mapMatrix B) : A = B := by
  ext i j
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub (A i j) (B i j) ((B i j - A i j).natAbs + 1)).1
    (congrFun (congrFun (h ((B i j - A i j).natAbs + 1) (Nat.succ_pos _)) i) j)
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by rw [Int.natAbs_natCast]; omega)
  omega

theorem w485511 (w670872 : w035968) : w580425.w655085 := by
  intro g r σ τ τ' u D P mk ⟨w109557, p1, p2, w042049⟩
  obtain ⟨⟨u', -, hu⟩, hφ⟩ := w670872 g σ τ τ' u mk
  have inv : ∀ N : ℕ, 0 < N → (Int.castRingHom (ZMod N)).mapMatrix (u N) *
      (Int.castRingHom (ZMod N)).mapMatrix (u' N) = 1 := fun N w314287 =>
    mul_eq_one_comm.1 (by rw [← map_mul, w721594.1 (hu N w314287), map_one])
  have : ∀ j k, ∃ B : v460876 g ℤ, w040329 τ' * toR (v886128 B) = toR (v886128 B) * w040329 τ' ∧
      ∀ N : ℕ, 0 < N → w217070 N (u N * w283160 P j k) (B * u N) := fun j k => by
    obtain ⟨φ', ⟨e, A, B, e0, hA, hB, hc⟩, cm⟩ := hφ (v886128 (w283160 P j k)) (by
      ext i i'
      have := congrFun (congrFun w042049 (i, j)) (i', k)
      rw [w401814, w856877] at this
      exact this)
    have w137746 : (e : ℚ) ≠ 0 := by exact_mod_cast e0.ne'
    obtain rfl : A = (e : ℤ) • w283160 P j k := Matrix.map_injective (Int.cast_injective (α := ℚ))
      (hA.trans (w475960 (e : ℤ) _).symm)
    obtain ⟨C, rfl⟩ := (w343131 (N := e) (A := B) (B := 0)).1 (by
      have z : w217070 e ((e : ℤ) • w283160 P j k) 0 := w343131.2 ⟨_, (zero_add _).symm⟩
      rw [w721594, ← mul_one ((Int.castRingHom (ZMod e)).mapMatrix B), ← inv e e0, ← mul_assoc, ← map_mul,
        ← w721594.1 (hc e e0), map_mul, w721594.1 z, map_zero, mul_zero, zero_mul])
    rw [zero_add] at hB hc
    rw [w475960, Int.cast_natCast] at hB
    refine ⟨C, by rwa [smul_right_injective _ w137746 hB], fun N w314287 => ?_⟩
    have h1 : w217070 N (u (e * N) * w283160 P j k) (C * u (e * N)) := fun a b => by
      have := hc (e * N) (Nat.mul_pos e0 w314287) a b
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
      exact Int.dvd_of_mul_dvd_mul_left (by omega) this
    rw [w721594, map_mul, map_mul] at h1 ⊢
    rwa [w721594.1 (mk.w555095 N _ (Nat.mul_pos e0 w314287) (Dvd.intro_left e rfl))]
  choose B w747348 w583709 using this
  obtain ⟨P', hP⟩ : ∃ P' : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ, ∀ j k, w283160 P' j k = B j k :=
    ⟨of fun p q => B p.2 q.2 p.1 q.1, fun _ _ => rfl⟩
  have w269440 : ∀ N : ℕ, 0 < N → w527224.w385141 N (w236842 (Fin r) (u N) * P - P' * w236842 (Fin r) (u N)) := fun N w314287 p q => by
    rw [Matrix.sub_apply, w401814, w856877, hP]; exact w583709 _ _ N w314287 _ _
  have w221899 : ∀ (N : ℕ) (A : v460876 g ℤ), (Int.castRingHom (ZMod N)).mapMatrix (w236842 (Fin r) A) =
      w236842 (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix A) := fun N A => blockDiagonal_map _ _ (map_zero _)
  have key : ∀ N : ℕ, 0 < N → ∃ (U : Matrix (w613553 g × Fin r) (w613553 g × Fin r) (ZMod N)) (k : ℤ), IsUnit U ∧
      U * (Int.castRingHom (ZMod N)).mapMatrix P = (Int.castRingHom (ZMod N)).mapMatrix P' * U ∧
      Uᵀ * (Int.castRingHom (ZMod N)).mapMatrix (w236842 (Fin r) (J (Fin g) ℤ)) * U =
        k • (Int.castRingHom (ZMod N)).mapMatrix (w236842 (Fin r) (J (Fin g) ℤ)) := fun N w314287 => by
    obtain ⟨k, -, hk⟩ := mk.mul N w314287
    refine ⟨(Int.castRingHom (ZMod N)).mapMatrix (w236842 (Fin r) (u N)), k,
      IsUnit.of_mul_eq_one (w236842 (Fin r) ((Int.castRingHom (ZMod N)).mapMatrix (u' N))) ?_, ?_, ?_⟩
    · rw [w221899, w236842, w236842, ← blockDiagonal_mul]
      simp only [inv N w314287]; exact blockDiagonal_one
    · rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
      ext p q; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (w269440 N w314287 p q)
    · rw [w721594, map_mul, map_mul, map_zsmul] at hk
      rw [w221899, w221899, w236842, w236842, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
      exact congrArg _ (funext fun _ => hk)
  refine ⟨P', ⟨w109557, w840123 fun N w314287 => ?_, w840123 fun N w314287 => ?_, ?_⟩, w269440⟩
  · obtain ⟨U, k, h1, h2, -⟩ := key N w314287
    refine h1.mul_right_cancel ?_
    rw [map_mul, map_zsmul, smul_mul_assoc, mul_assoc, ← h2, ← mul_assoc, ← h2, mul_assoc, ← map_mul, p1, map_zsmul,
      mul_smul_comm]
  · obtain ⟨U, k, h1, h2, h3⟩ := key N w314287
    have t : ∀ X : Matrix (w613553 g × Fin r) (w613553 g × Fin r) ℤ, (Int.castRingHom (ZMod N)).mapMatrix Xᵀ =
      ((Int.castRingHom (ZMod N)).mapMatrix X)ᵀ := fun _ => rfl
    have q := congrArg (Int.castRingHom (ZMod N)).mapMatrix p2
    rw [map_mul, map_mul, t] at q ⊢
    refine h1.mul_right_cancel (((isUnit_transpose _).2 h1).mul_left_cancel ?_)
    generalize (Int.castRingHom (ZMod N)).mapMatrix P = X at h2 q
    generalize (Int.castRingHom (ZMod N)).mapMatrix P' = X' at h2
    generalize (Int.castRingHom (ZMod N)).mapMatrix (w236842 (Fin r) (J (Fin g) ℤ)) = W at h3 q
    calc Uᵀ * (X'ᵀ * W * U) = (X' * U)ᵀ * W * U := by simp only [transpose_mul, mul_assoc]
      _ = Xᵀ * (Uᵀ * W * U) := by rw [← h2]; simp only [transpose_mul, mul_assoc]
      _ = Uᵀ * W * U * X := by rw [h3, mul_smul_comm, smul_mul_assoc, q]
      _ = Uᵀ * (W * X' * U) := by rw [mul_assoc, h2]; simp only [mul_assoc]
  · change _ * _ = _ * _
    ext p q
    have := congrFun (congrFun (w747348 p.2 q.2) p.1) q.1
    rw [← hP] at this
    rw [w401814, w856877]; exact this

theorem w192136 : w580425.w870956 := fun E => w485511 E.fr.w820179

end w228282.w557246
