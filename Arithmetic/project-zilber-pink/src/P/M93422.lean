import P.M58596
import P.M31669

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w674209
open Matrix w581521.L
variable {n N : ℕ} {A B : w427199 n ℤ} {a b : w295602 n ℤ}

abbrev w622489 (N : ℕ) : w427199 n ℤ →+* w427199 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
abbrev w283547 : w427199 n ℤ →+* w427199 n ℝ := (Int.castRingHom ℝ).mapMatrix
def w569478 (N : ℕ) : w295602 n ℤ →+ w295602 n (ZMod N) := (Int.castAddHom (ZMod N)).compLeft (Fin n)
theorem w545402 : w217210 N A B ↔ w622489 N A = w622489 N B := by
  rw [eq_comm, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).symm
theorem w908368 : (∀ i, (N : ℤ) ∣ (a - b) i) ↔ w569478 N a = w569478 N b := by
  rw [eq_comm, funext_iff]
  exact forall_congr' fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub (b i) (a i) N).symm
theorem w675324 : w569478 N (A *ᵥ a) = w622489 N A *ᵥ w569478 N a := funext fun i => (Int.castRingHom (ZMod N)).map_mulVec A a i
theorem w486301 {c : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ c) : c = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h _ c.natAbs.succ_pos) (Nat.lt_succ_self _)
theorem w998535 (h : ∀ N, 0 < N → w622489 N A = w622489 N B) : A = B :=
  sub_eq_zero.1 (Matrix.ext fun i j => w486301 fun N p => w545402.2 (h N p) i j)
theorem v609327 {f : ℕ → ℤ} (hf : ∀ N N' : ℕ, 0 < N' → N ∣ N' → (N : ℤ) ∣ f N - f N') {t c : ℤ} (t0 : t ≠ 0)
    (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ t * f N - c) : ∃ c', c = t * c' ∧ ∀ N : ℕ, 0 < N → (N : ℤ) ∣ f N - c' := by
  have p := Int.natAbs_pos.2 t0
  obtain ⟨c, rfl⟩ := (dvd_sub_right (dvd_mul_right _ _)).1 (Int.natAbs_dvd.1 (h _ p))
  refine ⟨c, rfl, fun N q => ?_⟩
  have := h _ (mul_pos p q)
  rw [← mul_sub, Nat.cast_mul] at this
  simpa using dvd_add (hf N _ (mul_pos p q) (dvd_mul_left _ _)) (Int.dvd_of_mul_dvd_mul_left t0
    ((mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _).trans this))
def w290879 (u : ℕ → w427199 n ℤ) (A B : w427199 n ℤ) : Prop := ∀ N, 0 < N → w622489 N (u N) * w622489 N A = w622489 N B * w622489 N (u N)

theorem w902996 (w207706 : w931733) {Q : w427199 n ℝ} (hQ : Q.PosDef) {u u' : ℕ → w427199 n ℤ}
    (w555095 : ∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N')) (inv : ∀ N, 0 < N → w217210 N (u N * u' N) 1) (h3 : w217210 3 (u 3) 1)
    (S : Set (w427199 n ℤ)) (h : ∀ z ∈ S, (w283547 z)ᵀ * Q = Q * w283547 z ∧ ∃ z' ∈ S, w290879 u z z') :
    ∀ z ∈ S, ∀ z', w290879 u z z' → z' = z := by
  simp only [w545402, map_mul, map_one] at w555095 inv h3
  have w391106 : ∀ {A B}, w290879 u A B → ∀ N, 0 < N → w622489 N B = w622489 N (u N) * w622489 N A * w622489 N (u' N) := fun c N p => by
    rw [c N p, mul_assoc, inv N p, mul_one]
  let G : AddSubgroup (ℕ → w427199 n ℤ) :=
    { carrier := {s | ∀ j, (w283547 (s j))ᵀ * Q = Q * w283547 (s j) ∧ w290879 u (s j) (s (j + 1))}
      add_mem' := fun a b j => ⟨by rw [Pi.add_apply, map_add, transpose_add, add_mul, mul_add, (a j).1, (b j).1],
        fun N p => by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_mul, mul_add, (a j).2 N p, (b j).2 N p]⟩
      zero_mem' := fun j => ⟨by rw [Pi.zero_apply, map_zero, transpose_zero, zero_mul, mul_zero],
        fun N p => by rw [Pi.zero_apply, Pi.zero_apply, map_zero, zero_mul, mul_zero]⟩
      neg_mem' := fun a j => ⟨by rw [Pi.neg_apply, map_neg, transpose_neg, neg_mul, mul_neg, (a j).1],
        fun N p => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, neg_mul, mul_neg, (a j).2 N p]⟩ }
  let e : G →+ w427199 n ℤ := (Pi.evalAddMonoidHom _ 0).comp G.subtype
  have k := w207706 G (((AddMonoidHom.mul.comp e).compl₂ e).compr₂ (traceAddMonoidHom (Fin n) ℤ))
    (fun s => ⟨fun j => s.1 (j + 1), fun j => s.2 (j + 1)⟩) (fun s t => trace_mul_comm (s.1 0) (t.1 0))
    (fun s s0 => ?_) (fun s t => ?_) fun s => ?_
  · choose! w537118 ρ r1 r2 using h
    intro z m z' c
    have it : ∀ j, ρ^[j] z ∈ S := fun j => Set.MapsTo.iterate r1 j m
    exact (w998535 fun N p => (w391106 c N p).trans (w391106 (r2 z m) N p).symm).trans (congrFun (congrArg Subtype.val
      (k ⟨fun j => ρ^[j] z, fun j => ⟨w537118 _ (it j), (congrArg (w290879 u _)
        (Function.iterate_succ_apply' ρ j z)).mpr (r2 _ (it j))⟩⟩)) 0)
  · show 0 < (s.1 0 * s.1 0).trace
    obtain ⟨P, P', d, e1, -, e2⟩ := w450089 hQ (s.2 0).1
    have t : (((s.1 0 * s.1 0).trace : ℤ) : ℝ) = ∑ i, d i * d i := by
      refine (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).trans ((congrArg trace (map_mul w283547 _ _)).trans ?_)
      rw [e2, ← mul_assoc, trace_mul_comm, mul_assoc (P * _), mul_assoc P, ← mul_assoc P', ← mul_assoc P',
        mul_eq_one_comm.1 e1, one_mul, one_mul, diagonal_mul_diagonal, trace_diagonal]
    rw [← Int.cast_pos (R := ℝ), t]
    refine (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne' fun z => s0 (Subtype.ext (funext fun j => ?_))
    rw [show d = fun _ => 0 from funext fun i => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_self_nonneg _).1 z i (Finset.mem_univ i)), diagonal_zero, mul_zero, zero_mul] at e2
    show s.1 j = 0
    induction j with
    | zero => exact Matrix.ext fun i j => Int.cast_eq_zero.1 (congrFun (congrFun e2 i) j)
    | succ j ih => exact w998535 fun N p => by rw [w391106 (s.2 j).2 N p, ih, map_zero, mul_zero, zero_mul]
  · show (s.1 1 * t.1 1).trace = (s.1 0 * t.1 0).trace
    refine sub_eq_zero.1 (w486301 fun N p => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 ?_)
    have c : ∀ A : w427199 n ℤ, ((A.trace : ℤ) : ZMod N) = (w622489 N A).trace := AddMonoidHom.map_trace (Int.castRingHom (ZMod N))
    rw [c, c, map_mul, map_mul, w391106 (t.2 0).2 N p, ← mul_assoc, ← mul_assoc, ← (s.2 0).2 N p, trace_mul_comm _ (w622489 N (u' N)),
      ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (inv N p), one_mul]
  · have c : ∀ j, w217210 3 (s.1 (j + 1)) (s.1 j) := fun j => w545402.2 (by
      simpa only [h3, one_mul, mul_one] using ((s.2 j).2 3 three_pos).symm)
    choose w hw using c
    replace hw : ∀ j, s.1 (j + 1) - s.1 j = (3 : ℤ) • of (w j) := fun j => Matrix.ext (hw j)
    refine ⟨⟨fun j => of (w j), fun j => ⟨?_, fun N p => ?_⟩⟩, Subtype.ext (funext fun j =>
      (hw j).trans (ofNat_zsmul _ _))⟩
    · rw [show w283547 (of (w j)) = (3 : ℝ)⁻¹ • (w283547 (s.1 (j + 1)) - w283547 (s.1 j)) by
        rw [← map_sub, hw, map_zsmul]; module]
      rw [transpose_smul, transpose_sub, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, (s.2 _).1, (s.2 _).1]
    rw [← map_mul, ← map_mul, ← w545402]
    intro i l
    obtain ⟨c, c0, c1⟩ := v609327 (f := fun N => (u N * of (w j) - of (w (j + 1)) * u N) i l) (t := 3) (c := 0)
      (fun N N' p d => (w545402.2 (by simp only [map_sub, map_mul, w555095 N N' p d]) :
        w217210 N (u N * of (w j) - of (w (j + 1)) * u N) (u N' * of (w j) - of (w (j + 1)) * u N')) i l) three_ne_zero
      fun N p => (w545402.2 (by
        rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← hw, ← hw]
        simp only [map_sub, map_mul, mul_sub, sub_mul, (s.2 _).2 N p, map_zero, sub_self]) :
          w217210 N ((3 : ℤ) • (u N * of (w j) - of (w (j + 1)) * u N)) 0) i l
    simpa only [show c = 0 by omega, sub_zero] using c1 N p

end w581521.w234091.w674209
