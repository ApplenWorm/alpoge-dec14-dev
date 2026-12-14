import P.M59918
import P.M73942

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w566471
open Matrix Module w581521.L w581521.w063846
open w810138 (w478944)

section
variable {n : ℕ} {N : ℕ} {A B : w427199 n ℤ}
def w293067 (N : ℕ) : w427199 n ℤ →+* w427199 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem w545402 : w217210 N A B ↔ w293067 N A = w293067 N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem v164489 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h _ (Nat.succ_pos a.natAbs)) (Nat.lt_succ_self _)
theorem w494901 (h : ∀ N, 0 < N → w217210 N A B) : A = B :=
  sub_eq_zero.1 (Matrix.ext fun i j => v164489 fun N a => h N a i j)
theorem w489301 (A : w427199 n ℤ) : (w293067 N A).trace = (A.trace : ℤ) := by simp [w293067, trace]

theorem w379283 {Q T : w427199 n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (z : T ≠ 0) : 0 < (T * T).trace := by
  obtain ⟨P, P', d, e, -, rfl⟩ := w450089 h s
  rw [mul_assoc, ← mul_assoc P', ← mul_assoc P', mul_eq_one_comm.1 e, one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, mul_eq_one_comm.1 e, one_mul, diagonal_mul_diagonal, trace_diagonal]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show d ≠ 0 by rintro rfl; exact z (by simp))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
end

variable {D : w063846} {u u' : ℕ → w427199 D.n ℤ} {y : w295602 D.n ℝ}

theorem w215329 (w : w696482 D u u') {A B : w427199 D.n ℤ} (h : ∀ N, 0 < N → w293067 N A * w293067 N (u N) = w293067 N B * w293067 N (u N)) : A = B :=
  w494901 fun N a => w545402.2 (by
    have e := w545402.1 (w.inv N a).2
    rw [map_mul, map_one] at e
    rw [← mul_one (w293067 N A), ← e, ← mul_assoc, h N a, mul_assoc, e, mul_one])

theorem v062926 (w207706 : w931733) (w : w696482 D u u') (w991243 : w217210 3 (u 3) 1) {Q : w427199 D.n ℝ} (hQ : Q.PosDef) (S : Set (w427199 D.n ℤ))
    (h : ∀ z ∈ S, (z.map Int.cast)ᵀ * Q = Q * z.map Int.cast ∧ ∃ z' ∈ S, ∀ M, 0 < M → w217210 M (u M * z) (z' * u M)) :
    ∀ z ∈ S, ∀ M, 0 < M → w217210 M (u M * z) (z * u M) := by
  let c : w427199 D.n ℤ →+* w427199 D.n ℝ := (Int.castRingHom ℝ).mapMatrix
  let A : AddSubgroup (ℕ → w427199 D.n ℤ) :=
    { carrier := {z | ∀ j, (c (z j))ᵀ * Q = Q * c (z j) ∧
        ∀ M, 0 < M → w293067 M (u M) * w293067 M (z j) = w293067 M (z (j + 1)) * w293067 M (u M)}
      add_mem' := fun a b j => ⟨by rw [Pi.add_apply, map_add, transpose_add, add_mul, mul_add, (a j).1, (b j).1],
        fun M m => by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_mul, mul_add, (a j).2 M m, (b j).2 M m]⟩
      zero_mem' := fun j => ⟨by simp, fun M m => by simp⟩
      neg_mem' := fun a j => ⟨by rw [Pi.neg_apply, map_neg, transpose_neg, neg_mul, mul_neg, (a j).1],
        fun M m => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, neg_mul, mul_neg, (a j).2 M m]⟩ }
  have key := w207706 A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (a.1 0 * b.1 0).trace) fun b b' => by
      rw [← trace_add, ← mul_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show ((a.1 0 + a'.1 0) * b.1 0).trace = _ + _ by rw [add_mul, trace_add]; rfl)
    (fun a => ⟨fun j => a.1 (j + 1), fun j => a.2 (j + 1)⟩) (fun a b => trace_mul_comm (a.1 0) (b.1 0)) (fun a ne => by
      have z : c (a.1 0) ≠ 0 := fun e => ne (Subtype.ext (funext fun j => by
        induction j with
        | zero => exact Matrix.ext fun p q => Int.cast_eq_zero.1 (congrFun (congrFun e p) q)
        | succ j ih =>
          refine w215329 w fun M m => ?_
          rw [← (a.2 j).2 M m, show a.1 j = 0 from ih]
          simp))
      have := w379283 hQ (a.2 0).1 z
      rw [← map_mul, show (c (a.1 0 * a.1 0)).trace = ((a.1 0 * a.1 0).trace : ℤ) by simp [c, trace, mul_apply]] at this
      exact_mod_cast this) (fun a b => sub_eq_zero.1 (v164489 fun M m => by
      have e := w545402.1 (w.inv M m).2
      rw [map_mul, map_one] at e
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 ?_
      change (((a.1 1 * b.1 1).trace - (a.1 0 * b.1 0).trace : ℤ) : ZMod M) = 0
      rw [Int.cast_sub, ← w489301, ← w489301, map_mul, map_mul, ← mul_one (w293067 M (b.1 1)), ← e, ← mul_assoc (w293067 M (b.1 1)),
        ← (b.2 0).2 M m, ← mul_assoc, ← mul_assoc, ← (a.2 0).2 M m, trace_mul_comm, ← mul_assoc, ← mul_assoc,
        mul_eq_one_comm.1 e, one_mul, sub_self])) (fun a => by
      have e : ∀ j, w217210 3 (a.1 (j + 1)) (a.1 j) := fun j => w545402.2 (by
        have := (a.2 j).2 3 three_pos
        rw [w545402.1 w991243, map_one, one_mul, mul_one] at this
        exact this.symm)
      choose b hb using e
      obtain ⟨b, hb⟩ : ∃ b : ℕ → w427199 D.n ℤ, ∀ j, a.1 (j + 1) - a.1 j = 3 • b j :=
        ⟨fun j => Matrix.of (b j), fun j => Matrix.ext fun p q => (hb j p q).trans (nsmul_eq_mul 3 _).symm⟩
      refine ⟨⟨b, fun j => ⟨?_, fun M m => ?_⟩⟩, Subtype.ext (funext hb)⟩
      · have hc : (3 : ℝ) • c (b j) = c (a.1 (j + 1)) - c (a.1 j) := by
          rw [← map_sub, hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
        refine smul_right_injective _ (three_ne_zero (α := ℝ)) (show (3 : ℝ) • (_ * Q) = (3 : ℝ) • (Q * _) from ?_)
        rw [← smul_mul_assoc, ← transpose_smul, ← mul_smul_comm, hc, transpose_sub, sub_mul, mul_sub, (a.2 j).1, (a.2 (j + 1)).1]
      · have w894543 := Nat.mul_pos three_pos m
        have e : w217210 (3 * M) (u (3 * M) * 3 • b j) (3 • b (j + 1) * u (3 * M)) := w545402.2 (by
          rw [← hb, ← hb, map_mul, map_mul, map_sub, map_sub, mul_sub, sub_mul, (a.2 j).2 _ w894543, (a.2 (j + 1)).2 _ w894543])
        rw [w545402.1 (w.w555095 M _ w894543 (Dvd.intro_left 3 rfl)).1, ← map_mul, ← map_mul]
        refine w545402.1 fun p q => (mul_dvd_mul_iff_left (three_ne_zero (α := ℤ))).1 ?_
        have := e p q
        rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul, Matrix.smul_apply, nsmul_eq_mul] at this)
  choose! f f1 f2 using fun z a => (h z a).2
  intro z hz M m
  have s : ∀ j, f^[j] z ∈ S := fun j => Function.Iterate.rec (· ∈ S) hz f1 j
  have := congrFun (congrArg Subtype.val (key ⟨fun j => f^[j] z, fun j => ⟨(h _ (s j)).1, fun M m => by
    simp only [← map_mul, Function.iterate_succ_apply']
    exact w545402.1 (f2 _ (s j) M m)⟩⟩)) 0
  have e := f2 z hz M m
  rwa [show f z = z from this] at e

theorem w405041 {U : w508236 D.n} {N : ℕ} {v : w427199 D.n ℤ} (h : D.w496948 U y) (p : D.v547096 U N v) :
    (v.map Int.cast)ᵀ * D.w569409 y = D.w569409 y * v.map Int.cast := by
  have e : ((N : ℝ) • 1 - v.map Int.cast)ᵀ * D.w569409 y * v.map Int.cast = 0 := Matrix.ext fun i j => by
    have a := w231971 (p.2 (Pi.single i 1)).2 (v286093.w443828 h (w663332 (p.2 (Pi.single j 1)).1))
    rw [v027078, ← neg_eq_zero, ← v286093.w928618] at a
    rw [mul_assoc, Matrix.zero_apply, ← a, mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp [w729349, w684624, one_apply, Pi.single_apply, apply_ite]
    · simp [w729349, w684624, mul_apply, mulVec, dotProduct, Pi.single_apply]
  have s : (D.w569409 y)ᵀ = D.w569409 y := (v286093.w716345 h.1).isHermitian
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_transpose, s, transpose_zero, mul_sub, mul_sub, sub_eq_zero] at e'
  rw [transpose_sub, sub_mul, sub_mul, sub_eq_zero, mul_assoc _ᵀ, mul_assoc _ᵀ, ← e'] at e
  refine smul_right_injective _ (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0) ?_
  simpa using e.symm

theorem w299835 (w207706 : w931733) (w924829 : F.w311857) (m0 : v132643) (k : K) (w130284 : w825489) {C : w494702 D} (c1 : w129986 C) {σ : ℂ ≃+* ℂ} {U : w508236 D.n}
    (m : C.w180751 σ y y u) (w109547 : D.v970510 U y) : v743419 u U U := by
  obtain ⟨u', w, -⟩ := (m0 D C σ y y u m).1
  have st : ∀ N U v, D.v970510 U y → D.v547096 U N v → ∃ U' v', D.v970510 U' y ∧ D.v547096 U' N v' ∧ v743419 u U U' ∧
      ∀ M, 0 < M → w217210 M (u M * v) (v' * u M) := fun N U v t p => by
    obtain ⟨U', t', a1, a2, -⟩ := w130284 D C σ y y u U c1 m t
    obtain ⟨N', d⟩ := (w924829 D U' y t'.1).1
    obtain ⟨v', w747348, w583709⟩ := ((k D u u' w U U' a1).2.2.2.2 a2.le).2 N v N' p d
    exact ⟨U', v', t', w747348, a1, w583709⟩
  obtain ⟨N, d⟩ := (w924829 D U y w109547.1).1
  obtain ⟨v, p⟩ := ((w924829 D U y w109547.1).2.1 N).1 d
  have fx := v062926 w207706 w (C.wf _ _ _ _ m).2.2.1 (v286093.w716345 w109547.1.1) {v | ∃ U, D.v970510 U y ∧ D.v547096 U N v}
    (fun v ⟨U, t, p⟩ => ⟨w405041 t.1 p, (st N U v t p).elim fun U' ⟨v', a⟩ => ⟨v', ⟨U', a.1, a.2.1⟩, a.2.2.2⟩⟩) v ⟨U, w109547, p⟩
  obtain ⟨U', v', t', p', a1, a2⟩ := st N U v w109547 p
  obtain rfl : v = v' := w215329 w fun M a => by
    rw [← map_mul, ← map_mul, ← w545402.1 (fx M a), w545402.1 (a2 M a)]
  refine fun M a x hx => (a1 M a x hx).imp fun b hb => ⟨?_, hb.2⟩
  have e := v286093.w458269 t'.1 (sub_mem (U'.smul_mem (N : ℚ) hb.1) (p'.2 b).1) (p'.2 b).2
  rw [← U.smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℚ) ≠ 0), sub_eq_zero.1 e]
  exact (p.2 b).1

theorem w800691 (w207706 : w931733) (w924829 : F.w311857) (m0 : v132643) (k : K) (c1 : v739701) (w130284 : w825489) : w706953 :=
  fun D C _ _ _ _ m w109547 => w299835 w207706 w924829 m0 k w130284 (c1 D C) m w109547

end w581521.w234091.w566471
