module
public import P.M03397

@[expose] public section

noncomputable section

namespace w387988.w897473

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma w725262 (𝓑 : v354052 k K) (p : k[X]) :
    aeval 𝓑.t p = algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) p) := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

private lemma w836532 (𝓑 : v354052 k K) (a : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω a) = if a = 0 then ((𝓑.m : k⟮𝓑.t⟯) + 1) else 0 := by
  split_ifs with h
  · subst h
    have : Module.Finite k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    rw [𝓑.w692732, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.w412264 a h

private lemma w801665 (𝓑 : v354052 k K) (l c : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω c) =
      ((𝓑.m : k⟮𝓑.t⟯) + 1) * aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l c 0) := by
  rw [𝓑.mul_eq, map_sum]
  simp_rw [w725262, ← Algebra.smul_def, map_smul, w836532, smul_eq_mul]
  simp [mul_comm]

private lemma w434216 (𝓑 : v354052 k K) (l' : Fin (𝓑.m + 1)) :
    𝓑.dual l' = ∑ c, algebraMap k⟮𝓑.t⟯ K (𝓑.ω.repr (𝓑.dual l') c) * 𝓑.ω c := by
  conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.dual l')]
  simp_rw [Algebra.smul_def]

private def w687225 (𝓑 : v354052 k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  (aeval (AdjoinSimple.gen k 𝓑.t)).mapMatrix (Matrix.of fun l l' => 𝓑.table l l' 0)

private def w709162 (𝓑 : v354052 k K) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k⟮𝓑.t⟯ :=
  Matrix.of fun c l' => 𝓑.ω.repr (𝓑.dual l') c

private lemma w723025 (𝓑 : v354052 k K) :
    w687225 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • w709162 𝓑) = 1 := by
  ext l l'
  have h := 𝓑.w075722 l l'
  rw [w434216 𝓑 l', Finset.mul_sum, map_sum] at h
  simp_rw [mul_left_comm (𝓑.ω l), ← Algebra.smul_def, map_smul, w801665,
    smul_eq_mul] at h
  rw [Matrix.mul_apply, Matrix.one_apply, ← h]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [w687225, w709162]
  ring

private lemma w038344 (𝓑 : v354052 k K) [CharZero k] : ((𝓑.m : k⟮𝓑.t⟯) + 1) ≠ 0 := by
  have h : ((𝓑.m : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero 𝓑.m
  have := (algebraMap k k⟮𝓑.t⟯).injective.ne h
  simpa using this

public theorem w678950 : w944836 := by
  intro k K _ _ _ _ 𝓑
  set T : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) k[X] := Matrix.of fun l l' => 𝓑.table l l' 0
    with hT
  have hmul := w723025 𝓑
  have w909556 : (w687225 𝓑).det = aeval (AdjoinSimple.gen k 𝓑.t) T.det := by
    rw [AlgHom.map_det]; rfl
  have w557112 : (w687225 𝓑).det ≠ 0 := by
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  refine ⟨fun h => w557112 (by rw [w909556, h, map_zero]), fun l' => ?_⟩
  have hadj : (w687225 𝓑).adjugate =
      (w687225 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • w709162 𝓑) := by
    calc (w687225 𝓑).adjugate
        = (w687225 𝓑).adjugate * (w687225 𝓑 * (((𝓑.m : k⟮𝓑.t⟯) + 1) • w709162 𝓑)) := by
          rw [hmul, Matrix.mul_one]
      _ = (w687225 𝓑).det • (((𝓑.m : k⟮𝓑.t⟯) + 1) • w709162 𝓑) := by
          rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have hentry : ∀ c, aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') =
      (w687225 𝓑).det * (((𝓑.m : k⟮𝓑.t⟯) + 1) * 𝓑.ω.repr (𝓑.dual l') c) := by
    intro c
    have h1 : (w687225 𝓑).adjugate c l' = aeval (AdjoinSimple.gen k 𝓑.t) (T.adjugate c l') := by
      rw [w687225, ← hT, ← AlgHom.map_adjugate]; rfl
    rw [← h1, hadj]
    simp [w709162]
  have hm := w038344 𝓑
  rw [w434216, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, w725262, w725262, ← map_mul, map_mul (aeval _),
    aeval_C, hentry, ← w909556]
  congr 2
  rw [map_inv₀, map_add, map_natCast, map_one]
  field_simp

end w387988.w897473
