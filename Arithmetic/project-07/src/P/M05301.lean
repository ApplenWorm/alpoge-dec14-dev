module
public import P.M06902

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma w197110 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2] at h
  simpa [RingHom.mapMatrix_apply] using h.symm

private lemma w335066 (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate = 1 := by
  rw [mul_adjugate, w197110, one_smul]

private lemma w354323 (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [adjugate_mul, w197110, one_smul]

private def w643089 (g : SL(2, ℤ)) : GL (Fin 2) (ZMod p) :=
  ⟨g.1.map ((↑) : ℤ → ZMod p), (g.1.map ((↑) : ℤ → ZMod p)).adjugate,
    w335066 g, w354323 g⟩

private lemma w247144 (hW : w341627) (i : Fin 3) (g : SL(2, ℤ)) (u : Fin 2 → ZMod p)
    (τ : ℍ) :
    w709496 i p u (g • τ) =
      w709496 i p ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ := by
  have h := hW i p g ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ
  rwa [mulVec_mulVec, w335066, one_mulVec] at h

private lemma w002184 (hW : w341627)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (g : SL(2, ℤ)) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    w597505 f Y₀ k Y (g • τ) = w597505 f Y₀ k (Y * g.1.map ((↑) : ℤ → ZMod p)) τ := by
  unfold w597505
  refine Fintype.sum_equiv (Equiv.mulRight (w643089 g)) _ _ fun h => ?_
  have w107972 : ((Equiv.mulRight (w643089 g) h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p) := rfl
  rw [w107972]
  have hiff : Y * g.1.map ((↑) : ℤ → ZMod p) = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p)) ↔ Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    refine ⟨fun e => ?_, fun e => by rw [e, Matrix.mul_assoc]⟩
    calc Y = Y * g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate := by
          rw [Matrix.mul_assoc, w335066, Matrix.mul_one]
      _ = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, w335066, Matrix.mul_one]
  simp only [hiff, det_mul, w197110, mul_one]
  split_ifs
  · congr 1
    refine congrArg (fun φ => MvPolynomial.aeval φ f) (funext fun w136914 => ?_)
    rw [w247144 hW, adjugate_mul_distrib, mulVec_mulVec]
  · rfl

theorem w822440 (hW : w341627)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    w154874 f Y₀ k X (ModularGroup.S • τ) =
      w390277 (fun Y => w154874 f Y₀ k Y τ) X :=
  w211901 (fun Y τ => w597505 f Y₀ k Y τ)
    (fun Y τ => w002184 hW f Y₀ k ModularGroup.S Y τ) X τ

theorem w212449 (hW : w341627)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    w154874 f Y₀ k X (ModularGroup.T • τ) =
      ZMod.stdAddChar (-X.det) * w154874 f Y₀ k X τ :=
  w282545 (fun Y τ => w597505 f Y₀ k Y τ)
    (fun Y τ => w002184 hW f Y₀ k ModularGroup.T Y τ) X τ

end w387988
