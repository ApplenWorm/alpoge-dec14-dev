import P.M06462
import P.M97962
import P.M19034
import P.M21320
import P.M94108
import P.M82644
import P.M59754

namespace v790910.w505485

open w217432 Filter Topology
section
open Polynomial w041941
variable {F S : Type} [Field F] [CommRing S] [Algebra F S] [Algebra F ℂ] {n : ℕ}
  [Algebra (MvPolynomial (Fin n) F) S] [IsScalarTower F (MvPolynomial (Fin n) F) S]

end

section
open w660529 Metric

end

section
variable {F S : Type} [Field F] [CommRing S] {n : ℕ}

variable {o : S →+* F} {i : F →+* S} {t : Fin n → S} {a b x : S} {d d' : F}

open TensorProduct Algebra.TensorProduct in
theorem w603148 [Algebra F S] {Ω : Type} [Field Ω] [Algebra F Ω] (o : S →ₐ[F] F)
    (h : ∀ a, w745122 o.toRingHom (algebraMap F S) t a 0 0) (a : S ⊗[F] Ω) :
    w745122 (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom
      (includeRight (R := F) (A := S)).toRingHom (fun l => t l ⊗ₜ 1) a 0 0 := by
  induction a using TensorProduct.induction_on with
  | zero => exact ⟨0, fun _ _ _ _ _ _ => by simp⟩
  | add a b ha hb => simpa using ha.add hb
  | tmul r q =>
    obtain ⟨c, hc⟩ := h r
    have := w745122.mul (a := r ⊗ₜ[F] (1 : Ω)) (x := 0) (d := 0) (t := fun l => t l ⊗ₜ 1)
      (o := (productMap ((Algebra.ofId F Ω).comp o) (AlgHom.id F Ω)).toRingHom)
      ⟨fun l => algebraMap F Ω (c l), fun e M _ _ D hD => by
        simpa using hc (e.comp (algebraMap F Ω)) M
          (D.comp (includeLeft (R := F) (S := F) (B := Ω)).toAddMonoidHom)
          ⟨fun a b => by simpa using hD.mul (a ⊗ₜ 1) (b ⊗ₜ 1), fun r => by
            simpa [Algebra.algebraMap_eq_smul_one, smul_tmul] using hD.const (algebraMap F Ω r)⟩⟩
      (w745122.const (i := (includeRight (R := F) (A := S)).toRingHom) q)
    simpa using this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

end

end v790910.w505485
