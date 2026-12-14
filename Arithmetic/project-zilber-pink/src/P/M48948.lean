import P.M99855
import P.M86607
import P.M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.H
open Polynomial Finset Matrix w063846 w581521.L
variable {n : ℕ} {L : w148367 n} {S : Finset ℂ} {P : ℚ[X]}
theorem w115485 (sp : w851932.w973852) (w109143 : w851932.w851079) : w248446 := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' w382937 h₀ h ⟨w314287, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, w036862 D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ w025910 δ, ‖b‖ = 1 := fun δ h =>
    have := w109143 D x w382937.1.1 δ h.1.1 h.2.1 ((w934931 (W := LinearMap.eqLocus (toLin' (w343542 δ)) LinearMap.id)).2
      (fun a m => (w506176 δ a).trans (congrArg w729349 (h.2.2 a m))) w382937.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨w251442 _, w509458.1 m⟩)⟩
  have w942729 : ∀ {g : w427199 D.n ℚ} {v : w295602 D.n ℂ} {b : ℂ} (N : ℕ), w770129 ℂ g *ᵥ v = b • v → w770129 ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, w079641⟩ := v094498 s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun w966260 i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (w084669 s).den v817048 w420860 (R := N) w973350 w314287 (fun i j => by
    have := congrArg (fun B : w427199 D.n ℚ => (B i j : ℂ)) hA
    simp only [w692049.w277309, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ w616540 _) fun b m => by
      obtain ⟨v, v0, e⟩ := w583687 m
      exact ⟨w729108 (hA ▸ w454419 A) (w942729 N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x w382937
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ w025910 δ₀, ∃ a : ℂ, w125441 (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, w770129 ℂ δ₀ *ᵥ v = b • v → w770129 ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := w079641 δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := w583687 m
    exact ⟨r, w729108 i (w942729 N' (hr v e)) v0, (a δ h).2 r ((w084669 (a δ h).1).v509008 (hr v e) v0), hr⟩
  choose Z w512847 using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => w942729 N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => w942729 N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 w966260, h.2.1, of Z, of Z', Matrix.ext fun i j => (w512847 i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩
end w581521.w380013.H
