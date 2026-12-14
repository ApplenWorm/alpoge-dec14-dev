import P.M91000
import P.M23170

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix w559729
open w692049 (w555103)

section w875043
variable {W K : Type} [CommRing W] [Field K] {n : ℕ} {ι : W →+* K} {σ₀ : W →+* W} {σ : K →+* K} {π z : K} {Δ γ : w988684 n W} {μ η : (w988684 n K)ˣ}
variable (n K) in
def w056723 : Subgroup (w988684 n K)ˣ where
  carrier := {g | ∃ d, g.1 = diagonal d}
  one_mem' := ⟨_, rfl⟩
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by rw [Units.val_mul, a, b, diagonal_mul_diagonal]⟩
  inv_mem' := fun ⟨_, a⟩ => ⟨_, by rw [coe_units_inv, a, inv_diagonal]⟩
theorem w536157 (x) (h : x ∈ w056723 K n) : w204465 σ x ∈ w056723 K n := let ⟨_, a⟩ := h; ⟨_, by rw [w312448, a, diagonal_map (map_zero σ)]⟩
theorem v116123 (ϖ : Kˣ) {w : ℤ} (h : |w| ≤ 1) : ϖ.1 ^ (1 - w).toNat = ϖ.1 * (ϖ ^ (-w)).1 := by
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (abs_le.1 h).2), sub_eq_add_neg, _root_.zpow_one_add, Units.val_mul]
theorem w302872 {h x : (w988684 n K)ˣ} {b : w988684 n K} (e : h.1⁻¹ * b * h.1.map σ = x.1) : (h * x * (w204465 σ h)⁻¹).1 = b := by
  rw [Units.val_mul, Units.val_mul, ← e, ← w312448, ← coe_units_inv, mul_assoc, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
theorem w423677 (hμ : Δ.map ι = π • μ⁻¹.1) (p0 : π ≠ 0) (b h : (w988684 n K)ˣ) (g : (w988684 n W)ˣ) :
    b.1 * h.1.map σ * (Δ * g.1).map ι = π • h.1 ↔ h⁻¹ * b * w204465 σ h = (w204465 ι g)⁻¹ * μ := by
  rw [Matrix.map_mul, hμ, smul_mul_assoc, mul_smul_comm, (smul_right_injective _ p0).eq_iff, ← w312448, ← w312448, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_mul, Units.val_inj, mul_assoc h⁻¹, inv_mul_eq_iff_eq_mul, ← eq_mul_inv_iff_mul_eq, _root_.mul_inv_rev, inv_inv]
theorem w934084 (hι : Function.Injective ι) (hσ : σ.comp ι = ι.comp σ₀) (hμ : Δ.map ι = π • μ⁻¹.1) (hγ : γ.map ι = z • η⁻¹.1) (hz : σ z = z)
    {g g' : (w988684 n W)ˣ} (E : η⁻¹ * ((w204465 ι g)⁻¹ * μ) * w204465 σ η = (w204465 ι g')⁻¹ * μ) : Δ * g'.1 * γ = γ.map σ₀ * (Δ * g.1) :=
  Matrix.map_injective hι (by
    simp only [Matrix.map_mul, ← v817012 hσ, hμ, hγ, w937859, hz, smul_mul_assoc, mul_smul_comm, smul_comm z π]
    exact congrArg (fun x : (w988684 n K)ˣ => π • z • x.1) (show μ⁻¹ * w204465 ι g' * η⁻¹ = w204465 σ η⁻¹ * (μ⁻¹ * w204465 ι g) by
      rw [← inv_inv (w204465 ι g'), ← _root_.mul_inv_rev, ← E, map_inv]; group))
theorem w270535 (τ : K ≃+* K) (x : (w988684 n K)ˣ) : w204465 τ.toRingHom (w204465 τ.symm.toRingHom x) = x :=
  Units.ext (Matrix.ext fun _ _ => τ.apply_symm_apply _)
end w875043

variable {n l p N : ℕ} {H : w555103 n l} {Λ : w476069.v574918 l} {R R' : Type} [CommRing R] [CommRing R'] {A : Subring R} {A' : Subring R'}
theorem w498036 (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : ∀ a ∈ A, φ a ∈ A') {g : w427199 n R} (hg : g ∈ w476069.G H Λ A) : g.map φ ∈ w476069.G H Λ A' :=
  (sup_le (w476069.w935568 fun ν u a b => Submonoid.mem_comap.2 (by
      rw [w476069.w956639]; exact w476069.w202949 (w476069.w553200 ν (h _ a) (h _ b))))
    (w476069.w185369 fun i a b c d => Submonoid.mem_comap.2 (by rw [w476069.w124579 φ h2]; exact w476069.w808477 a b (h _ d))) :
      _ ≤ (w476069.G H Λ A').comap φ.mapMatrix) hg
theorem w667625 (γ : w476069.w161820 H R) {g : w427199 n R} (hg : g ∈ w476069.G H Λ A) : w231902 H Λ g :=
  ⟨γ.w667625 hg, fun i j e => by_contra fun z => e ((γ.w484050 hg).2 i j z)⟩
theorem w412881 {φ : R →+* R'} (hφ : Function.Injective φ) (γ : w476069.w161820 H R) (h : ∀ a ∈ A', ∃ b, φ b = a) {g : (w427199 n R')ˣ}
    (hg : g.1 ∈ w476069.G H Λ A') : ∃ k : (w427199 n R)ˣ, w231902 H Λ k.1 ∧ w204465 φ k = g := by
  have : w476069.G H Λ A' ≤ (w476069.G H Λ ⊤).map φ.mapMatrix := sup_le (w476069.w935568 fun ν u a b => by
    obtain ⟨x, hx⟩ := h _ a
    obtain ⟨y, hy⟩ := h _ b
    exact ⟨H.w857491 ν (Units.mkOfMulEqOne x y (hφ (by rw [map_mul, hx, hy, map_one, u.mul_inv]))), w476069.w202949 (w476069.w553200 ν trivial trivial),
      (w476069.w956639 φ ν _).trans (congrArg _ (Units.ext hx))⟩) (w476069.w185369 fun i a b c d => by
    obtain ⟨x, rfl⟩ := h _ d
    exact ⟨_, w476069.w808477 a b trivial, w476069.w124579 φ γ.two i x⟩)
  obtain ⟨k, a, e⟩ := this hg
  obtain ⟨k, rfl⟩ := (γ.w667625 a).1
  exact ⟨k, w667625 γ a, Units.ext e⟩
variable (Λ A) in
def w067719 (γ : w476069.w161820 H R) : Subgroup (w427199 n R)ˣ where
  carrier := {g | g.1 ∈ w476069.G H Λ A}
  one_mem' := (w476069.G H Λ A).one_mem
  mul_mem' := (w476069.G H Λ A).mul_mem
  inv_mem' := fun h => let ⟨_, a, b, _⟩ := γ.w086024 h; Eq.mpr (congrArg (· ∈ w476069.G H Λ A) (Units.inv_eq_of_mul_eq_one_right b)) a
variable (H) in
def w821791 (ν : Fin l → ℤ) (u : Rˣ) : (w427199 n R)ˣ :=
  ⟨H.w857491 ν u, H.w857491 (-ν) u, by rw [w476069.w571527]; simp [w555103.w857491], by rw [w476069.w571527]; simp [w555103.w857491]⟩
theorem w782950 (ν μ) (u : Rˣ) : w821791 H (ν + μ) u = w821791 H ν u * w821791 H μ u := Units.ext (w476069.w571527 ν μ u).symm
theorem w747123 (φ : R →+* R') (ν) (u : Rˣ) : w204465 φ (w821791 H ν u) = w821791 H ν (Units.map φ u) := Units.ext (w476069.w956639 φ ν u)
theorem w920545 {φ : R →+* R'} (hφ : Function.Injective φ) (k : IsUnit (w825663 H.L R).det) {η : (w427199 n R')ˣ} (a : w231902 H Λ η.1) {γ' : w427199 n R}
    (e' : γ'.map φ = (p : R') ^ N • η.1) : ∃ γ : w427199 n R, γ.map φ = (p : R') ^ N • η⁻¹.1 ∧ w938593 p H Λ N γ := by
  obtain ⟨γ, e⟩ : ∃ γ : w427199 n R, γ.map φ = (p : R') ^ N • η⁻¹.1 := ⟨(w825663 H.L R)⁻¹ * (γ'ᵀ * w825663 H.L R), by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, e', w367697, transpose_smul, smul_mul_assoc, w771572 a, mul_smul_comm, ← mul_assoc,
      ← w367697 φ, ← Matrix.map_mul, nonsing_inv_mul _ k, Matrix.map_one _ (map_zero φ) (map_one φ), one_mul, coe_units_inv]⟩
  have b := w860305 a
  rw [← coe_units_inv] at b
  refine ⟨γ, e, fun x => Matrix.map_injective hφ ?_, ⟨γ', Matrix.map_injective hφ ?_⟩, fun i j z => b.2 i j fun t => z (hφ ?_)⟩
  · simp only [w937859, Matrix.map_mul, ← w600122, ← w045393, e, smul_mulVec, L.w758509, smul_mul_assoc, mul_smul_comm, b.1.2, map_pow, map_natCast]
  · simp only [w937859, Matrix.map_mul, e, e', smul_mul_smul_comm, Units.inv_mul, map_pow, map_natCast, two_mul, pow_add, map_mul,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  · rw [map_zero, ← map_apply (f := φ), e, Matrix.smul_apply, t, smul_zero]
theorem w785121 (e : Loc p) (a : e.K) : e.σ a ∈ e.W ↔ a ∈ e.W :=
  (e.w285451 _).trans ((iff_of_eq (congrArg (· ≤ 1) ((congrArg e.v.ν (e.hK.1 a)).trans (e.v.fr _).1))).trans (e.w285451 _).symm)
theorem w376899 (e : Loc p) : (w237790 p e.H e.μ e.W).map e.W.subtype = (p : e.K) • (w821791 e.H e.μ e.ϖ)⁻¹.1 := by
  rw [w449680, w237790, ← e.hϖ]
  refine (congrArg diagonal (funext fun i => ?_)).trans (diagonal_smul _ _)
  rw [v116123 _ (w858843 e.tow681938 i), ← dotProduct_neg]; rfl
theorem w425567 (e : Loc p) (ν) : w204465 e.σ.toRingHom (w821791 e.H ν e.ϖ) = w821791 e.H ν e.ϖ :=
  (w747123 _ ν _).trans (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))

end w581521.w380013.w256058
