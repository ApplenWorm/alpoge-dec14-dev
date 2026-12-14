import P.M38515

set_option autoImplicit false
noncomputable section
namespace w837530.Q.w549941
open Matrix Complex w581521 w175273
open w810138 (w613553 v460876 w300491 w238469 w073643)
open w228282 (w694113 low)
variable {g r : ℕ}

def η (g r : ℕ) : Fin (g + r) → ℤ := Fin.append (fun _ => 0) fun _ => 1
def ω (g r : ℕ) : w613553 (g + r) → ℤ := Sum.elim (η g r) fun i => -η g r i
theorem w254364 (i : Fin g) : η g r (Fin.castAdd r i) = 0 := Fin.append_left _ _ i
theorem w501970 (j : Fin r) : η g r (Fin.natAdd g j) = 1 := Fin.append_right _ _ j
theorem w705293 (i : Fin (g + r)) : ω g r (.inl i) = η g r i := rfl
theorem w864110 (i : Fin (g + r)) : ω g r (.inr i) = -η g r i := rfl
theorem w641236 (i : w613553 g) : ω g r (w694113 g r (.inl i)) = 0 := by
  rcases i with i | i
  exacts [w254364 i, neg_eq_zero.2 (w254364 i)]
theorem w442321 (j : Fin r) : ω g r (w694113 g r (.inr (.inl j))) = 1 := w501970 j
theorem w397828 (j : Fin r) : ω g r (w694113 g r (.inr (.inr j))) = -1 := congrArg Neg.neg (w501970 j)
theorem w138100 : -w228282.v599993 g r = diagonal fun a => (ω g r a : ℚ) := by
  ext a b
  obtain ⟨a, rfl⟩ := (w694113 g r).surjective a
  obtain ⟨b, rfl⟩ := (w694113 g r).surjective b
  rw [diagonal_apply]
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [w228282.v599993, w228282.v602622, w228282.w683382, w641236, w442321, w397828, one_apply]
  split_ifs <;> simp

section
variable {K : Type} [Field K] {s t : K}
def v674267 (t : K) : v460876 (g + r) K := diagonal fun a => t ^ ω g r a
theorem w879493 (h : s * t = 1) : (v674267 s : v460876 (g + r) K) * v674267 t = 1 := by
  simp only [v674267, diagonal_mul_diagonal, ← mul_zpow, h, _root_.one_zpow, diagonal_one]
def w391106 (t : K) : v460876 (g + r) K →ₗ[K] v460876 (g + r) K := LinearMap.mulLeftRight K (v674267 t, v674267 t⁻¹)
theorem w343873 (A : v460876 (g + r) K) : w391106 t A = v674267 t * A * v674267 t⁻¹ := LinearMap.mulLeftRight_apply _ _ _
theorem w513829 : (v674267 t : v460876 (g + r) K) * J _ K = J _ K * v674267 t⁻¹ := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [v674267, J, w705293, w864110, one_apply, e]
theorem w800715 (j : Fin r) : v674267 t *ᵥ low K g j = t • low K g j := funext fun a => by
  rw [v674267, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases e : a = .inl (Fin.natAdd g j)
  · rw [e, w705293, w501970, zpow_one]
  · rw [low, Pi.single_eq_of_ne e, mul_zero, mul_zero]
variable (h : t ≠ 0)
include h
theorem w934488 (A : v460876 (g + r) K) (a b) : w391106 t A a b = t ^ (ω g r a - ω g r b) * A a b := by
  rw [w343873, v674267, v674267, mul_diagonal, diagonal_mul, zpow_sub₀ h, _root_.inv_zpow, div_eq_mul_inv, mul_right_comm]
theorem w283938 (A C : v460876 (g + r) K) : w391106 t (A * C) = w391106 t A * w391106 t C := by
  simp only [w343873, mul_assoc]
  rw [← mul_assoc (v674267 t⁻¹) (v674267 t), w879493 (inv_mul_cancel₀ h), one_mul]
theorem w554814 (A : v460876 (g + r) K) : w391106 t⁻¹ (w391106 t A) = A := Matrix.ext fun a b => by
  rw [w934488 (inv_ne_zero h), w934488 h, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ h, _root_.one_zpow, one_mul]
end

theorem v477196 {t : ℚ} (h : t ≠ 0) {A : v460876 (g + r) ℚ} (p : w228282.w155687 A) : w228282.w155687 (w391106 t A) := by
  obtain ⟨a, c, b⟩ := p
  refine ⟨?_, c, fun j => ?_⟩
  · have u : ∀ s : ℚ, (v674267 s : v460876 (g + r) ℚ)ᵀ = v674267 s := fun s => diagonal_transpose _
    have v := w513829 (g := g) (r := r) (t := t⁻¹)
    have := congrArg (fun X => v674267 t⁻¹ * X * v674267 t⁻¹) a
    rw [inv_inv] at v
    simp only [mul_add, add_mul, mul_zero, zero_mul] at this
    rw [w238469, w343873, transpose_mul, transpose_mul, u, u, ← this, mul_assoc, mul_assoc, w513829, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), ← v]
    simp only [mul_assoc]
  · rw [w343873, ← mulVec_mulVec, ← mulVec_mulVec, w800715, mulVec_smul, b, mulVec_smul, mulVec_smul, w800715, smul_comm c, inv_smul_smul₀ h]
theorem w663098 {t : ℚ} (h : t ≠ 0) (A : v460876 (g + r) ℚ) : w228282.toC (w391106 t A) = w391106 (t : ℂ) (w228282.toC A) := Matrix.ext fun a b => by
  rw [w934488 (Rat.cast_ne_zero.2 h), w228282.toC, w228282.toC, map_apply, map_apply, w934488 h]
  push_cast
  rfl

section
variable {s t : ℂ} {T : w300491 (g + r)}
def v081207 (t : ℂ) (T : w300491 (g + r)) : w300491 (g + r) := of fun i j => t ^ η g r i * T i j * t ^ η g r j
theorem w985158 (h : s * t = 1) : v081207 s (v081207 t T) = T := Matrix.ext fun i j => by
  have e : ∀ k : ℤ, s ^ k * t ^ k = 1 := fun k => by rw [← mul_zpow, h, _root_.one_zpow]
  simp only [v081207, of_apply]
  linear_combination (T i j * (s ^ η g r j * t ^ η g r j)) * e (η g r i) + T i j * e (η g r j)
theorem w392675 (m : T ∈ w228282.w982834 g r) : v081207 t T ∈ w228282.w982834 g r := ⟨Matrix.ext fun i j => by
  simp only [v081207, transpose_apply, of_apply, m.1.apply i j]
  ring, by
  rw [show (v081207 t T).submatrix (Fin.castAdd r) (Fin.castAdd r) = T.submatrix (Fin.castAdd r) (Fin.castAdd r) from
    Matrix.ext fun i j => by simp [v081207, w254364]]
  exact m.2⟩
variable (h : t ≠ 0)
include h
theorem v407895 (a j) : w073643 (v081207 t T) a j = t ^ ω g r a * w073643 T a j * t ^ η g r j := by
  rcases a with i | i
  · rfl
  · by_cases e : i = j <;> simp [w073643, w864110, one_apply, e, zpow_ne_zero _ h]
theorem w149452 (u : star t = t) : w228282.w779923 (v081207 t T) = w391106 t (w228282.w779923 T) := by
  have f : w228282.w676138 (v081207 t T) = v674267 t * w228282.w676138 T * v674267 t := by
    ext a (j | j)
    · rw [v674267, mul_diagonal, diagonal_mul]
      exact v407895 h a j
    · rw [v674267, mul_diagonal, diagonal_mul, w864110]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [w228282.w676138, fromCols_apply_inr, of_apply, Fin.addCases_left]
        rw [v407895 h, star_mul', star_mul', star_zpow₀, star_zpow₀, u, w254364, neg_zero]
      · have := congrFun (w800715 (g := g) (t := t) j) a
        rw [v674267, mulVec_diagonal] at this
        simp only [w228282.w676138, fromCols_apply_inr, of_apply, Fin.addCases_right]
        rw [this, w501970, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one, mul_right_comm, mul_inv_cancel₀ h, one_mul]
  have c : (v674267 t : v460876 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = fromBlocks (I • 1) 0 0 (-I • 1) * v674267 t := by
    ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [v674267, one_apply, e, mul_comm]
  have i := w879493 (g := g) (r := r) (mul_inv_cancel₀ h)
  rw [w228282.w779923, w228282.w779923, f, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i, w343873, mul_assoc _ (v674267 t), c]
  simp only [mul_assoc]
  rw [← mul_assoc (v674267 t) (v674267 t⁻¹), i, one_mul]
end

variable {n : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲) {t : ℚ} (h : t ≠ 0)
include h in
theorem w320304 {k : ℕ} {x : w295602 n ℚ} (m : x ∈ w779923 D.L D.w ℚ k) : w391106 t (e.ρ x) = e.ρ (t ^ k • x) := Matrix.ext fun a b => by
  have q := (e.w059037 D.w).2.2 x
  rw [show ad D.L ℚ D.w *ᵥ x = _ from m, map_smul, e.inj.2.2.1, w138100] at q
  replace q := congrFun (congrFun q a) b
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at q
  rw [w934488 h, map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases z : e.ρ x a b = 0
  · rw [z, mul_zero, mul_zero]
  · rw [show ω g r a - ω g r b = k from Int.cast_injective (α := ℚ) (mul_right_cancel₀ z (by push_cast; linear_combination -q)),
      zpow_natCast]
def w479638 (i : t⁻¹.den = 1) : v200799 D μ₀ r B 𝔲 where
  ρ := w391106 t ∘ₗ e.ρ
  α := e.α
  σ μ := (v081207 t (e.σ μ).1, (e.σ μ).2)
  w419095 := ⟨e.w419095.1, fun A => (e.w419095.2 A).trans ⟨fun ⟨x, m, q⟩ => have m' := D.u.smul_mem (t ^ 2)⁻¹ m
    ⟨_, m', q.trans (((w320304 e h (D.low m')).trans (by rw [smul_inv_smul₀ (pow_ne_zero 2 h)])).symm)⟩,
    fun ⟨x, m, q⟩ => ⟨_, D.u.smul_mem (t ^ 2) m, q.trans (w320304 e h (D.low m))⟩⟩⟩
  w059037 x := ⟨v477196 h (e.w059037 x).1, (e.w059037 x).2.1, fun y => by
    simp only [LinearMap.comp_apply]
    rw [(e.w059037 x).2.2, map_sub, w283938 h, w283938 h]⟩
  inj := ⟨e.inj.1, fun x p => e.inj.2.1 x (by rw [← w554814 h (e.ρ x), show w391106 t (e.ρ x) = 0 from p, map_zero]), by
    rw [LinearMap.comp_apply, e.inj.2.2.1, w138100]
    ext a b
    rw [w934488 h]
    by_cases z : a = b <;> simp [z], e.inj.2.2.2⟩
  pt μ x := by
    have h' : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 h
    have k : w391106 (t : ℂ) ((2 * I) • ∑ i, μ i • w228282.toC (e.ρ (Pi.single i 1))) =
        (2 * I) • ∑ i, μ i • w228282.toC ((w391106 t ∘ₗ e.ρ) (Pi.single i 1)) := by
      simp only [map_smul, map_sum, LinearMap.comp_apply, w663098 h]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨m, rfl⟩
      exact ⟨⟨w392675 a.1, a.2⟩, b, (w149452 h' (star_ratCast t)).trans ((congrArg _ c).trans k)⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨m, q⟩ := (e.pt μ (v081207 (t : ℂ)⁻¹ x.1, x.2)).2 ⟨⟨w392675 a.1, a.2⟩, b,
        (w149452 (inv_ne_zero h') (by rw [star_inv₀, star_ratCast])).trans (by rw [c, ← k, w554814 h'])⟩
      exact ⟨m, by rw [← q]; exact Prod.ext (w985158 (mul_inv_cancel₀ h')).symm rfl⟩
  col := ((MulAction.bijective₀ (α := w613553 g → ℚ) h).bijOn_univ.comp e.col).congr fun v _ => funext fun i => by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, w934488 h, w641236, w397828, Finset.mul_sum]
    simp
  w502884 s m p j := by
    have := e.w502884 (t ^ 2 • s) (show _ *ᵥ _ = _ by rw [mulVec_smul, show _ *ᵥ s = _ from m, smul_comm]) (fun a b => w320304 e h m ▸ p a b) j
    rw [show s j = ((t⁻¹.num ^ 2 * ((t ^ 2 • s) j).num : ℤ) : ℚ) by
      push_cast
      rw [(Rat.den_eq_one_iff _).1 i, (Rat.den_eq_one_iff _).1 this, Pi.smul_apply, smul_eq_mul]
      field_simp]
    exact Rat.den_intCast _

end w837530.Q.w549941
