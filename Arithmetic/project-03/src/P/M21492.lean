module
public import P.M52630

@[expose] public section

namespace w439130.w611278

open Matrix

private theorem w483651 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g → ℝ)
    (j : Fin g) :
    (τ *ᵥ fun k => (q k : ℂ)) j =
      ((τ.map Complex.re *ᵥ q) j : ℂ) + ((τ.map Complex.im *ᵥ q) j : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]

private theorem w646297 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hB : IsUnit (τ.map Complex.im).det) (u : Fin g → ℂ) :
    u = (fun j => (((fun k => (u k).re) - τ.map Complex.re *ᵥ
        ((τ.map Complex.im)⁻¹ *ᵥ fun k => (u k).im)) j : ℂ)) +
      τ *ᵥ fun j => ((((τ.map Complex.im)⁻¹ *ᵥ fun k => (u k).im) j : ℝ) : ℂ) := by
  funext k
  apply Complex.ext
  · simp [w483651]
  · simp [w483651, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB]

private theorem w946501 {M : ℕ} (hM : 0 < M) (x : ℝ) :
    x + (M : ℝ) * ((-⌊x / M⌋ : ℤ) : ℝ) ∈ Set.Ico 0 (M : ℝ) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 := Int.sub_floor_div_mul_nonneg x hM'
  have h2 := Int.sub_floor_div_mul_lt x hM'
  push_cast
  constructor <;> linarith

theorem w517121 : w665666 := by
  intro g M τ hM hτ u
  have hB : IsUnit (τ.map Complex.im).det := hτ.2.det_pos.ne'.isUnit
  set b : Fin g → ℝ := (τ.map Complex.im)⁻¹ *ᵥ fun k => (u k).im
  set a : Fin g → ℝ := (fun k => (u k).re) - τ.map Complex.re *ᵥ b
  have hu : u = (fun j => (a j : ℂ)) + τ *ᵥ fun j => (b j : ℂ) :=
    w646297 hB u
  refine ⟨fun j => -⌊a j / M⌋, fun j => -⌊b j / M⌋,
    fun j => a j + (M : ℝ) * ((-⌊a j / M⌋ : ℤ) : ℝ),
    fun j => b j + (M : ℝ) * ((-⌊b j / M⌋ : ℤ) : ℝ),
    fun j => ⟨w946501 hM (a j), w946501 hM (b j)⟩, ?_⟩
  have hq : (fun j => ((b j + (M : ℝ) * ((-⌊b j / M⌋ : ℤ) : ℝ) : ℝ) : ℂ)) =
      (fun j => (b j : ℂ)) + fun j => (M : ℂ) * ((-⌊b j / M⌋ : ℤ) : ℂ) := by
    funext j
    push_cast
    rfl
  rw [hq, Matrix.mulVec_add, w695093]
  conv_lhs => rw [hu]
  funext j
  simp only [Pi.add_apply]
  push_cast
  ring

end w439130.w611278
