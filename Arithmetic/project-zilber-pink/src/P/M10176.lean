module
public import P.M99317

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff

private theorem w094640 (t : w574215 g → ℂ) : w503927 (w708874 t) = t := by
  funext p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rcases eq_or_ne i j with rfl | w713276
  · simp only [w503927, w412351, le_refl, dite_true, ite_true]
    ring
  · have hji : ¬ j ≤ i := fun h => w713276 (le_antisymm hij h)
    simp [w503927, w412351, hij, hji, w713276]

private theorem w649040 (x y : w594081 g → ℂ) : w144437 (x + y) = w144437 x + w144437 y := by
  simp only [w144437, w708874, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem w720182 (c : ℂ) (x : w594081 g → ℂ) : w144437 (c • x) = c • w144437 x := by
  simp only [w144437, w708874, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem w829829 (A B : Matrix (Fin g) (Fin g) ℂ) :
    w503927 (A + B) = w503927 A + w503927 B := by
  funext p
  simp only [w503927, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> ring

private theorem w379600 (c : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    w503927 (c • A) = c • w503927 A := by
  funext p
  simp only [w503927, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

private theorem w829993 (V : Matrix (Fin g) (Fin g) ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) :
    (Vᵀ * τ * V).IsSymm := by
  simp only [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hτ.eq, Matrix.mul_assoc]

private def w419259 (V : Matrix (Fin g) (Fin g) ℂ) : (w594081 g → ℂ) →ₗ[ℂ] w594081 g → ℂ where
  toFun := w717405 (fun τ => Vᵀ * τ * V) (fun _ => 1)
  map_add' x y := by
    funext o
    cases o with
    | none => simp [w717405]
    | some p =>
      simp only [w717405, Option.elim_some, Pi.add_apply, w649040, Matrix.mul_add, Matrix.add_mul,
        w829829]
  map_smul' c x := by
    funext o
    cases o with
    | none => simp [w717405, mul_assoc]
    | some p =>
      simp only [w717405, Option.elim_some, Pi.smul_apply, w720182, Matrix.mul_smul, Matrix.smul_mul,
        w379600, RingHom.id_apply]

private theorem w841303 {V W : Matrix (Fin g) (Fin g) ℂ} (h : W * V = 1) :
    (w419259 V).comp (w419259 W) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun o => ?_
  cases o with
  | none => simp [w419259, w717405]
  | some p =>
    change w503927 (Vᵀ * w144437 (w717405 (fun τ => Wᵀ * τ * W) (fun _ => 1) x) * V) p = x (some p)
    rw [w705547 (fun τ hτ => w829993 W hτ)]
    have hc : Vᵀ * (Wᵀ * w144437 x * W) * V = (W * V)ᵀ * w144437 x * (W * V) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hc, h, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, w144437, w094640]

private theorem w818405 (V : Matrix (Fin g) (Fin g) ℂ) {a b : Fin g} (hab : a ≤ b) (i j : Fin g) :
    (Vᵀ * w629181 ⟨(a, b), hab⟩ * V) i j = V a i * V b j + V b i * V a j := by
  simp only [w629181, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, ite_mul]

private theorem w437914 (U : Matrix (Fin g) (Fin g) ℤ) (o q : w594081 g) :
    ∃ n : ℤ, LinearMap.toMatrix' (w419259 (U.map ((↑) : ℤ → ℂ))) o q = n := by
  rw [LinearMap.toMatrix'_apply]
  cases q with
  | none =>
    have hB : w144437 (Pi.single (none : w594081 g) (1 : ℂ)) = 0 := by
      simp [w144437, w708874]
    cases o with
    | none => exact ⟨1, by simp [w419259, w717405]⟩
    | some p => exact ⟨0, by simp [w419259, w717405, hB, w503927]⟩
  | some q =>
    have hB : w144437 (Pi.single (some q) (1 : ℂ)) = w629181 q := by
      simp [w144437, w708874, Pi.single_apply]
    cases o with
    | none => exact ⟨0, by simp [w419259, w717405]⟩
    | some p =>
      obtain ⟨⟨i, j⟩, hij⟩ := p
      obtain ⟨⟨a, b⟩, hab⟩ := q
      have w573381 : w419259 (U.map ((↑) : ℤ → ℂ)) (Pi.single (some ⟨(a, b), hab⟩) 1) (some ⟨(i, j), hij⟩) =
          w503927 ((U.map ((↑) : ℤ → ℂ))ᵀ * w629181 ⟨(a, b), hab⟩ * U.map ((↑) : ℤ → ℂ))
            ⟨(i, j), hij⟩ := by
        change w503927 (_ * w144437 (Pi.single (some ⟨(a, b), hab⟩) (1 : ℂ)) * _) ⟨(i, j), hij⟩ = _
        rw [hB]
      rw [w573381]
      simp only [w503927]
      split_ifs with h
      · refine ⟨U a i * U b i, ?_⟩
        obtain rfl : i = j := h
        simp only [w818405 _ hab, Matrix.map_apply]
        push_cast
        ring
      · refine ⟨U a i * U b j + U b i * U a j, ?_⟩
        simp only [w818405 _ hab, Matrix.map_apply]
        push_cast
        ring

private theorem w013759 (U : Matrix (Fin g) (Fin g) ℤ) :
    ∃ n : ℤ, LinearMap.det (w419259 (U.map ((↑) : ℤ → ℂ))) = n := by
  choose M hM using w437914 U
  refine ⟨(Matrix.of M).det, ?_⟩
  have hA : LinearMap.toMatrix' (w419259 (U.map ((↑) : ℤ → ℂ))) = (Int.castRingHom ℂ).mapMatrix (Matrix.of M) :=
    Matrix.ext fun o q => by simp [hM]
  rw [← LinearMap.det_toMatrix', hA, ← RingHom.map_det]
  rfl

private theorem w945696 (V : Matrix (Fin g) (Fin g) ℂ) :
    w717405 (fun τ => Vᵀ * τ * V) (fun _ => 1) = ⇑(LinearMap.toContinuousLinearMap (w419259 V)) :=
  rfl

theorem w065289 (U : Matrix (Fin g) (Fin g) ℤ) :
    ContDiff ℂ ∞ (w717405 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) := by
  rw [w945696]
  exact ContinuousLinearMap.contDiff _

theorem w905554 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (x : w594081 g → ℂ) :
    LinearMap.det (fderiv ℂ (w717405 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (w594081 g → ℂ) →ₗ[ℂ] w594081 g → ℂ) = 1 ∨
      LinearMap.det (fderiv ℂ (w717405 (fun τ => (U.map ((↑) : ℤ → ℂ))ᵀ * τ * (U.map ((↑) : ℤ → ℂ))) (fun _ => 1)) x :
        (w594081 g → ℂ) →ₗ[ℂ] w594081 g → ℂ) = -1 := by
  rw [w945696, ContinuousLinearMap.fderiv, LinearMap.coe_toContinuousLinearMap]
  have hWV : (U⁻¹).map ((↑) : ℤ → ℂ) * U.map ((↑) : ℤ → ℂ) = 1 := by
    have h := congrArg (Int.castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul U hU)
    rw [map_mul, map_one] at h
    exact h
  obtain ⟨n, hn⟩ := w013759 U
  obtain ⟨m, hm⟩ := w013759 U⁻¹
  have hnm : (n : ℂ) * m = 1 := by
    rw [← hn, ← hm, ← LinearMap.det_comp, w841303 hWV, LinearMap.det_id]
  have hnm' : n * m = 1 := by exact_mod_cast hnm
  rw [hn]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm' with h | h <;> simp [h]

end w439130.w611278
