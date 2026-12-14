module
public import P.M48005
public import P.M59562

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

def w365219 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((w905737 n + α) ⬝ᵥ τ *ᵥ (w905737 n + α)) +
    2 * Real.pi * I * ((w905737 n + α) ⬝ᵥ (z + β)))

def w927379 (M : ℕ) (a : Fin g → Fin M) : Fin g → ℂ := fun j => ((a j : ℕ) : ℂ) / M

theorem w824486 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : w935068 g M) :
    w304546 M τ z c = w365219 τ (w927379 M c.1) (w927379 M c.2) z := by
  unfold w304546 w365219
  rfl

theorem w232108 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (k : Fin g → ℤ) : w365219 τ (α + w905737 k) β z = w365219 τ α β z := by
  unfold w365219
  have key := (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ =>
    exp (Real.pi * I * ((w905737 n + α) ⬝ᵥ τ *ᵥ (w905737 n + α)) +
      2 * Real.pi * I * ((w905737 n + α) ⬝ᵥ (z + β))))
  simp only [Equiv.coe_addRight] at key
  rw [← key]
  congr 1
  ext n
  have : w905737 (n + k) + α = w905737 n + (α + w905737 k) := by
    ext j; simp [w905737]; ring
  rw [this]

theorem w640359 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (l : Fin g → ℤ) : w365219 τ α (β + w905737 l) z =
      exp (2 * Real.pi * I * (α ⬝ᵥ w905737 l)) * w365219 τ α β z := by
  unfold w365219
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  have hint : exp (2 * Real.pi * I * (w905737 n ⬝ᵥ w905737 l)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨∑ j, n j * l j, ?_⟩
    simp only [w905737, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc _ = exp (Real.pi * I * ((w905737 n + α) ⬝ᵥ τ *ᵥ (w905737 n + α)) +
        2 * Real.pi * I * ((w905737 n + α) ⬝ᵥ (z + β)) +
        2 * Real.pi * I * (α ⬝ᵥ w905737 l)) *
        exp (2 * Real.pi * I * (w905737 n ⬝ᵥ w905737 l)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [dotProduct_add, add_dotProduct]; ring
    _ = _ := by rw [hint, mul_one]; congr 1; ring

theorem w121944 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v w : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ w = w ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

theorem w485327 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) : w365219 τ α β z =
      exp (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + β))) *
        w365219 τ 0 0 (z + τ *ᵥ α + β) := by
  unfold w365219
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  congr 1
  have h := w121944 hτ α (w905737 n)
  simp only [add_zero, dotProduct_add, add_dotProduct, mulVec_add] at h ⊢
  rw [h]
  ring

theorem w358535 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (n : Fin g → ℤ) : w365219 τ α β (z + w905737 n) =
      exp (2 * Real.pi * I * (α ⬝ᵥ w905737 n)) * w365219 τ α β z := by
  rw [← w640359]
  have hz : z + w905737 n + β = z + (β + w905737 n) := by abel
  unfold w365219
  rw [hz]

theorem w522241 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) (n : Fin g → ℤ) : w365219 τ α β (z + τ *ᵥ w905737 n) =
      exp (-(Real.pi * I * (w905737 n ⬝ᵥ τ *ᵥ w905737 n)) -
        2 * Real.pi * I * (w905737 n ⬝ᵥ (z + β))) * w365219 τ α β z := by
  unfold w365219
  rw [← tsum_mul_left]
  have key := (Equiv.addRight n).tsum_eq (fun m : Fin g → ℤ =>
    exp (-(Real.pi * I * (w905737 n ⬝ᵥ τ *ᵥ w905737 n)) -
        2 * Real.pi * I * (w905737 n ⬝ᵥ (z + β))) *
      exp (Real.pi * I * ((w905737 m + α) ⬝ᵥ τ *ᵥ (w905737 m + α)) +
        2 * Real.pi * I * ((w905737 m + α) ⬝ᵥ (z + β))))
  rw [← key]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [← Complex.exp_add]
  congr 1
  have w573381 : w905737 (m + n) = w905737 m + w905737 n := by
    ext j; simp [w905737]
  have h1 := w121944 hτ (w905737 m) (w905737 n)
  have h2 := w121944 hτ α (w905737 n)
  rw [w573381]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [h1, h2]
  ring

private lemma w198000 (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    w330729 1 τ u = w365219 τ 0 0 := by
  ext z
  unfold w330729 w365219
  have key := (Equiv.addRight u).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * ((w905737 m + 0) ⬝ᵥ τ *ᵥ (w905737 m + 0)) +
      2 * Real.pi * I * ((w905737 m + 0) ⬝ᵥ (z + 0))))
  rw [← key]
  congr 1
  ext m
  have hw : (fun j => ((m j : ℤ) : ℂ) + ((u j : ℤ) : ℂ) / ((1 : ℕ) : ℂ)) = w905737 (m + u) := by
    ext j; simp [w905737]
  dsimp only
  rw [hw]
  simp only [Equiv.coe_addRight, Nat.cast_one, mul_one, add_zero]

private lemma w515650 (τ : Matrix (Fin g) (Fin g) ℂ) :
    Set.range (w330729 1 τ) = {w365219 τ 0 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, w198000]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem w159796 (w477261 : w757716) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (α β : Fin g → ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + w905737 n) = exp (2 * Real.pi * I * (α ⬝ᵥ w905737 n)) * f z)
    (h₂ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ), f (z + τ *ᵥ w905737 n) =
      exp (-(Real.pi * I * (w905737 n ⬝ᵥ τ *ᵥ w905737 n)) -
        2 * Real.pi * I * (w905737 n ⬝ᵥ (z + β))) * f z) :
    ∃ s : ℂ, ∀ z, f z = s * w365219 τ α β z := by
  set e : Fin g → ℂ := τ *ᵥ α with he
  set h : (Fin g → ℂ) → ℂ := fun w =>
    exp (-(Real.pi * I * (α ⬝ᵥ e) + 2 * Real.pi * I * (α ⬝ᵥ (w - e)))) * f (w - e - β) with hh
  have hdiff : Differentiable ℂ h := by
    have w745081 : Differentiable ℂ fun w : Fin g → ℂ => α ⬝ᵥ (w - e) := by
      unfold dotProduct; fun_prop
    have hf' : Differentiable ℂ fun w : Fin g → ℂ => f (w - e - β) :=
      hf.comp ((differentiable_id.sub_const e).sub_const β)
    exact ((w745081.const_mul _).const_add _).neg.cexp.mul hf'
  have w378092 : w182735 1 τ h := by
    refine ⟨hdiff, fun m w => ⟨?_, ?_⟩⟩
    · have hw : w + w905737 m - e - β = (w - e - β) + w905737 m := by abel
      simp only [hh, hw, h₁, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [dotProduct_add, dotProduct_sub]
      ring_nf
    · have hw : w + τ *ᵥ w905737 m - e - β = (w - e - β) + τ *ᵥ w905737 m := by abel
      have hs := w121944 hτ.1 α (w905737 m)
      simp only [hh, hw, h₂, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [he, dotProduct_add, dotProduct_sub, sub_add_cancel, Nat.cast_one, mul_one]
      rw [hs]
      ring_nf
  have hmem := w477261 g 1 τ one_pos hτ h w378092
  rw [w515650, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun z => ?_⟩
  have hz := congrFun hs (z + e + β)
  have hz' : z + e + β - e - β = z := by abel
  simp only [Pi.smul_apply, smul_eq_mul, hh, hz'] at hz
  rw [w485327 hτ.1, ← he, mul_left_comm, hz, ← mul_assoc,
    ← Complex.exp_add]
  have : z + e + β - e = z + β := by abel
  rw [this]
  simp


def w915798 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M := fun j =>
  ⟨(u j % (M : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma w934697 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    (((w915798 M hM u j : ℕ)) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  have h : (((u j % (M : ℤ)).toNat : ℕ) : ℤ) = u j % (M : ℤ) := Int.toNat_of_nonneg h1
  simp only [w915798]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h

private lemma w817846 (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℂ) / M) =
      w927379 M (w915798 M hM u) + w905737 (fun j => u j / (M : ℤ)) := by
  ext j
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : ((u j : ℤ) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) + (M : ℂ) * ((u j / (M : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (u j) (M : ℤ)).symm
  rw [Pi.add_apply]
  simp only [w927379, w905737, w934697]
  rw [hu]
  field_simp

theorem w182540 (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) :
    w365219 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) z =
      exp (2 * Real.pi * I *
        (w927379 M (w915798 M hM u) ⬝ᵥ w905737 (fun j => v j / (M : ℤ)))) *
        w304546 M τ z (w915798 M hM u, w915798 M hM v) := by
  rw [w817846 M hM u, w817846 M hM v,
    w232108, w640359, w824486]

theorem w416573 (M : ℕ) (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) (u v : Fin g → ℤ) :
    Differentiable ℂ (w365219 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M)) := by
  have h : w365219 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) = fun z =>
      exp (2 * Real.pi * I *
        (w927379 M (w915798 M hM u) ⬝ᵥ w905737 (fun j => v j / (M : ℤ)))) *
        w304546 M τ z (w915798 M hM u, w915798 M hM v) := by
    ext z; exact w182540 M hM τ u v z
  rw [h]
  exact (w429382.w093723 hτ.2 _).const_mul _

theorem w727874 (M : ℕ) (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) (u v : Fin g → ℤ)
    (P : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun z =>
      w365219 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) (P *ᵥ z) :=
  (w416573 M hM hτ u v).comp (P.mulVecLin.toContinuousLinearMap.differentiable)

end w439130.w611278
