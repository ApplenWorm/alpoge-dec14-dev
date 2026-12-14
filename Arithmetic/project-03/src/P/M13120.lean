module
public import P.M57040
public import P.M78028
public import P.M28587

@[expose] public section

noncomputable section

namespace w439130.w611278.v281166

open Matrix Complex w439130.w056416

variable {g M : ℕ}

def w470528 (κ : w985452 g M) (a : w935068 g M) : w034115 g :=
  w794249 M ^ (κ.2.1 a).val • w252331 M (κ.1 a)

def w468989 (κ : w985452 g M) (E : Fin g → w935068 g M) : w034115 g :=
  w794249 M ^ (κ.2.2.1 + ∑ i, κ.2.1 (E i)).val • w829896 M (κ.1 ∘ E)

def w139455 (κ : w985452 g M) (f : Frame g M) : w034115 g :=
  w794249 M ^ (κ.2.2.2 + ∑ s, κ.2.1 (f s)).val • w725268 M (κ.1 ∘ f)

private theorem w930359 {M : ℕ} (hM : 0 < M) : w794249 M ^ (8 * M ^ 2) = 1 := by
  rw [w794249, ← Complex.exp_nat_mul]
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem w985782 {M : ℕ} (hM : 0 < M) (k : ℕ) :
    w794249 M ^ (k : ZMod (8 * M ^ 2)).val = w794249 M ^ k := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod k (8 * M ^ 2), pow_add, pow_mul, w930359 hM, one_pow, one_mul]

private theorem w132052 (c : w594081 g → ℂ) (F : w594081 g → w034115 g) :
    w637918 (fun s => c s • F s) = (∏ s, c s) • w637918 F := by
  have h : w999892.v882934 (fun s => c s • F s) =
      algebraMap ℂ (w034115 g) (∏ s, c s) * w999892.v882934 F := by
    unfold w999892.v882934
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold w637918
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem w446586 (hM : 0 < M) (Γ : w398124 g M) (a : w935068 g M) :
    Γ.v576004 (w470528 Γ.w925134 a) = w252331 M a := by
  rw [w470528, w398124.w925134, w985782 hM, map_smul, ← Γ.w327721 a]

theorem w828271 (hM : 0 < M) (Γ : w398124 g M) (E : Fin g → w935068 g M) :
    Γ.v576004 (w468989 Γ.w925134 E) = w829896 M E := by
  have hk : ((Γ.w270132 : ZMod (8 * M ^ 2)) + ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))) =
      ((Γ.w270132 + ∑ i, Γ.exponent (E i) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.v576004 (w794249 M ^ ((Γ.w270132 : ZMod (8 * M ^ 2)) +
    ∑ i, (Γ.exponent (E i) : ZMod (8 * M ^ 2))).val • w829896 M (Γ.perm ∘ E)) = _
  rw [hk, w985782 hM, map_smul, ← Γ.w297639 E]

theorem w592080 (hM : 0 < M) (Γ : w398124 g M) (f : Frame g M) :
    Γ.v576004 (w139455 Γ.w925134 f) = w725268 M f := by
  have key : w725268 M f = w794249 M ^ (Γ.w118836 + ∑ s, Γ.exponent (f s)) •
      Γ.v576004 (w725268 M (Γ.perm ∘ f)) := by
    have hθ : (fun s => w252331 M (f s)) =
        fun s => w794249 M ^ Γ.exponent (f s) • Γ.v576004 (w252331 M (Γ.perm (f s))) :=
      funext fun s => Γ.w327721 (f s)
    rw [w725268, hθ, w132052, Γ.w531052, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have hk : ((Γ.w118836 : ZMod (8 * M ^ 2)) + ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))) =
      ((Γ.w118836 + ∑ s, Γ.exponent (f s) : ℕ) : ZMod (8 * M ^ 2)) := by
    push_cast
    rfl
  change Γ.v576004 (w794249 M ^ ((Γ.w118836 : ZMod (8 * M ^ 2)) +
    ∑ s, (Γ.exponent (f s) : ZMod (8 * M ^ 2))).val • w725268 M (Γ.perm ∘ f)) = _
  rw [hk, w985782 hM, map_smul, ← key]

end w439130.w611278.v281166
