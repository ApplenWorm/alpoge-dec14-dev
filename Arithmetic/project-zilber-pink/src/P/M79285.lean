module
public import P.M91272
public import P.M70160
public import P.M95510
public import P.M42796
public import P.M98102

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w171399

open Classical in
theorem w686783 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (w134757 : 7 ≤ (P : ℕ)) {l : ℝ} (w667311 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (w262958 : Measurable U) (w721042 : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (w698407 : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (w459568 : ∀ e₁ e₂ : w131897 → ZMod (P : ℕ), w369767 (v908891 e₁ e₂) →
      w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.v886128.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.v886128.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.v886128.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : w131897 → ZMod ((P : ℕ) ^ 1)} (hE : w369767 (v908891 E₆ E')) {y : Fin 3 → w.W.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.v040221 P (y v)) (w.v886128.v896483 P 1 (fun (_ : Unit) => w710744 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - w074350 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {w518276 : w.W.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (w637941 P), Function.Injective nd →
      (∀ v, w546321 (w.ι P hP) ((w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L)) (w904492.v749107 (nd v)) = 0) →
      ∀ s : OnePoint (w637941 P), s ∉ Set.range nd →
      (w904492.v749107 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : w637941 P) = (w904492.v749107 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : w637941 P) →
      ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
        dist (w.v040221 P w518276) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.v040221 P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).v463997|) :
    dist (w.v040221 P (l⁻¹.toNNReal • w518276))
        (w.v886128.v896483 P 1 (Sum.elim (fun (_ : Unit) => w710744 f) (fun (_ : Unit) => w710744 g))
          (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))) ≤
      ∑ v, d v + (6 + δ) / l := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have w308160 : 0 < l := by linarith
  set χ : ZMod ((P : ℕ) ^ 1) ≃+* ZMod (P : ℕ) := ZMod.ringEquivCongr (pow_one (P : ℕ)) with hχ
  have w430034 : ∀ x : ZMod ((P : ℕ) ^ 1), w117678 (P : ℕ) 0 x = χ x := by
    intro x
    rw [w790421 (p := (P : ℕ)) (n := 0) x]
    exact RingHom.congr_fun (RingHom.ext_zmod (ZMod.castHom _ (ZMod (P : ℕ)))
      (χ : ZMod ((P : ℕ) ^ 1) →+* ZMod (P : ℕ))) x
  set e₁ : w131897 → ZMod (P : ℕ) := fun ω => χ (E₆ ω - 6 * E' ω) with he₁
  set e₂ : w131897 → ZMod (P : ℕ) := fun ω => χ (E' ω) with he₂
  have w286148 : w369767 (v908891 e₁ e₂) := by
    let g : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ ZMod (P : ℕ) × ZMod (P : ℕ) :=
      { toFun := fun x => (χ (x.1 - 6 * x.2), χ x.2)
        invFun := fun x => (χ.symm x.1 + 6 * χ.symm x.2, χ.symm x.2)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    exact hE.comp (w546029 g)
  have w706694 : ∀ k : ℕ, k ≤ 6 → ∀ ω,
      w117678 (P : ℕ) 0 (E₆ ω - ((6 - k : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) = e₁ ω + (k : ZMod (P : ℕ)) * e₂ ω := by
    intro k hk ω
    rw [w430034]
    simp only [he₁, he₂, Nat.cast_sub hk, map_sub, map_mul, map_natCast, map_ofNat]
    ring
  have w708934 : ∀ ω, w117678 (P : ℕ) 0 (E₆ ω) = e₁ ω + 6 * e₂ ω := by
    intro ω
    rw [w430034]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have htwo : ∀ ω, w117678 (P : ℕ) 0 (E₆ ω - 4 * E' ω) = e₁ ω + 2 * e₂ ω := by
    intro ω
    rw [w430034]
    simp only [he₁, he₂, map_sub, map_mul, map_ofNat]
    ring
  have w999879 : ∀ c : ZMod ((P : ℕ) ^ 1), w369767 fun ω => E₆ ω - c * E' ω := by
    intro c
    have h := w588881.w624495 hE (-c)
    have e : (fun ω => E₆ ω - c * E' ω) = fun ω => E₆ ω + -c * E' ω := by
      funext ω; ring
    rw [e]; exact h
  have hn3 : ∀ v : Fin 3, w074350 v ≤ 6 := by
    intro v; fin_cases v <;> simp [w074350]
  have w495259 : ∀ v : Fin 3, w.v886128.v896483 P 1 (fun (_ : Unit) => w710744 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - w074350 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.v886128.w173384 P U (fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [w883580.w178017.w343307, w883580.w178017.w782223 w.v886128 w134757 w262958 ⟨1, w721042⟩ (w999879 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact w706694 _ (hn3 v) ω
  have w222820 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast w698407 μ
  have w974577 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.v886128.v896483 P 1 (Sum.elim (fun (_ : Unit) => w710744 f) (fun (_ : Unit) => w710744 g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.v886128.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.v886128.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [w883580.w178017.w856610]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [w883580.w178017.w782223 w.v886128 w134757 hfm ⟨3, w222820⟩ (w369767.v206528 hE),
      w883580.w178017.w782223 w.v886128 w134757 hgm ⟨3, w974577⟩ (w999879 4)]
    have w833170 : (w117678 (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext w708934
    have w009678 : (w117678 (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [w833170, w009678]
  set nd : Fin 3 → OnePoint (w637941 P) := fun v => ((((w074350 v : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P)) with hnd
  set w501155 : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.v886128.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω with w833458
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (w085346 w134757)
  set z : OnePoint (w637941 P) → (w.A.res P).M.F := fun x => w501155 (Function.invFun nd x) with w080598
  have w525928 : ∀ v, z (nd v) = w501155 v := by
    intro v
    show w501155 (Function.invFun nd (nd v)) = w501155 v
    rw [Function.leftInverse_invFun hinj v]
  have w908846 : ∀ v, w546321 (w.ι P hP) ((w588881.w436603 (w074350 v)).map (Int.cast : ℤ → 𝓞 L)) (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [w546321, w588881.w436603, w904492.v749107, hnd, Matrix.map_apply]
  have w541091 : (((6 : ℤ) : w637941 P) : OnePoint (w637941 P)) ∉ Set.range nd := by
    rintro ⟨v, w573381⟩
    have h1 : (((w074350 v : ℕ) : ℤ) : w637941 P) = ((6 : ℤ) : w637941 P) := OnePoint.coe_injective w573381
    have h3 : (((6 - ((w074350 v : ℕ) : ℤ)) : ℤ) : w637941 P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (w637941 P) (P : ℕ)] at h3
    have w677075 : w074350 v ≤ 3 := by fin_cases v <;> simp [w074350]
    have hpos : (0 : ℤ) < 6 - ((w074350 v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP' : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast w134757
    omega
  have w167635 : (w904492.v749107 (((6 : ℤ) : w637941 P) : OnePoint (w637941 P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : w637941 P) =
      (w904492.v749107 (((6 : ℤ) : w637941 P) : OnePoint (w637941 P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : w637941 P) := by
    simp [w904492.v749107]
  have w172889 := hF nd hinj w908846 _ w541091 w167635 z
  have hinf : w926984 (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : w637941 P) : OnePoint (w637941 P)) =
      l.toNNReal • (w.v886128.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.v886128.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, w588881.w558245 P w501155 z w525928]
    exact w459568 e₁ e₂ w286148
  rw [hinf] at w172889
  have hsum : ∑ v, dist (w.v040221 P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [w525928]
    simp only [w833458]
    rw [← w495259 v, w.w048352]
    erw [w903466.v039638]
    rw [Real.coe_toNNReal _ w308160.le]
    exact mul_le_mul_of_nonneg_left (hy v) w308160.le
  have w850081 : ∑ v, (z (nd v)).v463997 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [w525928]
    simp only [w833458]
    rw [← w495259 v]
    erw [w560912.w064075]
    erw [w.v886128.w335658 P w134757 (fun _ => w228168 w262958 ⟨1, w721042⟩) (w588881.w866054 (w999879 _)), mul_zero]
  rw [w850081, abs_zero, add_zero] at w172889
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr w308160.le), inv_mul_cancel₀ w308160.ne', Real.toNNReal_one]
  have w266882 : w.v886128.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.v886128.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.v886128.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.v886128.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, w266882, w.w048352]
  erw [w903466.v039638]
  rw [Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ w308160.le]
  have key : dist (w.v040221 P w518276) (l.toNNReal • (w.v886128.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.v886128.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have w911673 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.v040221 P w518276) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr w308160.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end w171399

end w883580.Field.v690086
