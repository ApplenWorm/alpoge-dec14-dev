module
public import P.M77087
public import P.M30952
public import P.M50435
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

namespace w171399

theorem w460979 {S p a b q₁ w073512 : ℝ} (hS : 100 ≤ S) (hp : 0 ≤ p) (w593925 : 0 < w073512)
    (ha : a ≤ p / q₁) (hb : b ≤ p / w073512) (hq₁ : 100 * p * S ^ 60 ≤ q₁) (w715305 : 4 * p * S ^ 20 ≤ w073512)
    (w985840 : w073512 * S ^ 40 ≤ q₁) : a + b + 12 * w073512 / q₁ ≤ v918804 S := by
  have hS1 : 1 ≤ S := by linarith
  set T : ℝ := S ^ 20 with hT
  have w571391 : 48 ≤ T := by
    have : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
    linarith
  have w404670 : 0 < T := by linarith
  have w560937 : S ^ 40 = T * T := by rw [hT]; ring
  have w264636 : S ^ 60 = T * T * T := by rw [hT]; ring
  have w775272 : 0 < q₁ := by
    have : 0 < w073512 * S ^ 40 := by rw [w560937]; positivity
    linarith
  have e1 : p / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ w775272 (by positivity)]
    rw [w264636] at hq₁
    nlinarith [mul_nonneg hp w404670.le, mul_nonneg (mul_nonneg hp w404670.le) w404670.le]
  have e2 : p / w073512 ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ w593925 (by positivity)]
    linarith
  have w694113 : 12 * w073512 / q₁ ≤ 1 / (4 * T) := by
    rw [div_le_div_iff₀ w775272 (by positivity)]
    rw [w560937] at w985840
    nlinarith [mul_nonneg w593925.le w404670.le]
  have w240723 : v918804 S = 1 / T := by
    unfold v918804
    rw [inv_pow, hT, one_div]
  rw [w240723]
  have w033666 : 1 / (4 * T) = 1 / 4 * (1 / T) := (one_div_mul_one_div 4 T).symm
  have w574061 : 0 < 1 / T := by positivity
  linarith

theorem w374996 {S L : ℝ} (hL : 2 ≤ L) (hS : 1 ≤ S) (w702144 : Real.log S ≤ L) :
    0 ≤ 20 * √L * √(1 + Real.log (√L * S)) + 2 ∧ 20 * √L * √(1 + Real.log (√L * S)) + 2 ≤ 41 * L := by
  have w262360 : 0 < L := by linarith
  have hsL : 0 < √L := Real.sqrt_pos.mpr w262360
  have w295353 : 1 ≤ √L := Real.one_le_sqrt.mpr (by linarith)
  have w307875 : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have w502370 : Real.log (√L * S) = Real.log √L + Real.log S := Real.log_mul hsL.ne' (by linarith)
  have w305160 : Real.log √L ≤ L := (Real.log_le_sub_one_of_pos hsL).trans (by linarith)
  have h0 : 0 ≤ Real.log (√L * S) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le w295353 hS)
  have w660186 : 1 + Real.log (√L * S) ≤ 3 * L := by linarith
  have key : √L * √(1 + Real.log (√L * S)) ≤ 2 * L := by
    rw [← Real.sqrt_mul w262360.le]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  refine ⟨by positivity, ?_⟩
  have e : 20 * √L * √(1 + Real.log (√L * S)) = 20 * (√L * √(1 + Real.log (√L * S))) := by ring
  rw [e]
  linarith

theorem w813744 {L l R : ℝ} {c₀ : ℕ} (hL : 2 ≤ L) (hl : 2 ≤ l) (w787851 : Real.log l ≤ L)
    (w221876 : 0 ≤ R) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (∑ _v : Fin 3, l * (l * L ^ c₀) +
      4000 * (((3 : ℕ) : ℝ) * (l * R + 3)) ^ 2 * Real.log (2 * ((6 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3)))) ≤
      l * L ^ (c₀ + 40) := by
  have w308160 : 0 < l := by linarith
  have w262360 : 0 < L := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr w308160.le), inv_mul_le_iff₀ w308160]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  set T : ℝ := l * R + 3 with hT
  have w828013 : 3 ≤ T := by have : 0 ≤ l * R := mul_nonneg w308160.le w221876; linarith
  have w438916 : T ≤ 42 * (l * L) := by
    have h1 : l * R ≤ l * (41 * L) := mul_le_mul_of_nonneg_left hR w308160.le
    have h2 : 4 ≤ l * L := by nlinarith
    linarith
  have w624923 : (1512 : ℝ) ≤ L ^ 11 := by
    have : (2 : ℝ) ^ 11 ≤ L ^ 11 := pow_le_pow_left₀ (by norm_num) hL 11
    norm_num at this ⊢; linarith
  have w341834 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos w262360).trans (by linarith)
  have w379370 : 2 * 6 * (3 * T) ≤ L ^ 11 * l * L := by
    have h1 : 2 * 6 * (3 * T) ≤ 1512 * (l * L) := by linarith
    have h2 : 1512 * (l * L) ≤ L ^ 11 * (l * L) := mul_le_mul_of_nonneg_right w624923 (by positivity)
    linarith
  have w463900 : Real.log (2 * 6 * (3 * T)) ≤ 13 * L := by
    have h1 := Real.log_le_log (by positivity) w379370
    rw [Real.log_mul (by positivity) w262360.ne', Real.log_mul (by positivity) w308160.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have w823810 : 0 ≤ Real.log (2 * 6 * (3 * T)) := Real.log_nonneg (by linarith)
  have hsq : (3 * T) ^ 2 ≤ (126 * (l * L)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hX : 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T)) ≤ 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by
    have := mul_le_mul hsq w463900 w823810 (by positivity)
    nlinarith
  set M : ℝ := L ^ c₀ with hM
  have hM1 : 1 ≤ M := one_le_pow₀ (by linarith)
  have hK : (2 : ℝ) ^ 37 ≤ L ^ 37 := pow_le_pow_left₀ (by norm_num) hL 37
  have hC : 8 ≤ L ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    norm_num at this; linarith
  have hsplit : L ^ (c₀ + 40) = M * L ^ 37 * L ^ 3 := by rw [hM, ← pow_add, ← pow_add]
  have w643367 : L * L * L = L ^ 3 := by ring
  have key : 3 * M + 825552000 * L ^ 3 ≤ M * L ^ 37 * L ^ 3 := by
    have h1 : M * L ^ 3 * 2 ^ 37 ≤ M * L ^ 3 * L ^ 37 :=
      mul_le_mul_of_nonneg_left hK (by positivity)
    have h2 : M ≤ M * L ^ 3 := by nlinarith
    have h3 : L ^ 3 ≤ M * L ^ 3 := by nlinarith
    nlinarith
  have w667311 : 0 ≤ l * l := by positivity
  calc (3 : ℝ) * (l * (l * M)) + 4000 * (3 * T) ^ 2 * Real.log (2 * 6 * (3 * T))
      ≤ 3 * (l * (l * M)) + 4000 * (126 * (l * L)) ^ 2 * (13 * L) := by linarith
    _ = (l * l) * (3 * M + 825552000 * L ^ 3) := by rw [← w643367]; ring
    _ ≤ (l * l) * (M * L ^ 37 * L ^ 3) := mul_le_mul_of_nonneg_left key w667311
    _ = l * (l * L ^ (c₀ + 40)) := by rw [hsplit]; ring

theorem w296589 {S L l R : ℝ} (hS : 100 ≤ S) (w147088 : L ≤ S) (hl : 1 ≤ l) (hR : R ≤ 41 * L) :
    (l⁻¹.toNNReal : ℝ) * (((3 : ℕ) : ℝ) * (l * R + 3) + 2 * ((3 : ℕ) : ℝ)) ≤ S ^ 7 := by
  have w308160 : 0 < l := by linarith
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr w308160.le), inv_mul_le_iff₀ w308160]
  push_cast
  have w214926 : 138 ≤ S ^ 6 := by
    have : (100 : ℝ) ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (by norm_num) hS 6
    norm_num at this; linarith
  have w115471 : 138 * S ≤ S ^ 7 := by
    have : S ^ 7 = S ^ 6 * S := by ring
    rw [this]; nlinarith
  have h1 : l * R ≤ l * (41 * S) := mul_le_mul_of_nonneg_left (by linarith) w308160.le
  have h2 : l * (138 * S) ≤ l * S ^ 7 := mul_le_mul_of_nonneg_left w115471 w308160.le
  nlinarith

open Classical in
theorem w686783 (w : w178017) {P : Nat.Primes} (w134757 : 7 ≤ (P : ℕ)) {l : ℝ} (w667311 : 2 ≤ l)
    {U : ℝ → ℝ≥0} (w262958 : Measurable U) (w721042 : ∀ μ, U μ ≤ 1) {f g : ℝ → ℝ≥0} (hfm : Measurable f)
    (hgm : Measurable g) (w698407 : ∀ μ, (f μ : ℝ) ≤ 3) (hg3 : ∀ μ, (g μ : ℝ) ≤ 3)
    (w459568 : ∀ e₁ e₂ : w131897 → ZMod (P : ℕ), w369767 (v908891 e₁ e₂) →
      w512847 (P : ℕ) (fun i => ((w074350 i : ℕ) : ℤ))
               (fun v => l.toNNReal • w.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
        l.toNNReal • (w.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω)))
    {E₆ E' : w131897 → ZMod ((P : ℕ) ^ 1)} (hE : w369767 (v908891 E₆ E')) {y : Fin 3 → w.A.M.F} {d : Fin 3 → ℝ}
    (hy : ∀ v, dist (w.A.w420401 P (y v)) (w.v896483 P 1 (fun (_ : Unit) => w710744 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - w074350 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω)) ≤ d v)
    {w518276 : w.A.M.F} {δ : ℝ}
    (hF : ∀ nd : Fin 3 → OnePoint (w637941 P), Function.Injective nd →
      (∀ v, w377981 (w588881.w436603 (w074350 v)) (w904492.v749107 (nd v)) = 0) → ∀ s : OnePoint (w637941 P), s ∉ Set.range nd →
      (w904492.v749107 s).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : w637941 P) = (w904492.v749107 s).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : w637941 P) →
      ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
        dist (w.A.w420401 P w518276) (w926984 (P : ℕ) (Finset.univ.image nd) z s) ≤
          ∑ v, dist (w.A.w420401 P (l.toNNReal • y v)) (z (nd v)) + 2 * ((3 : ℕ) : ℝ) + δ + |∑ v, (z (nd v)).v463997|) :
    dist (w.A.w420401 P (l⁻¹.toNNReal • w518276))
        (w.v896483 P 1 (Sum.elim (fun (_ : Unit) => w710744 f) (fun (_ : Unit) => w710744 g))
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
  have w495259 : ∀ v : Fin 3, w.v896483 P 1 (fun (_ : Unit) => w710744 U)
      (fun (_ : Unit) ω => E₆ ω - ((6 - w074350 v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E' ω) =
        w.w173384 P U (fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
    intro v
    rw [w178017.w343307, w178017.w782223 w w134757 w262958 ⟨1, w721042⟩ (w999879 _)]
    congr 1
    funext ω
    simp only [Function.comp_apply]
    exact w706694 _ (hn3 v) ω
  have w222820 : ∀ μ, f μ ≤ 3 := fun μ => by exact_mod_cast w698407 μ
  have w974577 : ∀ μ, g μ ≤ 3 := fun μ => by exact_mod_cast hg3 μ
  have hT : w.v896483 P 1 (Sum.elim (fun (_ : Unit) => w710744 f) (fun (_ : Unit) => w710744 g))
        (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω)) =
      w.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω) := by
    rw [w178017.w856610]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [w178017.w782223 w w134757 hfm ⟨3, w222820⟩ (w369767.v206528 hE),
      w178017.w782223 w w134757 hgm ⟨3, w974577⟩ (w999879 4)]
    have w833170 : (w117678 (P : ℕ) 0 ∘ E₆) = fun ω => e₁ ω + 6 * e₂ ω := funext w708934
    have w009678 : (w117678 (P : ℕ) 0 ∘ fun ω => E₆ ω - 4 * E' ω) = fun ω => e₁ ω + 2 * e₂ ω := funext htwo
    rw [w833170, w009678]
  set nd : Fin 3 → OnePoint (w637941 P) := fun v => ((((w074350 v : ℕ) : ℤ) : w637941 P) : OnePoint (w637941 P)) with hnd
  set w501155 : Fin 3 → (w.A.res P).M.F :=
    fun v => l.toNNReal • w.w173384 P U fun ω => e₁ ω + ((w074350 v : ℕ) : ZMod (P : ℕ)) * e₂ ω with w833458
  have hinj : Function.Injective nd := OnePoint.coe_injective.comp (w085346 w134757)
  set z : OnePoint (w637941 P) → (w.A.res P).M.F := fun x => w501155 (Function.invFun nd x) with w080598
  have w525928 : ∀ v, z (nd v) = w501155 v := by
    intro v
    show w501155 (Function.invFun nd (nd v)) = w501155 v
    rw [Function.leftInverse_invFun hinj v]
  have w908846 : ∀ v, w377981 (w588881.w436603 (w074350 v)) (w904492.v749107 (nd v)) = 0 := by
    intro v
    simp [w377981, w588881.w436603, w904492.v749107, hnd]
  have w541091 : (((6 : ℤ) : w637941 P) : OnePoint (w637941 P)) ∉ Set.range nd := by
    rintro ⟨v, w573381⟩
    have h1 : (((w074350 v : ℕ) : ℤ) : w637941 P) = ((6 : ℤ) : w637941 P) := OnePoint.coe_injective w573381
    have h3 : (((6 - ((w074350 v : ℕ) : ℤ)) : ℤ) : w637941 P) = 0 := by
      rw [Int.cast_sub, ← h1, sub_self]
    rw [CharP.intCast_eq_zero_iff (w637941 P) (P : ℕ)] at h3
    have w677075 : w074350 v ≤ 3 := by fin_cases v <;> simp [w074350]
    have hpos : (0 : ℤ) < 6 - ((w074350 v : ℕ) : ℤ) := by omega
    have hle := Int.le_of_dvd hpos h3
    have hP : (7 : ℤ) ≤ ((P : ℕ) : ℤ) := by exact_mod_cast w134757
    omega
  have w167635 : (w904492.v749107 (((6 : ℤ) : w637941 P) : OnePoint (w637941 P))).1 * ((((6, 1) : ℤ × ℤ).2 : ℤ) : w637941 P) =
      (w904492.v749107 (((6 : ℤ) : w637941 P) : OnePoint (w637941 P))).2 * ((((6, 1) : ℤ × ℤ).1 : ℤ) : w637941 P) := by
    simp [w904492.v749107]
  have w172889 := hF nd hinj w908846 _ w541091 w167635 z
  have hinf : w926984 (P : ℕ) (Finset.univ.image nd) z (((6 : ℤ) : w637941 P) : OnePoint (w637941 P)) =
      l.toNNReal • (w.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω)) := by
    rw [hnd, w588881.w558245 P w501155 z w525928]
    exact w459568 e₁ e₂ w286148
  rw [hinf] at w172889
  have hsum : ∑ v, dist (w.A.w420401 P (l.toNNReal • y v)) (z (nd v)) ≤ l * ∑ v, d v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [w525928]
    simp only [w833458]
    rw [← w495259 v, v746865.w817772, w903466.v039638, Real.coe_toNNReal _ w308160.le]
    exact mul_le_mul_of_nonneg_left (hy v) w308160.le
  have w850081 : ∑ v, (z (nd v)).v463997 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [w525928]
    simp only [w833458]
    rw [← w495259 v, w560912.w064075,
      w.w335658 P w134757 (fun _ => w228168 w262958 ⟨1, w721042⟩) (w588881.w866054 (w999879 _)), mul_zero]
  rw [w850081, abs_zero, add_zero] at w172889
  have hinv : l⁻¹.toNNReal * l.toNNReal = 1 := by
    rw [← Real.toNNReal_mul (inv_nonneg.mpr w308160.le), inv_mul_cancel₀ w308160.ne', Real.toNNReal_one]
  have w266882 : w.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω) =
      l⁻¹.toNNReal • (l.toNNReal • (w.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
        w.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω))) := by
    rw [smul_smul, hinv, one_smul]
  rw [hT, w266882, v746865.w817772, w903466.v039638, Real.toNNReal_inv, NNReal.coe_inv,
    Real.coe_toNNReal _ w308160.le]
  have key : dist (w.A.w420401 P w518276) (l.toNNReal • (w.w173384 P f (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂
      w.w173384 P g (fun ω => e₁ ω + 2 * e₂ ω))) ≤ l * ∑ v, d v + (6 + δ) := by
    have w911673 : (2 : ℝ) * ((3 : ℕ) : ℝ) = 6 := by norm_num
    linarith
  calc l⁻¹ * dist (w.A.w420401 P w518276) _ ≤ l⁻¹ * (l * ∑ v, d v + (6 + δ)) :=
        mul_le_mul_of_nonneg_left key (inv_nonneg.mpr w308160.le)
    _ = ∑ v, d v + (6 + δ) / l := by field_simp

end w171399

end w883580
