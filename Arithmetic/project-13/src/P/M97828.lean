import P.M96875
import P.M95579
import P.M92991
import P.M16670

noncomputable section
namespace w439130.v262029.w945044
open NumberField Module w439130.w906888 w439130.w906888.w487073
open w439130.v896959 (w168457)
open w351061 (ht)

namespace w546717

variable {F : Type} [Field F] [NumberField F]

theorem w602543 (F : Type) [Field F] [NumberField F] : 1 ≤ w697787 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := w904142 F
  unfold w697787
  nlinarith

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← w487073.v631890.w587797.w637834, ← w487073.v631890.w587797.w637834,
    ← w487073.v631890.w587797.w637834, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd

theorem w773028 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← w487073.v631890.w587797.w637834, ← w487073.v631890.w587797.w637834] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

theorem w879351 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (w748277 x y⁻¹).trans_eq (by rw [(w487073.v631890.w164605 F).1 y])

theorem w137327 (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := ((w439130.V.v801307.w692435 F).2 x y).1

theorem w200685 (x : 𝓞 F) (n : ℕ) : w168457 (x ^ n) ≤ n * w168457 x := by
  induction n with
  | zero =>
    have h := ((w439130.V.v801307.w692435 F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, w439130.v023688]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [w137327 (x ^ n) x]

theorem w119883 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w168457 (g i) ≤ B) :
    w168457 (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((w439130.V.v801307.w692435 F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, w439130.v023688, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((w439130.V.v801307.w692435 F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (w168457 (g a)) (w168457 (∑ i ∈ s, g i)) ≤ B + s.card :=
        max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith

theorem w343477 {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]

theorem w242059 {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s)
    (he : 0 ≤ e)
    (w681963 : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 w681963 he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith

theorem w142587 (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))

omit [NumberField F] in
theorem w903696 (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))

theorem w016787 {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F}
    (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (w157548 : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S,
        -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (w343477 hU).toFinset ∪
      (w343477 hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (w343477 (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have w996282 : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have w168988 : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (w343477 (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ w168988,
    finsum_eq_sum_of_support_subset _ w996282]
  have w167635 : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := w157548 w
    have hU' := w142587 w hU
    have hn' := w142587 w (hn (b w))
    have hβ' := w142587 w (hβ (b w))
    have w755122 := w142587 w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow,
      Real.log_mul hβ'.ne' w755122.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by
            rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw =>
          (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => w167635 w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr

theorem w726331 {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hE : 1 ≤ E)
    (w771924 : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J +
        ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have w632629 : 0 ≤ J := by linarith
  have w076856 : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have w576147 : (1 : ℝ) ≤ A + 2 := by linarith
  have w099518 : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have w932243 : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := w242059 hA hA' hp hps hk w099518 hc hcc
  have w066881 := w242059 hA hA' hp hps zero_le_one h1s zero_le_one w932243
  have w894543 := w242059 zero_le_one w576147 hp hps zero_le_one h1s hc hcc
  have w258653 := w242059 zero_le_one w576147 hp hps hp hps zero_le_one w932243
  have w743280 := w242059 zero_le_one w576147 hp hps hp hps hc hcc
  have w399601 := w242059 zero_le_one w576147 hp hps zero_le_one h1s zero_le_one w932243
  have w605206 := w242059 zero_le_one w576147 zero_le_one h1s zero_le_one h1s zero_le_one w932243
  have w844132 := w242059 zero_le_one w576147 hk w099518 zero_le_one h1s hc hcc
  rw [← hK] at m1 w066881 w894543 w258653 w743280 w399601 w605206 w844132
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left w771924 (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left w771924 (by positivity)
  have w694113 : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have w033666 : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left w771924 (by positivity)
  have w574061 : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have w630743 := mul_le_mul_of_nonneg_right m1 w632629
  have w367541 := mul_le_mul_of_nonneg_right w066881 w632629
  have w030712 := mul_le_mul_of_nonneg_right w894543 w632629
  have w437510 := mul_le_mul_of_nonneg_right w258653 w632629
  have w908106 := mul_le_mul_of_nonneg_right w743280 w632629
  have w851291 := mul_le_mul_of_nonneg_right w399601 w632629
  have w572576 := mul_le_mul_of_nonneg_right w605206 w632629
  have w281852 := mul_le_mul_of_nonneg_right w844132 w632629
  have f2 := mul_le_mul_of_nonneg_right w066881 w076856
  have w182488 := mul_le_mul_of_nonneg_right w399601 w076856
  have w544219 := mul_le_mul_of_nonneg_right w605206 w076856
  have g2 : A * 1 * 1 * 1 ≤ K := w242059 hA hA' zero_le_one h1s zero_le_one h1s zero_le_one w932243
  have w972280 := mul_le_mul_of_nonneg_right g2 w076856
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end w546717

open w546717 in
theorem w107240 : w546717 := by
  classical
  intro hden hdom w900903 ζ φ _ _ A C F _ _ J z β a b w513829 hz hβ hzb hza
  have w400209 := w602543 F
  have hJ1 : 1 ≤ J := w400209.trans w513829
  have w632629 : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have w190810 : C ≤ max C 0 := le_max_left _ _
  have w579870 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have w100591 : ∀ f i, ht (z f i) ≤ max C 0 * J :=
      fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right w190810 w632629)
  have w971392 : ∀ f, ht (β f) ≤ max C 0 * J :=
      fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right w190810 w632629)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have w517532 : ∀ f, ∑ i, ht (z f i) + 2 * w697787 F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => w100591 f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w w653346 w467673 w633534 using fun f => hden F ζ (z f) ν (w517532 f)
  have w143865 : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (w653346 f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, w412062⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have w420811 : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 :=
      fun f => div_ne_zero (pow_ne_zero _ (w143865 f true)) (hβ f).1
  have w423507 : Θ ≠ 0 := by
    intro h0
    have h := w412062 v₀ (a v₀)
    rw [w420811, h0, map_zero] at h
    exact (w903696 v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, w416294, w646646, w790064, hlist, w775561, w326281⟩ :=
    w900903 F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have w770191 : (U : F) ≠ 0 := fun h => w416294 (by exact_mod_cast h)
  obtain ⟨w366876, w430840⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have w957351 : ∑ f, ht ((β f)⁻¹) + 2 * w697787 F ≤ w366876 := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((w487073.v631890.w164605 F).1 (β f)).trans_le (w971392 f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [w430840]; nlinarith
  obtain ⟨D, q, w221092, -, -⟩ := hden F φ (fun f => (β f)⁻¹) w366876 w957351
  have hD0 : (D true : F) ≠ 0 := fun h => (w221092 true).1 (by exact_mod_cast h)
  have w821411 : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((w221092 true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have w478482 : 0 ≤ (Fintype.card φ + 2 : ℝ) * w697787 F + A * ν + w366876 := by
    have : 0 ≤ w366876 := by rw [w430840]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ w697787 F := by linarith
    positivity
  have w529753 : w168457 (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * w697787 F + A * ν + w366876) + Fintype.card φ := by
    have h := w119883 Finset.univ (fun f => y f * n f true ^ A * q true f) w478482 fun f _ => by
      have h1 := w137327 (y f * n f true ^ A) (q true f)
      have h2 := w137327 (y f) (n f true ^ A)
      have h3 := w200685 (n f true) A
      have h4 : (A : ℝ) * w168457 (n f true) ≤ A * ν :=
          mul_le_mul_of_nonneg_left (w653346 f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((w221092 true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have w589652 : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * w697787 F + A * ν + w366876 + Fintype.card φ) +
      w366876 := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [w821411]; field_simp
    rw [hq]
    have h1 := w879351 ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := w439130.V.v801307.w726462 (∑ f, y f * n f true ^ A * q true f)
    have h3 := w439130.V.v801307.w726462 (D true)
    linarith [(w221092 true).2.1]
  have w163441 : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := w879351 ((n f false : F) ^ A) (β f * Θ)
    have h2 := w748277 (β f) Θ
    rw [w773028] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((w439130.V.v801307.w726462 _).trans (w653346 f false).2.1) (Nat.cast_nonneg A)
    linarith [w971392 f]
  have w144123 : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * w697787 F ≤
      Fintype.card φ * (A * ν + max C 0 * J +
          (((Fintype.card φ + 2 : ℝ) * w697787 F + A * ν + w366876 +
        Fintype.card φ) + w366876)) + (Fintype.card φ + 5) * w697787 F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤
          A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * w697787 F +
        A * ν + w366876 + Fintype.card φ) + w366876) by linarith [w163441 f, w589652])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, w053404, w156710, w438255⟩ := w726331 (Nat.cast_nonneg A)
      (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 w400209 w513829
  have w076243 : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (w565547 ζ φ A C : ℝ) := by
    unfold w565547
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have w333736 := mul_le_mul_of_nonneg_right w076243 w632629
  have w986768 := mul_le_mul_of_nonneg_right w076243 (by linarith : (0 : ℝ) ≤ w697787 F)
  have w820845 : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), w168457 x ≤ w565547 ζ φ A C * J :=
      fun x hx => by
    have h := hlist x hx
    rw [hν, w430840] at w144123
    linarith
  have w817497 := w820845 U List.mem_cons_self
  have w144222 := w820845 μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have w718295 : ∀ f, w168457 (g f) ≤ w565547 ζ φ A C * J := fun f => w820845 (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) :=
      fun v => by
    have h := w412062 v (a v)
    rw [w420811] at h
    have w867565 := w903696 v (w143865 (a v) true)
    have w932615 := w903696 v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) w932615.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (w467673 (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have w098827 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w188529 : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F,
      v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, w098827] at h
    linarith
  have w935347 := w016787 A (finrank ℚ F * (2 * w697787 F)) b w770191 w423507 (fun f => w143865 f false)
    (fun f => (hβ f).1) (fun w => w326281 w (b w))
    (fun f S hS => w633534 f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have w654338 := w487073.v631890.w315130 F (U : F) w770191
  have w812891 := w487073.v631890.w315130 F Θ w423507
  have w159769 : w439130.v023688 (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((w439130.V.v801307.w692435 F).2 U U).2.2.2.2.2.2.2.1 w416294
  have w036682 : w439130.V.w136331 β a b ≤ w439130.v023688
      (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * w697787 F := by
    unfold w439130.V.w136331
    linarith
  have w127258 : w439130.V.w136331 β a b / finrank ℚ F ≤
      w439130.v023688 (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * w697787 F := by
    rw [div_le_iff₀ w579870]
    have e : w439130.v023688 (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = w439130.v023688 (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ w579870.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * w697787 F, fun f s => w653346 f s,
    fun f => ⟨hy f, w718295 f⟩, ?_, ?_, w416294, w817497, w646646, ?_, w144222, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact w423507
  · rw [← hΘ, w775561]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f,
        (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, w423507]
    rw [← h]; ring
  · unfold w439130.w906888.w370835
    linarith

end w439130.v262029.w945044
