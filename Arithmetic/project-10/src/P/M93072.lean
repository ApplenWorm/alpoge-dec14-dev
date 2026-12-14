module
public import P.M48077

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.v631890
open w439130.V w439130.V.v801307 NumberField Module w351061
open w439130.v896959 (w168457 w627752)

namespace w507185

variable {F : Type} [Field F] [NumberField F]

theorem w120012 (w727006 : w291650) (x y : 𝓞 F) : w168457 (x * y) ≤ w168457 x + w168457 y := ((w727006 F).2 x y).1

theorem w880773 (w727006 : w291650) (x y : 𝓞 F) : w168457 (x + y) ≤ max (w168457 x) (w168457 y) + 1 := ((w727006 F).2 x y).2.1

theorem w779849 (w727006 : w291650) (x : 𝓞 F) : 0 ≤ w168457 x := ((w727006 F).2 x x).2.2.2.1

theorem w915451 (w727006 : w291650) (x y : 𝓞 F) (hy : y ≠ 0) :
    w168457 x ≤ w168457 (x * y) + ((finrank ℚ F : ℝ) - 1) * w168457 y := ((w727006 F).2 x y).2.2.2.2.1 hy

theorem w500956 (w727006 : w291650) (x : 𝓞 F) (hx : x ≠ 0) :
    v023688 (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) :=
  ((w727006 F).2 x x).2.2.2.2.2.2.2.1 hx

theorem w763320 (w727006 : w291650) (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) :
    w168457 x ≤ L ↔ ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L := ((w727006 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem w214858 (w727006 : w291650) : w168457 (0 : 𝓞 F) = 0 := by
  have h := ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 0
  simpa [v023688] using h

theorem w915336 (w727006 : w291650) : w168457 (1 : 𝓞 F) = 0 := by
  have h := ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 1
  simpa [v023688] using h

theorem w783478 (w727006 : w291650) (x : 𝓞 F) (n : ℕ) : w168457 (x ^ n) ≤ n * w168457 x := by
  induction n with
  | zero => simp [w915336 w727006]
  | succ n ih =>
    rw [pow_succ]
    have := w120012 w727006 (x ^ n) x
    push_cast
    linarith

theorem w783657 (w727006 : w291650) {ι : Type} (s : Finset ι) (x : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ i ∈ s, w168457 (x i) ≤ B) : w168457 (∑ i ∈ s, x i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w214858 w727006, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := w880773 w727006 (x a) (∑ i ∈ s, x i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (w168457 (x a)) (w168457 (∑ i ∈ s, x i)) ≤ B + s.card := max_le (by linarith) h3
    push_cast
    linarith

theorem w380869 (w727006 : w291650) (w580392 : w587797) (n y : 𝓞 F) (x : F) (B : ℝ) (hB : 0 ≤ B)
    (hx : ht x ≤ B) (hy : (y : F) = n * x) : w168457 y ≤ w168457 n + finrank ℚ F * B := by
  have hL : 0 ≤ w168457 n + finrank ℚ F * B := add_nonneg (w779849 w727006 n) (by positivity)
  refine (w763320 w727006 y _ hL).2 fun v => ?_
  have hn := (w763320 w727006 n (w168457 n) (w779849 w727006 n)).1 le_rfl v
  have hxv : v x ≤ Real.exp (finrank ℚ F * B) := by
    by_cases hx0 : x = 0
    · simp [hx0, Real.exp_nonneg]
    · have hpos : 0 < v x := InfinitePlace.pos_iff.2 hx0
      have habs := (w580392 F).2 x hx0 v
      have w463900 : Real.log (v x) ≤ finrank ℚ F * B :=
        (le_abs_self _).trans (habs.trans (mul_le_mul_of_nonneg_left hx (by positivity)))
      exact (Real.log_le_iff_le_exp hpos).1 w463900
  rw [hy, map_mul, Real.exp_add]
  exact mul_le_mul hn hxv (apply_nonneg v x) (Real.exp_nonneg _)

theorem w463908 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem w218321 (w : FinitePlace F) (x : 𝓞 F) : Real.log (w (x : F)) ≤ 0 :=
  Real.log_nonpos (apply_nonneg w _) (w463908 w x)

theorem v483019 {ι : Type} [Fintype ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S → ∀ i, w (x i) = 1 := by
  classical
  refine ⟨Finset.univ.biUnion fun i => (FinitePlace.hasFiniteMulSupport (hx i)).toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 h⟩)

theorem v966319 {S : Finset (FinitePlace F)} (g : FinitePlace F → ℝ) (hg : ∀ w, w ∉ S → g w = 0) :
    ∑ᶠ w, g w = ∑ w ∈ S, g w :=
  finsum_eq_sum_of_support_subset g fun w hw => by
    by_contra h
    exact hw (hg w h)


theorem w993337 {ζ φ : Type} [Fintype φ] (S : Finset (FinitePlace F)) (n : φ → 𝓞 F) (z : φ → ζ → F)
    (b : FinitePlace F → φ) (K : ℝ) (hb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1)
    (hK : ∀ f, -∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) ≤ K * w627752 F)
    (hS : ∀ w, w ∉ S → ∀ f, w (n f : F) = 1) :
    -(Fintype.card φ * (K * w627752 F)) ≤ ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
  classical
  have hf : ∀ f, ∑ᶠ (w : FinitePlace F) (_ : ∀ i, w (z f i) ≤ 1), Real.log (w (n f : F)) =
      ∑ w ∈ S, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 := fun f => by
    calc _ = ∑ᶠ w : FinitePlace F, if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0 :=
          finsum_congr fun w => finsum_eq_if
      _ = _ := v966319 _ fun w hw => by simp [hS w hw f]
  have w167635 : ∀ w : FinitePlace F,
      ∑ f, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤ Real.log (w (n (b w) : F)) := by
    intro w
    calc _ ≤ ∑ f, if f = b w then Real.log (w (n f : F)) else 0 := Finset.sum_le_sum fun f _ => by
          by_cases hfb : f = b w
          · subst hfb
            simp [hb w]
          · simp only [hfb, ↓reduceIte]
            split_ifs
            · exact w218321 w _
            · exact le_rfl
      _ = _ := by simp
  have h1 : ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) ≤
      ∑ w ∈ S, Real.log (w (n (b w) : F)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => w167635 w
  have h2 : ∑ _f : φ, -(K * w627752 F) ≤
      ∑ f, ∑ w ∈ S, (if ∀ i, w (z f i) ≤ 1 then Real.log (w (n f : F)) else 0) :=
    Finset.sum_le_sum fun f _ => by
      rw [← hf f]
      linarith [hK f]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith

theorem w443282 (w : FinitePlace F) (n N β : F) (A : ℕ) (hn : n ≠ 0) (hN : N ≠ 0) (hβ : β ≠ 0) :
    Real.log (w (n ^ A * (N * β⁻¹))) = A * Real.log (w n) + Real.log (w N) - Real.log (w β) := by
  have h1 : 0 < w n := FinitePlace.pos_iff.2 hn
  have h2 : 0 < w N := FinitePlace.pos_iff.2 hN
  have h3 : 0 < w β := FinitePlace.pos_iff.2 hβ
  simp only [map_mul, map_pow, map_inv₀]
  rw [Real.log_mul (pow_pos h1 A).ne' (mul_pos h2 (inv_pos.2 h3)).ne', Real.log_mul h2.ne' (inv_pos.2 h3).ne',
    Real.log_pow, Real.log_inv]
  ring

omit [NumberField F] in
theorem w125421 (v : InfinitePlace F) (N Θ : F) (hN : N ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (v (N * Θ)) = Real.log (v N) + Real.log (v Θ) := by
  rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.2 hN).ne' (InfinitePlace.pos_iff.2 hΘ).ne']


end w507185

open w507185 in
theorem w593657 : w507185 := by
  intro w727006 common w580392 product absNorm coprime quotient reduce infinite ζ φ _ _ d A C
  classical
  obtain ⟨K₁, hK₁⟩ := coprime d ζ
  obtain ⟨C₀, hC₀, w491196⟩ : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ C ≤ C₀ := ⟨max C 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨K₁', w492555, w846991⟩ : ∃ K : ℝ, 0 ≤ K ∧ K₁ ≤ K := ⟨max K₁ 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨w685884, w280082⟩ := infinite ζ φ d A (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1)
  obtain ⟨w783627, w552198⟩ := quotient d φ
  obtain ⟨w738794, w205450⟩ := reduce d φ
  obtain ⟨w583167, w789317, w062047⟩ : ∃ K : ℝ, 0 ≤ K ∧ w783627 ≤ K := ⟨max w783627 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨w746536, w996108, w710550⟩ : ∃ K : ℝ, 0 ≤ K ∧ w738794 ≤ K := ⟨max w738794 0, le_max_right _ _, le_max_left _ _⟩
  obtain ⟨c, w839225⟩ : ∃ c : ℝ, c = Fintype.card φ := ⟨_, rfl⟩
  have hc : 0 ≤ c := w839225 ▸ Nat.cast_nonneg _
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have w492223 : (0 : ℝ) ≤ w685884 := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  obtain ⟨w482318, w276968⟩ : ∃ B : ℝ, B = 2 * d * c * C₀ := ⟨_, rfl⟩
  have w117570 : 0 ≤ w482318 := by rw [w276968]; positivity
  obtain ⟨X₀, w947529⟩ : ∃ X : ℝ, X = w685884 + A * w685884 + w482318 + c := ⟨_, rfl⟩
  have w640087 : 0 ≤ X₀ := by rw [w947529]; positivity
  have hAK : 0 ≤ (A : ℝ) * K₁' * (C₀ + 1) := by positivity
  have w634052 : 0 ≤ (d : ℝ) * w583167 * (X₀ + 1) := by positivity
  obtain ⟨Y, w850221⟩ : ∃ Y : ℝ, Y = X₀ + 1 + A * K₁' * (C₀ + 1) + w482318 + w583167 + d * w583167 * (X₀ + 1) := ⟨_, rfl⟩
  have hY : X₀ + 1 ≤ Y := by linarith
  have w597482 : 0 ≤ Y := by linarith
  have w746910 : 0 ≤ w583167 * (X₀ + 1) := by positivity
  have w916219 : 0 ≤ w746536 * Y := by positivity
  have w337552 : 0 ≤ (A : ℝ) * c * K₁' := by positivity
  obtain ⟨w625294, w088263⟩ : ∃ N : ℝ, N = w685884 + w583167 * (X₀ + 1) + w746536 * Y + w583167 + A * c * K₁' := ⟨_, rfl⟩
  refine ⟨⌈w625294⌉₊, ?_⟩
  have w147566 : w625294 ≤ (⌈w625294⌉₊ : ℝ) := Nat.le_ceil _
  intro F _ _ hd J z β a b w513829 hz hβ hb ha
  have w970660 : 1 ≤ w627752 F := (w727006 F).1
  have w632629 : 0 ≤ J := by linarith
  have hd' : (finrank ℚ F : ℝ) = d := by exact_mod_cast hd
  have w110546 : (1 : ℝ) ≤ d := by
    rw [← hd']
    exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have w413845 : C * J ≤ C₀ * J := mul_le_mul_of_nonneg_right w491196 w632629
  have w908528 : 0 ≤ C₀ * J := by positivity
  have hzC₀ : ∀ f i, ht (z f i) ≤ C₀ * J := fun f i => (hz f i).trans w413845
  have hH : w627752 F ≤ (C₀ + 1) * J := by linarith
  choose n₀ hn₀ using fun f => hK₁ F hd (z f) ((C₀ + 1) * J) hH fun i => by linarith [hzC₀ f i]
  choose w₀ hw₀ using fun f i => (hn₀ f).2.1 i
  have w206784 : ∀ f, w168457 (n₀ f) ≤ K₁' * ((C₀ + 1) * J) := fun f =>
    (hn₀ f).2.2.1.trans (mul_le_mul_of_nonneg_right w846991 (by positivity))
  obtain ⟨T, w954161⟩ : ∃ T : ℝ, T = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) := ⟨_, rfl⟩
  have w385885 : 0 ≤ (d : ℝ) * (C₀ * J) := by positivity
  have hKC : 0 ≤ K₁' * ((C₀ + 1) * J) := by positivity
  have w404670 : 0 ≤ T := by linarith
  have w359558 : ∀ f, w168457 (n₀ f) ≤ T := fun f => by linarith [w206784 f]
  have w380468 : ∀ f i, w168457 (w₀ f i) ≤ T := fun f i => by
    have h := w380869 w727006 w580392 (n₀ f) (w₀ f i) (z f i) (C₀ * J) w908528 (hzC₀ f i) (hw₀ f i)
    rw [hd'] at h
    linarith [w206784 f]
  have w422697 : C₀ * J ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  have w479934 : T ≤ (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J := by
    have : (K₁' * (C₀ + 1) + d * C₀ + C₀ + 1) * J = K₁' * ((C₀ + 1) * J) + d * (C₀ * J) + C₀ * J + J := by ring
    linarith
  obtain ⟨n₁, w₁, y, ν, ν', hn₁, hy, hTν, w359384, w984884, hΘ, hinf⟩ := w280082 F hd J T z β a w513829
    (fun f i => (hzC₀ f i).trans w422697) (fun f => ⟨(hβ f).1, ((hβ f).2.trans w413845).trans w422697⟩) ha w404670 w479934
  obtain ⟨w616651, w128421, w421666, -, w917417⟩ := common F φ fun f => (β f)⁻¹
  have w627181 : ∑ f, ht (β f)⁻¹ ≤ c * (C₀ * J) := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((w580392 F).1 (β f)).trans_le ((hβ f).2.trans w413845)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← w839225] at h
    exact h
  have w789968 : ∀ f, w168457 (w128421 f) ≤ w482318 * J := fun f => by
    have h := (w917417 f).2
    rw [hd'] at h
    have h2 : 2 * (d : ℝ) * ∑ f, ht (β f)⁻¹ ≤ 2 * d * (c * (C₀ * J)) :=
      mul_le_mul_of_nonneg_left w627181 (by positivity)
    have h3 : w482318 * J = 2 * d * (c * (C₀ * J)) := by rw [w276968]; ring
    linarith
  have w249706 : (w616651 : F) ≠ 0 := Nat.cast_ne_zero.2 w421666.ne'
  obtain ⟨Θ, w064149⟩ : ∃ Θ : F, Θ = ∑ f, (y f : F) * n₁ f ^ A / β f := ⟨_, rfl⟩
  rw [← w064149] at hΘ hinf
  obtain ⟨L₀, w611288⟩ : ∃ L₀ : 𝓞 F, L₀ = ∑ f, y f * n₁ f ^ A * w128421 f := ⟨_, rfl⟩
  obtain ⟨L, w842274⟩ : ∃ L : φ → 𝓞 F, L = fun f => n₀ f ^ A * w128421 f := ⟨_, rfl⟩
  have w996215 : (L₀ : F) = w616651 * Θ := by
    rw [w611288, w064149, Finset.mul_sum]
    simp only [map_sum, map_mul, map_pow, ← RingOfIntegers.coe_eq_algebraMap]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [(w917417 f).1]
    ring
  have w908336 : ∀ f, (L f : F) = (n₀ f : F) ^ A * (w616651 * (β f)⁻¹) := fun f => by
    rw [w842274]
    simp only [map_mul, map_pow, (w917417 f).1]
  have w706792 : L₀ ≠ 0 := by
    intro h
    apply mul_ne_zero w249706 hΘ
    rw [← w996215, h]
    simp
  have w819544 : ∀ f, (n₀ f : F) ≠ 0 := fun f h => (hn₀ f).1 (by exact_mod_cast h)
  have hL : ∀ f, L f ≠ 0 := fun f h => by
    have h' := w908336 f
    have h0 : ((0 : 𝓞 F) : F) = 0 := by simp
    rw [h, h0] at h'
    exact mul_ne_zero (pow_ne_zero _ (w819544 f)) (mul_ne_zero w249706 (inv_ne_zero (hβ f).1)) h'.symm
  have w044335 : w168457 L₀ ≤ X₀ * J := by
    have hB : 0 ≤ (w685884 + A * w685884 + w482318) * J := by positivity
    have h := w783657 w727006 Finset.univ (fun f => y f * n₁ f ^ A * w128421 f) _ hB fun f _ => by
      have h1 := w120012 w727006 (y f * n₁ f ^ A) (w128421 f)
      have h2 := w120012 w727006 (y f) (n₁ f ^ A)
      have h3 := w783478 w727006 (n₁ f) A
      have h4 : (A : ℝ) * w168457 (n₁ f) ≤ A * (w685884 * J) := mul_le_mul_of_nonneg_left (((hn₁ f).2.1).trans w359384) hA
      have h5 := (hy f).trans w984884
      have w911673 := w789968 f
      have h7 : (w685884 + A * w685884 + w482318) * J = w685884 * J + A * (w685884 * J) + w482318 * J := by ring
      linarith
    rw [Finset.card_univ, ← w839225] at h
    have w376869 : X₀ * J = (w685884 + A * w685884 + w482318) * J + c * J := by rw [w947529]; ring
    have w004267 : c ≤ c * J := le_mul_of_one_le_right hc (w970660.trans w513829)
    rw [w611288]
    linarith
  have w493937 : ∀ f, w168457 (L f) ≤ A * (K₁' * ((C₀ + 1) * J)) + w482318 * J := fun f => by
    have h1 := w120012 w727006 (n₀ f ^ A) (w128421 f)
    have h2 := w783478 w727006 (n₀ f) A
    have h3 : (A : ℝ) * w168457 (n₀ f) ≤ A * (K₁' * ((C₀ + 1) * J)) := mul_le_mul_of_nonneg_left (w206784 f) hA
    have h4 := w789968 f
    rw [w842274]
    linarith
  have w841061 : 0 ≤ X₀ * J := by positivity
  have w106632 : w627752 F ≤ (X₀ + 1) * J := by linarith
  obtain ⟨U, M, x, hU, hM, w109544, w860498, hxI, w006910, hnorm⟩ :=
    w552198 F hd L₀ L ((X₀ + 1) * J) w706792 w106632 (by linarith)
  have w191172 : w168457 U ≤ w583167 * ((X₀ + 1) * J) := w109544.trans (mul_le_mul_of_nonneg_right w062047 (by positivity))
  have w455502 : w168457 M ≤ w583167 * w627752 F := w860498.trans (mul_le_mul_of_nonneg_right w062047 (by linarith))
  have w033702 : (d * w583167 * (X₀ + 1) + w583167 + X₀ + 1 + A * K₁' * (C₀ + 1) + w482318) * J = Y * J := by rw [w850221]; ring
  have hp1 : 0 ≤ d * w583167 * ((X₀ + 1) * J) := by positivity
  have hp2 : 0 ≤ w583167 * J := by positivity
  have hp3 : 0 ≤ A * K₁' * ((C₀ + 1) * J) := by positivity
  have w431311 : 0 ≤ w482318 * J := by positivity
  have hxB : w168457 x ≤ Y * J := by
    have h1 := w915451 w727006 x U hU
    rw [mul_comm x U, ← w006910, hd'] at h1
    have h2 := w120012 w727006 M L₀
    have h3 : ((d : ℝ) - 1) * w168457 U ≤ d * (w583167 * ((X₀ + 1) * J)) := by
      have h5 := w779849 w727006 U
      have w911673 : ((d : ℝ) - 1) * w168457 U ≤ (d - 1) * (w583167 * ((X₀ + 1) * J)) :=
        mul_le_mul_of_nonneg_left w191172 (by linarith)
      have h7 : 0 ≤ w583167 * ((X₀ + 1) * J) := by positivity
      linarith
    have h4 : w583167 * w627752 F ≤ w583167 * J := mul_le_mul_of_nonneg_left w513829 w789317
    linarith
  obtain ⟨g, μ, hxg, hg, hμ⟩ := w205450 F hd L₀ L x (Y * J) w706792 (by linarith) (by linarith)
    (fun f => (w493937 f).trans (by linarith)) hxB hxI
  have w759487 : (M : F) * Θ = U * (∑ f, (g f : F) * n₀ f ^ A / β f + μ * Θ) := by
    have h := congrArg (fun t : 𝓞 F => (t : F)) w006910
    simp only [hxg, map_add, map_sum, map_mul, ← RingOfIntegers.coe_eq_algebraMap] at h
    rw [w996215] at h
    simp only [w908336] at h
    have hs : ∑ f, (g f : F) * ((n₀ f : F) ^ A * (w616651 * (β f)⁻¹)) = w616651 * ∑ f, (g f : F) * n₀ f ^ A / β f := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
    rw [hs] at h
    apply mul_left_cancel₀ w249706
    linear_combination h
  obtain ⟨S₁, hS₁⟩ := v483019 (fun f => (n₀ f : F)) w819544
  obtain ⟨S₂, hS₂⟩ := v483019 β fun f => (hβ f).1
  obtain ⟨S₃, w716014⟩ := v483019 (fun _ : Unit => (w616651 : F)) fun _ => w249706
  obtain ⟨S, hS⟩ : ∃ S : Finset (FinitePlace F), ∀ w, w ∉ S →
      (∀ f, w (n₀ f : F) = 1) ∧ (∀ f, w (β f) = 1) ∧ w (w616651 : F) = 1 := by
    refine ⟨S₁ ∪ S₂ ∪ S₃, fun w hw => ?_⟩
    simp only [Finset.mem_union, not_or] at hw
    exact ⟨hS₁ w hw.1.1, hS₂ w hw.1.2, w716014 w hw.2 ()⟩
  have w204204 : ∑ᶠ w : FinitePlace F, Real.log (w (L (b w) : F)) = A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) +
      ∑ w ∈ S, Real.log (w (w616651 : F)) - ∑ w ∈ S, Real.log (w (β (b w))) := by
    rw [v966319 (S := S) _ fun w hw => by
      rw [w908336, w443282 w _ _ _ A (w819544 _) w249706 (hβ _).1, (hS w hw).1, (hS w hw).2.1, (hS w hw).2.2]
      simp]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by rw [w908336, w443282 w _ _ _ A (w819544 _) w249706 (hβ _).1]
  have w728137 := product F (w616651 : F) w249706
  rw [v966319 (S := S) _ fun w hw => by rw [(hS w hw).2.2, Real.log_one]] at w728137
  have habs := absNorm F φ (Ideal.span (insert L₀ (Set.range L))) L
    (fun f => ⟨Ideal.subset_span (Set.mem_insert_of_mem _ ⟨f, rfl⟩), hL f⟩) b
  have hFn := w993337 S n₀ z b K₁ hb (fun f => (hn₀ f).2.2.2) fun w hw => (hS w hw).1
  rw [← w839225] at hFn
  have hP : v023688 (Algebra.norm ℤ L₀) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v (w616651 : F)) + ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    rw [w500956 w727006 L₀ w706792, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by rw [w996215, w125421 v _ _ w249706 hΘ]; ring
  have hQR : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have w472461 : w136331 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    rw [w136331, v966319 (S := S) _ fun w hw => by rw [(hS w hw).2.1, Real.log_one]]
  have w743039 : 0 ≤ w627752 F := by linarith
  have hAF : -(A * (c * (K₁' * w627752 F))) ≤ A * ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) := by
    have h1 : c * (K₁ * w627752 F) ≤ c * (K₁' * w627752 F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w846991 w743039) hc
    have h2 := mul_le_mul_of_nonneg_left
      (show -(c * (K₁' * w627752 F)) ≤ ∑ w ∈ S, Real.log (w (n₀ (b w) : F)) by linarith) hA
    linarith
  have w964119 : w783627 * w627752 F ≤ w583167 * w627752 F := mul_le_mul_of_nonneg_right w062047 w743039
  have w639332 : ((w685884 : ℝ) + w583167 + A * c * K₁') * w627752 F ≤ ⌈w625294⌉₊ * w627752 F :=
    mul_le_mul_of_nonneg_right (by linarith) w743039
  have w333736 : ∀ t : ℝ, t ≤ w625294 → t * J ≤ ⌈w625294⌉₊ * J := fun t ht => mul_le_mul_of_nonneg_right (ht.trans w147566) w632629
  have w210244 : 0 ≤ Y * J := by positivity
  have w469849 : ∀ f, w168457 (g f) ≤ ⌈w625294⌉₊ * J := fun f => by
    have h2 : w738794 * (Y * J) ≤ w746536 * (Y * J) := mul_le_mul_of_nonneg_right w710550 w210244
    have h3 := w333736 (w746536 * Y) (by linarith)
    linarith [hg f]
  have w889844 : w168457 μ ≤ ⌈w625294⌉₊ * J := by
    have h2 : w738794 * (Y * J) ≤ w746536 * (Y * J) := mul_le_mul_of_nonneg_right w710550 w210244
    have h3 := w333736 (w746536 * Y) (by linarith)
    linarith
  have w681299 : w168457 U ≤ ⌈w625294⌉₊ * J := by
    have h3 := w333736 (w583167 * (X₀ + 1)) (by linarith)
    linarith
  have hMN : w168457 M ≤ ⌈w625294⌉₊ * w627752 F := w455502.trans (mul_le_mul_of_nonneg_right (by linarith) w743039)
  refine ⟨fun f s => cond s (n₁ f) (n₀ f), fun f s i => cond s (w₁ f i) (w₀ f i), y, g, U, M, μ, ν, ν', ?_,
    fun f => ⟨hy f, w469849 f⟩, w359384.trans (w333736 w685884 (by linarith)), w984884.trans (w333736 w685884 (by linarith)), hU, w681299, hM, hMN,
    w889844, ?_, ?_, ?_⟩
  · intro f s
    cases s
    · exact ⟨(hn₀ f).1, (w359558 f).trans hTν, fun i => ⟨hw₀ f i, (w380468 f i).trans hTν⟩⟩
    · exact hn₁ f
  · simp only [Bool.cond_true]
    rw [← w064149]
    exact hΘ
  · simp only [Bool.cond_true, Bool.cond_false]
    rw [← w064149]
    exact w759487
  · linarith

end w439130.v262029.w487073.v631890
