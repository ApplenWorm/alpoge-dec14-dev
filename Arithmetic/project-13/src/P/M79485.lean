import P.M25800
import P.M20621

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.w966260.v542217
open v896959
open w439130.w906888 w439130.w906888.w487073
open w351061 (ht)
open w439130.V.v801307 (specialize v861911 w094033 v810589 v834387 w807485)
open Fintype (card)

open w439130.w906888.w487073.w451509.w467986 w439130.V.v801307.w817985 in
theorem w539272 : w726592 := by
  intro scale denominator γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e k' K B B' N den cof num δ C H r ρ ρ' hpres
    w987265 w968162 w309768 w049457 hquot hB' hBB' w053207 hkk' w394780 w804183 w045798 w302701 w401770 w653026 w052486 w128373
  classical
  have house := w439130.V.v801307.w692435
  intro F _ _ J c t ϑ a b w351366 hI hc w654578 w370961 hD w432456 hβ hfin hinf horder
  have hs1 : 1 ≤ w067547 B' F := ((scale F).2 B').1
  have hfE : w697787 F ≤ w067547 B' F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ hB'
  have hsB : w067547 B F ≤ w067547 B' F := ((scale F).2 B).2.2 _ hBB'
  have w632629 : 0 < J := by
    by_contra h
    have : ρ * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w401770.le (not_lt.mp h)
    linarith only [this, w351366, hs1]
  have w298106 : ρ * J ≤ J := mul_le_of_le_one_left w632629.le w653026
  have hJ1 : 1 ≤ J := by linarith only [w298106, w351366, hs1]
  have w454577 : w697787 F ≤ ρ * J := hfE.trans w351366
  have w814867 : w697787 F ≤ J := w454577.trans w298106
  have w579870 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have w532320 : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have w784540 : (card γ : ℝ) + 2 ≤ k' := by exact_mod_cast w045798
  have w751008 : (N : ℝ) ≤ k' := by exact_mod_cast w394780
  have w353376 : ρ ≤ ρ' := by
    have : (0 : ℝ) ≤ (card γ + 1) * ρ := by positivity
    nlinarith only [w052486, this]
  have w866273 : 1 / (k' : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ w532320 two_pos]
    nlinarith only [w302701]
  obtain ⟨hz, w909999⟩ := hquot F J c t ϑ hJ1 (fun g => (hc g).trans w298106) w654578 w370961
  have w312551 : ∀ f, w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D ≠ 0 ∧
      ht (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) ≤ H * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, w909999 f⟩
  obtain ⟨w871141, w281531, w894119, w813885, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, w595534, w071845, w906578, w500833⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (ρ * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, ρ * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * (C * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, C * J := Finset.sum_le_sum fun l _ => w654578 l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w536415 : ∑ g ∈ Finset.univ, ht (c g) + 2 * w697787 F ≤ ρ' * J := by
    have := mul_le_mul_of_nonneg_right w052486 w632629.le
    nlinarith only [hSc, w454577, this]
  have w557081 : ∑ g ∈ Finset.univ, ht (c g) + 2 * w697787 F ≤ k' * J := by
    have h1 := mul_le_mul_of_nonneg_right w784540 w632629.le
    have h2 : (card γ : ℝ) * (ρ * J) ≤ card γ * J :=
      mul_le_mul_of_nonneg_left w298106 (Nat.cast_nonneg _)
    nlinarith only [hSc, w814867, h1, h2]
  have w371273 : ∑ l ∈ Finset.univ, ht (t l) + 2 * w697787 F ≤ k' * J := by
    have := mul_le_mul_of_nonneg_right w804183 w632629.le
    nlinarith only [hSt, w814867, this]
  obtain ⟨nn, ww, w580876, gg, U, M, μ, w773892, w698586, w653346, hyg, w359384, w984884, w416294, w340323, w646646, w527116, w491374, hS0, w759487,
      hnorm⟩ :=
    w309768 F J (fun f i => w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D)
      (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b w814867 hz w312551 hfin hinf
  obtain ⟨w085608, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have w721259 : ∀ x : 𝓞 F, 0 ≤ w168457 x := fun x => ((house F).2 x 0).2.2.2.1
  have w221587 : 0 ≤ w773892 := (w721259 _).trans (w653346 w085608 true).2.1
  let x : v810589 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt w595534)
    (Sum.elim (fun q => if q.2 = 2 then w580876 q.1 else if q.2 = 3 then gg q.1
        else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : v834387 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let w476996 : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim w871141 w281531
  let τ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (k' : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then w698586 / J else if q.2 = 3 then (k' : ℝ) else w773892 / J)
        (fun j => if j = 0 then (k' : ℝ) else w168457 M / J)))
    (fun o => o.elim (k' : ℝ) fun _ => w773892 / J)
  have hxd : ∀ f s, x (v810589.v796865 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = w580876 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (w500833 l (Finset.mem_univ _)).1) w432456
  dsimp only at hP
  obtain ⟨w248341, -, w286332⟩ := hP
  have w328628 := fun j s => w980571 (n * k) (fun v => algebraMap (𝓞 F) F (x v))
    (w021680 c t 𝒜.D) (fun f => w930919 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (v810589.v796865 f true)) ^ (n * k) /
        (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (w580876 f : F) * nn f true ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have w578794 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (v810589.v796865 f false)) ^ (n * k) /
        (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have w728137 : ∏ f, w930919 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have w713276 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (w021680 (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine w248341.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (w713276 w894119)
    · exact isUnit_iff_ne_zero.mpr (w713276 w071845)
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (w713276 (w653346 f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (w713276 w416294)
      · exact isUnit_iff_ne_zero.mpr (w713276 w646646)
    · rw [w328628, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero w728137 hS0)
  have hden : algebraMap (𝓞 F) F (w021680 c' x den) =
      w021680 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    w890621 _ _ _
  have hrel := (w286332 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change w021680 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) := ((w653346 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [w328628, w328628, hS, w578794]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, w930919 c t ϑ (𝒜.β f)) * w759487⟩
  have w023701 : (N : ℝ) * J ≤ k' * J := mul_le_mul_of_nonneg_right w751008 w632629.le
  have w167635 : w505932 den num k' B ρ' J c' w476996 τ w871141 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hsB.trans (w351366.trans (mul_le_mul_of_nonneg_right w353376 w632629.le))
    · intro o
      cases o with
      | none => exact w813885.trans w536415
      | some g => exact (hyc g (Finset.mem_univ _)).2.trans w536415
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none => exact ⟨w906578.trans w371273, le_rfl⟩
        | some l => exact ⟨(w500833 l (Finset.mem_univ _)).2.trans w371273, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change w168457 (nn f false) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f false).2.1
          · change w773892 / J ≤ k'
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 (nn f true) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f true).2.1
          · change w773892 / J ≤ k'
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 (w580876 f) ≤ w698586 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (hyg f).1
          · change w698586 / J ≤ k'
            rw [div_le_iff₀ w632629]; exact w984884.trans w023701
        · refine ⟨?_, le_rfl⟩
          change w168457 (gg f) ≤ k' * J
          exact (hyg f).2.trans w023701
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change w168457 U ≤ k' * J
          exact w340323.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 M ≤ w168457 M / J * J
            rw [div_mul_cancel₀ _ w632629.ne']
          · change w168457 M / J ≤ k'
            rw [div_le_iff₀ w632629]
            exact (w527116.trans (mul_le_mul_of_nonneg_left w814867 (Nat.cast_nonneg N))).trans w023701
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change w168457 μ ≤ k' * J
          exact w491374.trans w023701
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change w168457 (ww f s i) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact ((w653346 f s).2.2 i).2
          · change w773892 / J ≤ k'
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
    · intro h0
      have w918091 : w021680 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, w918091, map_zero])
    · intro l
      change w021680 c' x den * w' l = w021680 c' x (num l)
      apply inj
      rw [map_mul, hden, w890621]
      exact hrel l
    · exact ⟨w894119, (w936728 w871141).trans (w813885.trans w557081)⟩
  have w950555 : 0 ≤ w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) := by
    have := w721259 M
    have := (w721259 _).trans (hyg w085608).1
    positivity
  have w572919 : (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) + 1 / k') * J ≤
      w370835 (w476996 (.inl (.inr (.inr 0)))) := by
    change _ ≤ w370835 U
    have expand : (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) + 1 / k') * J =
        w168457 M + (w698586 + ((n * k : ℕ) : ℝ) * w773892) + 1 / k' * J := by
      field_simp
      ring
    rw [expand]
    have w088828 : δ * J ≤
        w136331 (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ w579870]; linarith only [horder]
    have h_a : (N : ℝ) * w697787 F ≤ N * (ρ * J) :=
      mul_le_mul_of_nonneg_left w454577 (Nat.cast_nonneg N)
    have h_c : 4 * (N : ℝ) * ρ * J ≤ δ * J := mul_le_mul_of_nonneg_right w128373 w632629.le
    have h_e : 1 / (k' : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right w866273 w632629.le
    nlinarith only [hnorm, w088828, w527116, h_a, h_c, h_e]
  have w887369 : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), k' < p → IsUnit (s w871141) →
      v861911 p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) v810589.v412643
        (.inr (.inr 0)) τ (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) e k' := by
    intro p _ s hp hsN
    have hu : s w871141 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have w577065 := w688200 hI w871141 w281531 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    have himp := w987265 p (by omega) _ w577065
    have w673740 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (w281531 g)) := fun g => by
      change s (w281531 g) = s w871141 * (↑hsN.unit⁻¹ * s (w281531 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (v810589.v796865 f true)) ≤ w773892 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ w698586 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ w773892 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact w968162 ⟨w085608⟩ p (s ∘ c') _ w673740 himp τ (w773892 / J) (w698586 / J) (div_nonneg w221587 w632629.le) hτ k' w053207
  have w365541 := w049457 F J _ c' w476996 τ w871141 w167635 w950555 w572919 w887369
  exact w302894 house _ mt w071845 (fun l => w595534 (.inl l)) (fun l => t (.inl l)) rfl
    (fun l => rfl) (fun l => (w500833 (.inl l) (Finset.mem_univ _)).1) w365541

end w439130.v274497

end

namespace w439130.v274497
open w439130.V.v817492

section w177257
variable {M x y i j : ℕ}

private theorem w720961 (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem w303803 (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

private theorem w389053 (hx : x ≤ M ^ i) (j : ℕ) : x ^ j ≤ M ^ (i * j) :=
  (pow_mul M i j).symm ▸ Nat.pow_le_pow_left hx j

end w177257

section w057328
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem v190449 (hG : w976274 a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have w715732 : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans w715732)
    _ ≤ G b := hG.2 b

private theorem w915896 (hG : w976274 a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact v190449 hG hE hx

private theorem w208898 (hG : w976274 a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => w915896 hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem w245538 (hG : w976274 a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem w648878 {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem w758435 {x i : ℕ} (hx : x ≤ G^[i] s) : x + 1 ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem w419118 {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem w888248 {x i : ℕ} (hx : x ≤ 4) : x ≤ (a + G^[i] s + 2) ^ 2 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 2
  norm_num at this
  omega

private theorem w894814 {i : ℕ} : 8 ≤ (a + G^[i] s + 2) ^ 3 := by
  have := Nat.pow_le_pow_left (show 2 ≤ a + G^[i] s + 2 by omega) 3
  norm_num at this
  exact this

end w057328

theorem w313507 : w882362 := by
  intro a G G' hS s n k c N hn hk hc hN
  have hG : w976274 a G := hS.1
  have mono := w208898 (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have w532320 : k ≤ G^[0] s := hk
  have w583986 : s + a ≤ G^[1] s :=
    w915896 hG 0 (by norm_num) (w720961 (by omega) (w648878 hs0) (w419118 le_rfl))
  have w169979 : s + n * k ≤ G^[1] s :=
    w915896 hG 0 (by norm_num) (w720961 (by omega) (w648878 hs0)
      (w303803 (w419118 hn) (w648878 w532320)))
  have w322309 : G (s + a) ≤ G^[2] s := w245538 hG w583986
  have w215840 : G (s + n * k) ≤ G^[2] s := w245538 hG w169979
  have w719467 : s + a ≤ G^[2] s := w583986.trans (mono (by norm_num))
  have w053627 : k ≤ G^[2] s := w532320.trans (mono (by norm_num))
  have w643057 : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := w648878 (a := a) w719467
  have w477871 := w758435 (a := a) w719467
  have w076372 := w648878 (a := a) w322309
  have ta := w303803 w076372 (w389053 w477871 2)
  have w525304 := w720961 w643057 (w720961 w643057 p1 ta) (w303803 pS w477871)
  have w654577 := w720961 w643057 (w303803 w477871 w525304) ta
  have hq3 : V.w618655.v477383.w467986.w241222 G (s + a) + (s + a) + n * k ≤ G^[3] s :=
    w915896 hG 2 (by norm_num) (w720961 w643057 (w720961 w643057 w654577 pS)
      (w303803 (w419118 hn) (w648878 w053627)))
  have w592672 : G (s + n * k) + (s + a) ≤ G^[3] s :=
    w915896 hG 2 (by norm_num) (w720961 w643057 (w648878 w215840) pS)
  have w880662 : N ≤ G^[4] s := hN.trans (w245538 hG hq3)
  have w500167 : G (G (s + n * k) + (s + a)) ≤ G^[4] s := w245538 hG w592672
  have w018678 : s + a ≤ G^[4] s := w583986.trans (mono (by norm_num))
  have w448171 : G (s + n * k) ≤ G^[4] s := w215840.trans (mono (by norm_num))
  have w122819 : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have w148024 : c ≤ G^[4] s := hc.trans (hs0.trans (mono (by norm_num)))
  have w529457 : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have w930464 := w758435 (a := a) w018678
  have w807948 := w648878 (a := a) w880662
  have w487051 : G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) +
      8 * (s + a + 1) ^ 2 ≤ G^[5] s :=
    w915896 hG 4 (by norm_num) (w720961 w529457 (w720961 w529457 (w720961 w529457
      (w720961 w529457 (w648878 w500167) w807948) (w389053 w930464 4)) (w648878 w448171))
      (w303803 w894814 (w389053 w930464 2)))
  have w582705 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[5] s :=
    w915896 hG 4 (by norm_num) (w720961 w529457 (w720961 w529457 (w720961 w529457 (w648878 w148024)
      (w888248 (by norm_num))) (w303803 (w720961 w529457
        (w303803 (w888248 (by norm_num)) w807948) r1) (w648878 w122819))) r1)
  have w812342 := w245538 hG w487051
  have w558136 : c + 3 + (4 * N + 1) * s + 1 ≤ G^[6] s := w582705.trans (mono (by norm_num))
  have h7 := w915896 hG 6 (by norm_num) (w720961 (by omega) (w648878 w812342) (w648878 w558136))
  exact (h7.trans (mono (by norm_num : 7 ≤ 9))).trans (hS.2 s)

end w439130.v274497
