import P.M39165
import P.M87527

noncomputable section
namespace w439130.w906888.w487073.w451509
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.w966260.v542217 v896959 w439130.V.v801307
open w351061 (ht)
open w439130.V.w618655 (v992012 w332159)
open Fintype (card)

namespace w467986

theorem w688200 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : w094771 I c) (m : 𝓞 F) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = algebraMap (𝓞 F) F m * c g) (s : 𝓞 F →+* R) (u : R)
    (hu : s m * u = 1) : w094771 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := w817985.w371208 (Int.castRingHom F) P D le_rfl (algebraMap (𝓞 F) F m) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * m ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have w966046 : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, hy]
  have hR := w817985.w371208 (Int.castRingHom R) P D le_rfl (s m) fun g => u * s (y g)
  have w324854 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s m ^ (D - a.degree) * ∏ i, (s m * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [w324854, w966046, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s m ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem w936728 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : w370835 x ≤ w168457 x := by
  have h := ((w439130.V.v801307.w692435 F).2 x 0).2.2.2.2.2.2.1
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold w370835
  rw [div_le_iff₀ hd]
  linarith

end w467986

open w467986 w439130.V.w618655.v477383.w467986 w439130.V.v801307.w817985 in
theorem w402613 : w467986 := by
  intro scale denominator G G' hGG' w729032 merge w215121 input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C0 r hW hn
    w694876 w694793 hsize hcover hδ w819175 hr
  classical
  have hG := hGG'.1
  have house := w439130.V.v801307.w692435
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have w522544 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : (g : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g := by rw [Fintype.card_sum]; omega
  have hnk : n * k ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨den, cof, num, w105987, w510651, w658450, hpres⟩ := w215121 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + g * g) hW
    (by omega) (w344077 hcover (by omega))
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G (g + g * g) + g) den cof num hn hW hpres (by omega)
    (w344077 hcover (by omega)) (w586498 w105987 (by omega)) (w586498 w510651 (by omega))
    (fun l => w586498 (w658450 l) (by omega))
  obtain ⟨w290879, w543904⟩ : ∃ w290879 : ℕ, w290879 = w241222 G g := ⟨_, rfl⟩
  obtain ⟨w536022, w062718, w194011⟩ := merge ζ φ (n * k) (w290879 + g * g + g) (w290879 : ℝ) (by omega)
    (by exact_mod_cast (show w290879 ≤ w290879 + g * g + g by omega))
  obtain ⟨km, w815056⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + w536022 + (g + 1) ^ 4 := ⟨_, rfl⟩
  have w320512 : card (σ ⊕ ν) ≤ g := by omega
  have w431311 : g * g + 2 * g + 2 ≤ (g + 1) ^ 4 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), hg1]
  have w742439 : card (σ ⊕ ν) * g ≤ g * g := Nat.mul_le_mul w320512 le_rfl
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have w058584 : k + 1 ≤ km := by omega
  have w328261 : 0 < km := by omega
  have w844260 : (w536022 : ℝ) ≤ km := by exact_mod_cast (show w536022 ≤ km by omega)
  have w293437 : (card (σ ⊕ ν) : ℝ) * g + 2 ≤ km := by
    exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ km by omega)
  have w972647 : (card γ : ℝ) + 2 ≤ km := by exact_mod_cast (show card γ + 2 ≤ km by omega)
  have w259516 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have w837573 : (0 : ℝ) < km := by exact_mod_cast w328261
  have w866273 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ w837573 two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right w259516 w522544.le, hδ]
  obtain ⟨w285131, w998494⟩ : ∃ w285131 : ℕ, w285131 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have w335495 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have w609937 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by
    ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨w551051, w586188, w049457⟩ := w729032 (Option γ) (v810589 (σ ⊕ ν) φ) (v834387 ζ φ) (Option σ) den num
    v810589.v412643 (.inr (.inr 0)) n km e w285131 r hn w328261
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      linarith)
    (w586498 w105987 (by omega)) (fun l => w586498 (w658450 l) (by omega))
    (by
      have : (g : ℝ) ≤ w285131 := by exact_mod_cast (show g ≤ w285131 by omega)
      nlinarith only [mul_le_mul_of_nonneg_right this hr0.le, hr])
  have w353351 : 0 < w551051 := by
    by_contra h
    have : (G w285131 : ℝ) * w551051 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith only [w586188, this]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (card γ + 3) * G w285131 + (4 * w536022 + 1) * g + 1 := ⟨_, rfl⟩
  have hchain : G w285131 ≤ G' g ∧ T ≤ G' g := by
    have w702372 : g ≤ G^[0] g := le_rfl
    have w570789 : G g ≤ G^[1] g := le_rfl
    have l1 : g + 1 ≤ G^[1] g := by have := hG.w188650 g; show g + 1 ≤ G g; omega
    have w152096 : 1 ≤ G^[1] g := by have := hG.w188650 g; show 1 ≤ G g; omega
    have w606791 : 2 ≤ G^[1] g := by have := hG.w188650 g; show 2 ≤ G g; omega
    have w802564 : 4 ≤ G^[1] g := by
      show 4 ≤ G g
      have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have := hG.2 g
      omega
    have w694974 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.w397981 g)
    have w389263 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have sq := hG.v049081 l1 w606791
    have w862949 := hG.v049081 l1 w802564
    have a1 := (w522362 hG w570789 sq).2
    have a2 := (w522362 hG w702372 l1).2
    have a3 := (w522362 hG w152096 a1).1
    have w560602 := (w522362 hG a3 a2).1
    have w531508 := (w522362 hG l1 w560602).2
    have w142267 := (le_of_eq w543904).trans (w522362 hG w531508 a1).1
    have w747348 := (w522362 hG w702372 w702372).2
    have w462446 := (w522362 hG (w522362 hG w142267 w747348).1 w702372).1
    have nm := w062718.trans (hG.v073861 w462446)
    have c2 := hG.v073861 (w522362 hG w702372 w747348).1
    have w905775 := hG.v073861 (w522362 hG c2 w702372).1
    have w373944 := (le_of_eq w815056).trans (w522362 hG (w522362 hG w905775 nm).1 w862949).1
    have w425875 := (le_of_eq w998494).trans (w522362 hG (w522362 hG w373944 c2).1 (w522362 hG w694974 sq).2).1
    have f1 := hG.v073861 w425875
    have w823203 : card γ + 3 ≤ G^[max 0 1 + 1] g := le_trans (by omega) (w522362 hG w389263 w802564).1
    have w748634 := (w522362 hG w823203 f1).2
    have w105799 := (w522362 hG (w522362 hG w802564 nm).2 w152096).1
    have t10 := (w522362 hG (w522362 hG w748634 (w522362 hG w105799 w702372).2).1 w152096).1
    exact ⟨hGG'.le f1 (by decide), hGG'.le ((le_of_eq hT).trans t10) (by decide)⟩
  obtain ⟨w873201, w401770⟩ : ∃ w873201 : ℝ, w873201 = min 1 (min (w551051 / (card γ + 3)) (δ / (4 * w536022 + 1))) := ⟨_, rfl⟩
  have w425593 : 0 < w873201 := by rw [w401770]; positivity
  have w897975 : w873201 ≤ 1 := by rw [w401770]; exact min_le_left _ _
  have w020675 : w873201 ≤ w551051 / (card γ + 3) := by
    rw [w401770]; exact (min_le_right _ _).trans (min_le_left _ _)
  have w382497 : w873201 ≤ δ / (4 * w536022 + 1) := by
    rw [w401770]; exact (min_le_right _ _).trans (min_le_right _ _)
  have w921895 : (0 : ℝ) < card γ + 3 := by positivity
  have w633376 : (0 : ℝ) < 4 * w536022 + 1 := by positivity
  have w048134 : ((card γ : ℝ) + 2) * w873201 ≤ w551051 := by
    have := (le_div_iff₀ w921895).mp w020675
    linarith
  have w013169 : 4 * (w536022 : ℝ) * w873201 ≤ δ := by
    have := (le_div_iff₀ w633376).mp w382497
    linarith
  have w441588 : w873201 ≤ w551051 := by
    have : (0 : ℝ) ≤ card γ + 1 := by positivity
    nlinarith only [w048134, this, w425593]
  have w405464 : 1 ≤ (G' g : ℝ) * w873201 := by
    have hTR : (T : ℝ) = (card γ + 3) * G w285131 + (4 * w536022 + 1) * g + 1 := by rw [hT]; push_cast; ring
    have w857782 : 1 ≤ (T : ℝ) * w873201 := by
      rw [w401770, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (card γ + 3) * G w285131 + (4 * w536022 + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ w921895, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left w586188 w921895.le
        have h2 : (0 : ℝ) ≤ ((4 * w536022 + 1) * g + 1) * w551051 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ w633376, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ w633376.le
        have h2 : (0 : ℝ) ≤ ((card γ + 3) * G w285131 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact w857782.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hchain.2) w425593.le)
  have w732275 : 1 ≤ G' g := by
    rcases Nat.eq_zero_or_pos (G' g) with h | h
    · rw [h, Nat.cast_zero, zero_mul] at w405464; linarith
    · exact h
  refine ⟨w873201, w405464, ?_⟩
  intro F _ _ J c t ϑ a b w351366 hI hc w654578 w370961 hD w432456 hβ hfin hinf horder
  have hs1 : 1 ≤ w067547 (G' g) F := ((scale F).2 (G' g)).1
  have hfE : w697787 F ≤ w067547 (G' g) F := by
    rw [← (scale F).1]; exact ((scale F).2 1).2.2 _ w732275
  have w632629 : 0 < J := by
    by_contra h
    have : w873201 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w425593.le (not_lt.mp h)
    linarith only [this, w351366, hs1]
  have w298106 : w873201 * J ≤ J := mul_le_of_le_one_left w632629.le w897975
  have hJ1 : 1 ≤ J := by linarith only [w298106, w351366, hs1]
  have w454577 : w697787 F ≤ w873201 * J := hfE.trans w351366
  have w814867 : w697787 F ≤ J := w454577.trans w298106
  have w579870 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have inj := IsFractionRing.injective (𝓞 F) F
  have w564648 : (0 : ℝ) ≤ g * J := by positivity
  have w413845 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right w819175 w632629.le
  have w451196 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [w632629]
  have w916902 : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by linarith only [hc i, w298106, w564648]
  have w262778 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (w654578 l).trans (w413845.trans w451196)
  have w775709 : ht ϑ ≤ (g + 1) * J := w370961.trans (w413845.trans w451196)
  have hz : ∀ f i, ht (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) ≤ (w290879 : ℝ) * J := fun f i => by
    rw [w543904]; exact w249338 quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ w916902 w262778 w775709
  have w312551 : ∀ f, w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D ≠ 0 ∧
      ht (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) ≤ (w290879 : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [w543904]; exact w249338 quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ w916902 w262778 w775709⟩
  obtain ⟨w871141, w281531, w894119, w813885, hyc⟩ := denominator F γ Finset.univ c
  obtain ⟨mt, w595534, w071845, w906578, w500833⟩ := denominator F (σ ⊕ ν) Finset.univ t
  have hSc : ∑ g ∈ Finset.univ, ht (c g) ≤ card γ * (w873201 * J) :=
    calc ∑ g ∈ Finset.univ, ht (c g) ≤ ∑ _g : γ, w873201 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l ∈ Finset.univ, ht (t l) ≤ card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l ∈ Finset.univ, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J :=
          Finset.sum_le_sum fun l _ => (w654578 l).trans w413845
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w536415 : ∑ g ∈ Finset.univ, ht (c g) + 2 * w697787 F ≤ w551051 * J := by
    have := mul_le_mul_of_nonneg_right w048134 w632629.le
    nlinarith only [hSc, w454577, this]
  have w557081 : ∑ g ∈ Finset.univ, ht (c g) + 2 * w697787 F ≤ km * J := by
    have h1 := mul_le_mul_of_nonneg_right w972647 w632629.le
    have h2 : (card γ : ℝ) * (w873201 * J) ≤ card γ * J := mul_le_mul_of_nonneg_left w298106 (Nat.cast_nonneg _)
    nlinarith only [hSc, w814867, h1, h2]
  have w371273 : ∑ l ∈ Finset.univ, ht (t l) + 2 * w697787 F ≤ km * J := by
    have := mul_le_mul_of_nonneg_right w293437 w632629.le
    nlinarith only [hSt, w814867, this]
  obtain ⟨nn, ww, w580876, gg, U, M, μ, w773892, w698586, w653346, hyg, w359384, w984884, w416294, w340323, w646646, w527116, w491374, hS0, w759487, hnorm⟩ :=
    w194011 F J (fun f i => w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D)
      (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b w814867 hz w312551 hfin hinf
  obtain ⟨w085608, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have w721259 : ∀ x : 𝓞 F, 0 ≤ w168457 x := fun x => ((house F).2 x 0).2.2.2.1
  have w221587 : 0 ≤ w773892 := (w721259 _).trans (w653346 w085608 true).2.1
  let x : v810589 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim mt w595534)
    (Sum.elim (fun q => if q.2 = 2 then w580876 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : v834387 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let w476996 : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim w871141 w281531
  let τ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then w698586 / J else if q.2 = 3 then (km : ℝ) else w773892 / J)
        (fun j => if j = 0 then (km : ℝ) else w168457 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => w773892 / J)
  have hxd : ∀ f s, x (v810589.v796865 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = w580876 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => (hyc g (Finset.mem_univ _)).1) (fun l => (w500833 l (Finset.mem_univ _)).1) w432456
  dsimp only at hP
  obtain ⟨w248341, -, w286332⟩ := hP
  have w328628 := fun j s => w980571 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (w021680 c t 𝒜.D)
    (fun f => w930919 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) * algebraMap (𝓞 F) F (x (v810589.v796865 f true)) ^ (n * k)
      / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (w580876 f : F) * nn f true ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have w578794 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) * algebraMap (𝓞 F) F (x (v810589.v796865 f false)) ^ (n * k)
      / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have w728137 : ∏ f, w930919 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have w713276 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (w021680 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine w248341.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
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
      w021680 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den := w890621 _ _ _
  have hrel := (w286332 hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      show w021680 c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) := ((w653346 f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [w328628, w328628, hS, w578794]
      show algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, w930919 c t ϑ (𝒜.β f)) * w759487⟩
  have w023701 : (w536022 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right w844260 w632629.le
  have w167635 : w505932 den num km (G w285131) w551051 J c' w476996 τ w871141 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmono := ((scale F).2 (G w285131)).2.2 (G' g) hchain.1
      have := mul_le_mul_of_nonneg_right w441588 w632629.le
      linarith only [hmono, w351366, this]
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
          · show w168457 (nn f false) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f false).2.1
          · show w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · show w168457 (nn f true) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f true).2.1
          · show w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · show w168457 (w580876 f) ≤ w698586 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (hyg f).1
          · show w698586 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w984884.trans w023701
        · refine ⟨?_, le_rfl⟩
          show w168457 (gg f) ≤ km * J
          exact (hyg f).2.trans w023701
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          show w168457 U ≤ km * J
          exact w340323.trans w023701
        · refine ⟨?_, ?_⟩
          · show w168457 M ≤ w168457 M / J * J
            rw [div_mul_cancel₀ _ w632629.ne']
          · show w168457 M / J ≤ km
            rw [div_le_iff₀ w632629]
            exact (w527116.trans (mul_le_mul_of_nonneg_left w814867 (Nat.cast_nonneg w536022))).trans w023701
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show w168457 μ ≤ km * J
          exact w491374.trans w023701
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · show w168457 (ww f s i) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact ((w653346 f s).2.2 i).2
          · show w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
    · intro h0
      have w918091 : w021680 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, w918091, map_zero])
    · intro l
      show w021680 c' x den * w' l = w021680 c' x (num l)
      apply inj
      rw [map_mul, hden, w890621]
      exact hrel l
    · exact ⟨w894119, (w936728 w871141).trans (w813885.trans w557081)⟩
  have w950555 : 0 ≤ w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) := by
    have := w721259 M
    have := (w721259 _).trans (hyg w085608).1
    positivity
  have w572919 : (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) + 1 / km) * J ≤
      w370835 (w476996 (.inl (.inr (.inr 0)))) := by
    show _ ≤ w370835 U
    have expand : (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) + 1 / km) * J =
        w168457 M + (w698586 + ((n * k : ℕ) : ℝ) * w773892) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have w088828 : δ * J ≤ w136331 (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b / finrank ℚ F := by
      rw [le_div_iff₀ w579870]; linarith only [horder]
    have h_a : (w536022 : ℝ) * w697787 F ≤ w536022 * (w873201 * J) := mul_le_mul_of_nonneg_left w454577 (Nat.cast_nonneg w536022)
    have h_c : 4 * (w536022 : ℝ) * w873201 * J ≤ δ * J := mul_le_mul_of_nonneg_right w013169 w632629.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right w866273 w632629.le
    nlinarith only [hnorm, w088828, w527116, h_a, h_c, h_e]
  have w887369 : ∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* v608917 p), km < p → IsUnit (s w871141) →
      v861911 p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) v810589.v412643 (.inr (.inr 0)) τ
        (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) e km := by
    intro p _ s hp hsN
    have hu : s w871141 * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have w577065 := w688200 hI w871141 w281531 (fun g => (hyc g (Finset.mem_univ _)).1) s _ hu
    obtain ⟨m, Q, A, R, h, w767044, w768426, w834938, hQ⟩ := w694793 p (by omega) _ w577065
    have w673740 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (w281531 g)) := fun g => by
      show s (w281531 g) = s w871141 * (↑hsN.unit⁻¹ * s (w281531 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (v810589.v796865 f true)) ≤ w773892 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ w698586 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ w773892 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ w673740 m Q A R h w767044 w768426 w834938 hQ τ (w773892 / J) (w698586 / J) (div_nonneg w221587 w632629.le) hτ km hkk'
  have w365541 := w049457 F J _ c' w476996 τ w871141 w167635 w950555 w572919 w887369
  exact w302894 house _ mt w071845 (fun l => w595534 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => (w500833 (.inl l) (Finset.mem_univ _)).1) w365541

end w439130.w906888.w487073.w451509
