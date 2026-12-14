import P.M40982
import P.M26584
import P.M93010

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307 w856934
open w439130.v896959 (w168457 w627752)
open Fintype (card)

set_option maxHeartbeats 400000 in
open w817985 in
theorem w402613 : w467986 := by
  intro denominator G G' hGG' w729032 merge w215121 input w543296 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d
    g δ C0 r hW hn w694876 w694793 hsize hcov hδ w819175 hr
  classical
  have w727006 := w692435
  have hG := hGG'.1
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => w496146 hG g h
  have hle : ∀ i, g ≤ G^[i] g := fun i => it (Nat.zero_le i)
  have hsucc : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have w522544 : 0 < δ := by by_contra! h; nlinarith
  have hr0 : 0 < r := by by_contra! h; nlinarith
  have h0 : ∀ x, x ≤ g → x ≤ G^[0] g := fun _ h => h
  have hnk : n * k ≤ G^[1] g :=
    (w635185 hG (h0 n (by omega)) (h0 k (by omega)) (m := 1) (by norm_num)
      (by norm_num)).2
  have w317217 : n * k + e + card ζ + card φ ≤ G^[2] g := by
    have := (w635185 hG hnk (h0 (e + card ζ + card φ) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    omega
  obtain ⟨den, cof, num, hden, w473490, hnum, hpres⟩ :=
    w215121 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (G^[2] g) hW w317217 (w628373 (hle 2) hcov)
  rw [hsucc] at hden w473490 hnum
  have hk' := input γ σ ν ζ φ 𝒜 n k e (G^[3] g) den cof num hn hW hpres
    (by have := hle 3; omega) (w628373 (hle 3) hcov) hden w473490 hnum
  rw [hsucc] at hk'
  obtain ⟨w290879, w543904⟩ : ∃ w290879 : ℕ, w290879 = G (2 * g) * (1 + card (Option (γ ⊕ (σ ⊕ ν))) * g) := ⟨_, rfl⟩
  have w374708 : w290879 ≤ G^[4] g := by
    have h2g := (w635185 hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have w688451 : G (2 * g) ≤ G^[2] g := by rw [← hsucc]; exact hG.1 (by omega)
    have hm : card (Option (γ ⊕ (σ ⊕ ν))) ≤ G^[1] g := by
      have := (w635185 hG (h0 g le_rfl) (h0 1 hg1) (m := 1) (by norm_num)
        (by norm_num)).1
      simp only [Fintype.card_option, Fintype.card_sum]
      omega
    have w575453 := (w635185 hG hm (h0 g le_rfl) (m := 2) (by norm_num) (by norm_num)).2
    have w200713 := (w635185 hG (h0 1 hg1) w575453 (m := 3) (by norm_num) (by norm_num)).1
    rw [w543904]
    exact (w635185 hG w688451 w200713 (m := 4) (by norm_num) (by norm_num)).2
  have w309768 : card ζ + card φ + d + n * k ≤ G^[4] g := by
    have := (w635185 hG hnk (h0 (card ζ + card φ + d) (by omega)) (m := 2)
      (by norm_num) (by norm_num)).1
    have := it (show 2 ≤ 4 by norm_num)
    omega
  obtain ⟨w536022, w407005, w194011⟩ := merge ζ φ d (n * k) (G^[4] g) (w290879 : ℝ) w309768 (by exact_mod_cast w374708)
  rw [hsucc] at w407005
  obtain ⟨km, w815056⟩ : ∃ km : ℕ, km = G^[6] g := ⟨_, rfl⟩
  have hkk' : G^[4] g ≤ km := w815056 ▸ it (by norm_num)
  have w058584 : k + 1 ≤ km := by
    have := (w635185 hG (h0 k (by omega)) (h0 1 hg1) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have w328261 : 0 < km := by omega
  have w991469 : w536022 ≤ km := w815056 ▸ w407005.trans (it (by norm_num))
  have w974594 : 2 * d * card (σ ⊕ ν) * g ≤ km := by
    have w682118 := (w635185 hG (h0 d (by omega)) (h0 d (by omega)) (m := 1) (by norm_num)
      (by norm_num)).1
    have hc := (w635185 hG (show 2 * d ≤ G^[1] g by omega)
      (h0 (card (σ ⊕ ν)) (by rw [Fintype.card_sum]; omega)) (m := 2) (by norm_num) (by norm_num)).2
    have := (w635185 hG hc (h0 g le_rfl) (m := 3) (by norm_num) (by norm_num)).2
    have := it (show 3 ≤ 6 by norm_num)
    omega
  have w552678 : d * card γ ≤ km := by
    have := (w635185 hG (h0 d (by omega)) (h0 (card γ) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).2
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have w259516 : 2 * g ≤ km := by
    have := (w635185 hG (h0 g le_rfl) (h0 g le_rfl) (m := 1) (by norm_num)
      (by norm_num)).1
    have := it (show 1 ≤ 6 by norm_num)
    omega
  have w172424 : n + km + d + e + card (Option γ) + card (v810589 (σ ⊕ ν) φ) +
      card (v834387 ζ φ) + card (Option σ) ≤ G^[7] g := by
    have w570746 : (g + 2) ^ 3 ≤ G^[1] g :=
      (Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ g + 2)).trans (hG.2 g)
    have w335495 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
    have w220781 : n + d + e + card (Option γ) + card (v810589 (σ ⊕ ν) φ) + card (v834387 ζ φ) +
        card (Option σ) ≤ G^[1] g := by
      simp only [v801307.v810589, v801307.v834387, Fintype.card_option, Fintype.card_sum,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      nlinarith
    have := (w635185 hG (le_of_eq w815056) w220781 (m := 7) (by norm_num) (by norm_num)).1
    omega
  have hrM : 1 ≤ ((G^[7] g : ℕ) : ℝ) * r := by
    have : (g : ℝ) ≤ G^[7] g := by exact_mod_cast hle 7
    nlinarith
  obtain ⟨w551051, w586188, w049457⟩ := w729032 (Option γ) (v810589 (σ ⊕ ν) φ) (v834387 ζ φ) (Option σ) den num
    v810589.v412643 (.inr (.inr 0)) n km d e (G^[7] g) r hn w328261 w172424
    (w814784 (it (by norm_num)) hden) (fun l => w814784 (it (by norm_num)) (hnum l)) hrM
  rw [hsucc] at w586188
  have w353351 : 0 < w551051 := by
    by_contra! h
    have : ((G^[8] g : ℕ) : ℝ) * w551051 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have w587352 : G^[99] g ≤ G' g := hGG'.2 g
  have w402699 : (2 * d * card γ + 1) * G^[8] g ≤ G' g := by
    have h1 : 2 * d * card γ + 1 ≤ G^[8] g := by
      have w682118 := (w635185 hG (h0 d (by omega)) (h0 d (by omega)) (m := 1)
        (by norm_num) (by norm_num)).1
      have hc := (w635185 hG (show 2 * d ≤ G^[1] g by omega) (h0 (card γ) (by omega))
        (m := 2) (by norm_num) (by norm_num)).2
      have := (w635185 hG hc (h0 1 hg1) (m := 3) (by norm_num) (by norm_num)).1
      have := it (show 3 ≤ 8 by norm_num)
      omega
    exact ((w635185 hG h1 le_rfl (m := 9) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans w587352
  have w037486 : g * (2 * (d + 1) * w536022 + 1) ≤ G' g := by
    have w682118 := (w635185 hG (h0 (d + 1) (by omega)) (h0 (d + 1) (by omega)) (m := 1)
      (by norm_num) (by norm_num)).1
    have hN := (w635185 hG (show 2 * (d + 1) ≤ G^[1] g by omega) w407005 (m := 6)
      (by norm_num) (by norm_num)).2
    have hN1 := (w635185 hG hN (h0 1 hg1) (m := 7) (by norm_num) (by norm_num)).1
    exact ((w635185 hG (h0 g le_rfl) hN1 (m := 8) (by norm_num) (by norm_num)).2.trans
      (it (by norm_num))).trans w587352
  have w844260 : (w536022 : ℝ) ≤ km := by exact_mod_cast w991469
  have w633647 : 2 * d * Fintype.card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast w974594
  have w972647 : (d : ℝ) * Fintype.card γ ≤ km := by exact_mod_cast w552678
  have w837573 : (0 : ℝ) < km := by exact_mod_cast w328261
  have w866273 : 1 / (km : ℝ) ≤ δ / 2 := by
    have : (2 * g : ℝ) ≤ km := by exact_mod_cast w259516
    rw [div_le_div_iff₀ w837573 two_pos]
    nlinarith
  obtain ⟨w873201, w401770⟩ : ∃ w873201 : ℝ,
      w873201 = min 1 (min (w551051 / (2 * d * Fintype.card γ + 1)) (δ / (2 * (d + 1) * w536022 + 1))) := ⟨_, rfl⟩
  have w425593 : 0 < w873201 := by rw [w401770]; positivity
  have w897975 : w873201 ≤ 1 := by rw [w401770]; exact min_le_left _ _
  have w020675 : w873201 ≤ w551051 / (2 * d * Fintype.card γ + 1) := by
    rw [w401770]; exact (min_le_right _ _).trans (min_le_left _ _)
  have w382497 : w873201 ≤ δ / (2 * (d + 1) * w536022 + 1) := by
    rw [w401770]; exact (min_le_right _ _).trans (min_le_right _ _)
  have w048134 : 2 * d * Fintype.card γ * w873201 ≤ w551051 := by
    have := (le_div_iff₀ (by positivity)).mp w020675
    linear_combination this + w425593.le
  have w013169 : ((d : ℝ) + 1) * w536022 * w873201 ≤ δ / 2 := by
    have := (le_div_iff₀ (by positivity)).mp w382497
    linear_combination this / 2 + w425593.le / 2
  refine ⟨w873201, ?_, ?_⟩
  · have w949047 : ((G^[8] g : ℕ) : ℝ) * (2 * d * card γ + 1) ≤ G' g := by
      rw [mul_comm]; exact_mod_cast w402699
    have w037945 : (g : ℝ) * (2 * (d + 1) * w536022 + 1) ≤ G' g := by exact_mod_cast w037486
    have w732275 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg1.trans ((hle 99).trans w587352)
    have w369139 : (0 : ℝ) ≤ G' g := by linarith
    rw [w401770, mul_min_of_nonneg _ _ w369139, mul_min_of_nonneg _ _ w369139, mul_one]
    refine le_min w732275 (le_min ?_ ?_)
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * d * card γ + 1 : ℝ) ≤ (2 * d * card γ + 1) * ((G^[8] g : ℕ) * w551051) :=
            le_mul_of_one_le_right (by positivity) w586188
        _ = ((G^[8] g : ℕ) * (2 * d * card γ + 1)) * w551051 := by ring
        _ ≤ G' g * w551051 := mul_le_mul_of_nonneg_right w949047 w353351.le
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
      calc (2 * (d + 1) * w536022 + 1 : ℝ) ≤ (2 * (d + 1) * w536022 + 1) * (g * δ) :=
            le_mul_of_one_le_right (by positivity) hδ
        _ = (g * (2 * (d + 1) * w536022 + 1)) * δ := by ring
        _ ≤ G' g * δ := mul_le_mul_of_nonneg_right w037945 w522544.le
  intro F _ _ hd J c t ϑ a b hdisc hI hc w654578 w370961 hD w432456 hβ hfin hinf horder
  have w331450 : w627752 F ≤ w873201 * J := hdisc
  have w148091 : 1 ≤ w627752 F := (w727006 F).1
  have w632629 : 0 < J := by
    by_contra h
    have : w873201 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w425593.le (not_lt.mp h)
    linarith
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left w632629.le w897975
    linarith
  have w036293 : w627752 F ≤ J := w331450.trans (mul_le_of_le_one_left w632629.le w897975)
  have w721259 : ∀ x : 𝓞 F, 0 ≤ w168457 x := fun x => ((w727006 F).2 x 0).2.2.2.1
  have w509994 : ∀ m : ℤ, w168457 (m : 𝓞 F) = v023688 m := fun m => ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have w564648 : J ≤ g * J := le_mul_of_one_le_left w632629.le w939040
  have hcg : ∀ j, ht (c j) ≤ g * J := fun j =>
    ((hc j).trans (mul_le_of_le_one_left w632629.le w897975)).trans w564648
  have w111155 : ∀ l, ht (t l) ≤ g * J := fun l =>
    (w654578 l).trans (mul_le_mul_of_nonneg_right w819175 w632629.le)
  have w897770 : ht ϑ ≤ g * J := w370961.trans (mul_le_mul_of_nonneg_right w819175 w632629.le)
  have hz : ∀ f i, ht (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) ≤ w290879 * J := fun f i => by
    rw [w543904]; exact w688679 quot hJ1 hcov.1 (hcov.2.2.1 f i) hcg w111155 w897770 hD
  have w312551 : ∀ f, w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D ≠ 0 ∧
      ht (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) ≤ w290879 * J := fun f => ⟨div_ne_zero (hβ f) hD,
    by rw [w543904]; exact w688679 quot hJ1 hcov.1 (hcov.2.2.2 f) hcg w111155 w897770 hD⟩
  obtain ⟨w102596, w281531, w882282, w385388, hyc⟩ := denominator F γ c
  obtain ⟨w417231, w595534, w745876, w249528, w500833⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (w873201 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, w873201 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * (g * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, g * J := Finset.sum_le_sum fun l _ => w111155 l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w365406 : Real.log w102596 ≤ d * (Fintype.card γ * (w873201 * J)) := by
    rw [← hdR]; exact w385388.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have w430943 : ∀ g, w168457 (w281531 g) ≤ 2 * d * (Fintype.card γ * (w873201 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have w768488 : Real.log w417231 ≤ d * (Fintype.card (σ ⊕ ν) * (g * J)) := by
    rw [← hdR]; exact w249528.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have w639003 : ∀ l, w168457 (w595534 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) := fun l => by
    rw [← hdR]; exact (w500833 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have w261530 : w168457 (w102596 : 𝓞 F) = Real.log w102596 := by
    rw [← w154764 w102596 w882282, ← w509994]; norm_cast
  have w860208 : w168457 (w417231 : 𝓞 F) = Real.log w417231 := by
    rw [← w154764 w417231 w745876, ← w509994]; norm_cast
  have w715338 : 2 * d * (Fintype.card (σ ⊕ ν) * (g * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right w633647 w632629.le
    linarith
  obtain ⟨nn, ww, w580876, gg, U, M, μ, w773892, w698586, w653346, hyg, w359384, w984884, w416294, w340323, w646646, w527116, w491374, hS0, w759487,
      hnorm⟩ :=
    w194011 F hd J (fun f i => w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D)
      (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b w036293 hz w312551 hfin hinf
  obtain ⟨w085608, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have w221587 : 0 ≤ w773892 := (w721259 _).trans (w653346 w085608 true).2.1
  have w854187 : 0 ≤ w698586 := (w721259 _).trans (hyg w085608).1
  let x : v810589 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (w417231 : 𝓞 F) w595534)
    (Sum.elim
      (fun q => if q.2 = 2 then w580876 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : v834387 ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let w476996 : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (w102596 : 𝓞 F) w281531
  let τ : v810589 (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then w698586 / J else if q.2 = 3 then (km : ℝ) else w773892 / J)
        (fun j => if j = 0 then (km : ℝ) else w168457 M / J)))
    (fun o => o.elim (km : ℝ) fun _ => w773892 / J)
  have hxd : ∀ f s, x (v810589.v796865 f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = w580876 f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP :=
    (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (w281531 g) = algebraMap (𝓞 F) F (w102596 : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (w595534 l) = algebraMap (𝓞 F) F (w417231 : 𝓞 F) * t l
      rw [map_natCast]; exact (w500833 l).1) w432456
  dsimp only at hP
  obtain ⟨w248341, -, w286332⟩ := hP
  have w328628 := fun j s =>
    w980571 (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (w021680 c t 𝒜.D)
    (fun f => w930919 c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (v810589.v796865 f true)) ^ (n * k)
      / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (w580876 f : F) * nn f true ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have w578794 : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (v810589.v796865 f false)) ^ (n * k)
      / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have w728137 : ∏ f, w930919 c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have w713276 : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 := fun hu h =>
    hu (inj (by rw [h, map_zero]))
  have hunit :
      IsUnit (w021680 (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))
        den) := by
    refine w248341.mpr
      ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f), ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (w713276 (Nat.cast_ne_zero.mpr w882282.ne'))
    · exact isUnit_iff_ne_zero.mpr (w713276 (Nat.cast_ne_zero.mpr w745876.ne'))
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
  have w023701 : (w536022 : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right w844260 w632629.le
  have w277847 : 2 * ((d : ℝ) * (Fintype.card γ * (w873201 * J))) ≤ w551051 * J := by
    have := mul_le_mul_of_nonneg_right w048134 w632629.le
    linear_combination this
  have w574633 : 0 ≤ (d : ℝ) * (Fintype.card γ * (w873201 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * (g * J)) := by positivity
  have w167635 : w980936 den num km w551051 J c' w476996 τ (w102596 : ℤ) := by
    refine ⟨w331450.trans (mul_le_mul_of_nonneg_right ?_ w632629.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : w873201 ≤ w551051 := w020675.trans (div_le_self w353351.le
        (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        change w168457 (w102596 : 𝓞 F) ≤ w551051 * J
        rw [w261530]
        linear_combination w365406 + w574633 + w277847
      | some g =>
        change w168457 (w281531 g) ≤ w551051 * J
        linear_combination w430943 g + w277847
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change w168457 (w417231 : 𝓞 F) ≤ km * J
          rw [w860208]
          linear_combination w768488 + hpost + w715338
        | some l =>
          exact ⟨(w639003 l).trans w715338, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change w168457 (nn f false) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f false).2.1
          · change w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 (nn f true) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (w653346 f true).2.1
          · change w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 (w580876 f) ≤ w698586 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact (hyg f).1
          · change w698586 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w984884.trans w023701
        · refine ⟨?_, le_rfl⟩
          change w168457 (gg f) ≤ km * J
          exact (hyg f).2.trans w023701
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change w168457 U ≤ km * J
          exact w340323.trans w023701
        · refine ⟨?_, ?_⟩
          · change w168457 M ≤ w168457 M / J * J
            rw [div_mul_cancel₀ _ w632629.ne']
          · change w168457 M / J ≤ km
            rw [div_le_iff₀ w632629]
            exact (w527116.trans (mul_le_mul_of_nonneg_left w036293 (Nat.cast_nonneg w536022))).trans w023701
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change w168457 μ ≤ km * J
          exact w491374.trans w023701
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change w168457 (ww f s i) ≤ w773892 / J * J
            rw [div_mul_cancel₀ _ w632629.ne']; exact ((w653346 f s).2.2 i).2
          · change w773892 / J ≤ km
            rw [div_le_iff₀ w632629]; exact w359384.trans w023701
    · intro h0
      have w918091 : w021680 c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, w918091, map_zero])
    · intro l
      change w021680 c' x den * w' l = w021680 c' x (num l)
      apply inj
      rw [map_mul, hden, w890621]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr w882282.ne', ?_⟩
      rw [w154764 w102596 w882282]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left w632629.le w897975)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right w972647 w632629.le
      linear_combination w365406 + h1 + h2
  have w950555 : 0 ≤ w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J) := by
    have := w721259 M
    positivity
  have w572919 : ((d : ℝ) * (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) + 1 / km) * J ≤
      v023688 (Algebra.norm ℤ (w476996 (.inl (.inr (.inr 0))))) := by
    change _ ≤ v023688 (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) + 1 / km) * J =
        d * w168457 M + d * (w698586 + ((n * k : ℕ) : ℝ) * w773892) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * w168457 M ≤ d * (w536022 * w627752 F) := mul_le_mul_of_nonneg_left w527116 (Nat.cast_nonneg d)
    have w978127 : ((d : ℝ) + 1) * w536022 * w627752 F ≤ ((d : ℝ) + 1) * w536022 * (w873201 * J) :=
      mul_le_mul_of_nonneg_left w331450 (by positivity)
    have h_c : ((d : ℝ) + 1) * w536022 * w873201 * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right w013169 w632629.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right w866273 w632629.le
    linear_combination hnorm + horder + h_a + w978127 + h_c + h_e
  have w887369 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (w102596 : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (w357961.w080701.w702044 p),
      v861911 p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) v810589.v412643
        (.inr (.inr 0)) τ
        (w168457 M / J + w698586 / J + ((n * k : ℕ) : ℝ) * (w773892 / J)) e km := by
    intro p _ hp w237598 s
    have w426988 : ¬ p ∣ w102596 := fun h => w237598 (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (w102596 : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (w102596 : WittVector p (w357961.w080701.w702044 p)).coeff 0 =
          WittVector.constantCoeff (w102596 : WittVector p (w357961.w080701.w702044 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => w426988 ((CharP.cast_eq_zero_iff (w357961.w080701.w702044 p) p w102596).mp h0)
    have hu : s (w102596 : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have w577065 := w062239 hI w102596 w281531 (fun g => (hyc g).1) s _ hu
    obtain ⟨m, Q, A, R, h, w767044, w768426, w834938, hQ⟩ := w694793 p (by omega) _ w577065
    have w673740 : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (w281531 g)) := fun g => by
      change s (w281531 g) = s (w102596 : 𝓞 F) * (↑hsN.unit⁻¹ * s (w281531 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (v810589.v796865 f true)) ≤ w773892 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ w698586 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ w773892 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ w673740 m Q A R h w767044 w768426 w834938 hQ τ (w773892 / J) (w698586 / J)
      (div_nonneg w221587 w632629.le) hτ km hkk'
  have w365541 := w049457 F hd J _ c' w476996 τ (w102596 : ℤ) w167635 w950555 w572919 w887369
  exact w302894 w727006 _ (w417231 : 𝓞 F) (Nat.cast_ne_zero.mpr w745876.ne')
    (fun l => w595534 (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (w500833 (.inl l)).1) w365541


end w439130.V.w618655.v477383
