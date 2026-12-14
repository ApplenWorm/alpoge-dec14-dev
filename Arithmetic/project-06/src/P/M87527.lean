import P.M48614
import P.M35996
import P.M26584
import P.M93010

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307 Height
open w439130.v896959 (w168457 w627752)
open Fintype (card)

namespace w467986

def w241222 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * (1 + G g * (g + 1) ^ 2 + g * (g + 1)) + G g * (g + 1) ^ 2

theorem w522362 {G : ℕ → ℕ} (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b ∧ x * y ≤ G^[max i j + 1] b :=
  ⟨hG.v707039 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _)),
    hG.v904578 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))⟩

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P) (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem w344077 {γ ι ζ φ : Type} {𝒜 : v748001 γ ι ζ φ} {g g' : ℕ} (h : w420545 g 𝒜) (hg : g ≤ g') :
    w420545 g' 𝒜 :=
  ⟨w586498 h.1 hg, ⟨h.2.1.1.trans hg, fun k => w586498 (h.2.1.2 k) hg⟩,
    fun f i => ⟨(h.2.2.1 f i).1.trans hg, fun k => w586498 ((h.2.2.1 f i).2 k) hg⟩,
    fun f => ⟨(h.2.2.2 f).1.trans hg, fun k => w586498 ((h.2.2.2 f).2 k) hg⟩⟩

section Height
variable {F : Type} [Field F] [NumberField F]

theorem w050707 (x : F) (i : ℕ) : ht (x ^ i) ≤ i * ht x := by
  induction i with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, w817985.w658758, le_refl]
  | succ i ih =>
    rw [pow_succ]
    have := w817985.w748277 (x ^ i) x
    push_cast
    linarith

theorem w878122 (y : ℕ → F) (m : ℕ) :
    ht (∑ i ∈ Finset.range m, y i) ≤ ∑ i ∈ Finset.range m, (Real.log 2 + ht (y i)) := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, w817985.w158926, le_refl]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have := w817985.w080101 (∑ i ∈ Finset.range m, y i) (y m)
    linarith

theorem w069471 {G : ℕ → ℕ} (hQ : w332159 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : MvPolynomial (γ ⊕ ι) ℤ} (hP : v992012 g P) (c : γ → F) (t : ι → F) {L : ℝ} (hc : ∀ i, ht (c i) ≤ L)
    (ht' : ∀ l, ht (t l) ≤ L) : ht (w021680 c t P) ≤ G g * (1 + (card γ + card ι) * L) := by
  have hq : w913216 g (Sum.elim c t) (w021680 c t P) := by
    refine ⟨P, 1, hP, ⟨by simp, ?_⟩, by simp, ?_⟩
    · rw [support_one, Finset.sum_singleton]
      simpa using Nat.one_le_two_pow
    · rw [map_one, one_mul]
      rfl
  have h := hQ g F (γ ⊕ ι) (Sum.elim c t) _ hq
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr] at h
  have h1 : ∑ i, ht (c i) ≤ card γ * L := by
    calc ∑ i, ht (c i) ≤ ∑ _i : γ, L := Finset.sum_le_sum fun i _ => hc i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ l, ht (t l) ≤ card ι * L := by
    calc ∑ l, ht (t l) ≤ ∑ _l : ι, L := Finset.sum_le_sum fun l _ => ht' l
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w736210 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (w021680 c t P) ≤ G g * (1 + (∑ i, ht (c i) + ∑ l, ht (t l))) := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) w736210

theorem w739521 {G : ℕ → ℕ} (hQ : w332159 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (hP : w596923 g P) (c : γ → F) (t : ι → F) (ϑ : F) {L : ℝ}
    (hL : 0 ≤ L) (hc : ∀ i, ht (c i) ≤ L) (ht' : ∀ l, ht (t l) ≤ L) (w370961 : ht ϑ ≤ L) :
    ht (w930919 c t ϑ P) ≤ (g + 1) * (1 + G g * (1 + (card γ + card ι) * L) + g * L) := by
  have w463900 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have w736210 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  set B : ℝ := 1 + G g * (1 + (card γ + card ι) * L) + g * L with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  unfold w930919
  rw [Polynomial.eval₂_eq_sum_range]
  have w220495 : ∀ i ∈ Finset.range (P.natDegree + 1),
      Real.log 2 + ht (w021680 c t (P.coeff i) * ϑ ^ i) ≤ B := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := by
      have := Finset.mem_range.mp hi
      exact_mod_cast (show i ≤ g by have := hP.1; omega)
    have h1 := w817985.w748277 (w021680 c t (P.coeff i)) (ϑ ^ i)
    have h2 := w050707 ϑ i
    have h3 := w069471 hQ (hP.2 i) c t hc ht'
    have h4 : (i : ℝ) * ht ϑ ≤ g * L := by
      have h0 : (0 : ℝ) ≤ ht ϑ := by
        unfold w351061.ht
        exact div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [hB]
    linarith
  have w795580 : ((P.natDegree + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.add_le_add_right hP.1 1
  calc ht (∑ i ∈ Finset.range (P.natDegree + 1), w021680 c t (P.coeff i) * ϑ ^ i)
      ≤ ∑ i ∈ Finset.range (P.natDegree + 1), (Real.log 2 + ht (w021680 c t (P.coeff i) * ϑ ^ i)) :=
        w878122 _ _
    _ ≤ ∑ _i ∈ Finset.range (P.natDegree + 1), B := Finset.sum_le_sum w220495
    _ = ((P.natDegree + 1 : ℕ) : ℝ) * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (g + 1) * B := mul_le_mul_of_nonneg_right w795580 hB0

theorem w249338 {G : ℕ → ℕ} (hQ : w332159 G) {γ ι : Type} [Fintype γ] [Fintype ι] {g : ℕ}
    {P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} {D : MvPolynomial (γ ⊕ ι) ℤ} (hP : w596923 g P) (hD : v992012 g D)
    (hm : card γ + card ι ≤ g) {J : ℝ} (w513829 : 1 ≤ J) (c : γ → F) (t : ι → F) (ϑ : F)
    (hc : ∀ i, ht (c i) ≤ (g + 1) * J) (ht' : ∀ l, ht (t l) ≤ (g + 1) * J) (w370961 : ht ϑ ≤ (g + 1) * J) :
    ht (w930919 c t ϑ P / w021680 c t D) ≤ w241222 G g * J := by
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have w736210 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hL : (0 : ℝ) ≤ (g + 1) * J := by positivity
  have hm' : (card γ + card ι : ℝ) ≤ g := by exact_mod_cast hm
  have h1 := w739521 hQ hP c t ϑ hL hc ht' w370961
  have h2 := w069471 hQ hD c t hc ht'
  have h3 := w817985.w879351 (w930919 c t ϑ P) (w021680 c t D)
  have h4 : 1 + (card γ + card ι : ℝ) * ((g + 1) * J) ≤ (g + 1) ^ 2 * J := by
    have : (card γ + card ι : ℝ) * ((g + 1) * J) ≤ g * ((g + 1) * J) := mul_le_mul_of_nonneg_right hm' hL
    nlinarith
  have h5 : (G g : ℝ) * (1 + (card γ + card ι) * ((g + 1) * J)) ≤ G g * (g + 1) ^ 2 * J := by
    have := mul_le_mul_of_nonneg_left h4 w736210
    linarith
  have w911673 : (1 : ℝ) + G g * (1 + (card γ + card ι) * ((g + 1) * J)) + g * ((g + 1) * J) ≤
      (1 + G g * (g + 1) ^ 2 + g * (g + 1)) * J := by nlinarith
  have h7 := mul_le_mul_of_nonneg_left w911673 (by positivity : (0 : ℝ) ≤ g + 1)
  unfold w241222
  push_cast
  nlinarith

end Height

end w467986

open w467986 w817985 in
theorem w402613 : w467986 := by
  intro denominator G G' hGG' w729032 merge w215121 input w543296 quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d g δ C0 r hW hn w694876 w694793 hsize hcover hδ w819175 hr
  classical
  have hG := hGG'.1
  have w727006 := w692435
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
  obtain ⟨w536022, w062718, w194011⟩ := merge ζ φ d (n * k) (w290879 + g * g + g) (w290879 : ℝ) (by omega)
    (by exact_mod_cast (show w290879 ≤ w290879 + g * g + g by omega))
  obtain ⟨km, w815056⟩ : ∃ km : ℕ, km = G (G (g + g * g) + g) + w536022 + (g + 1) ^ 4 := ⟨_, rfl⟩
  have w375690 : d ≤ g := by omega
  have w320512 : card (σ ⊕ ν) ≤ g := by omega
  have w431311 : 2 * g * g * g + g * g + 2 * g + 1 ≤ (g + 1) ^ 4 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2), Nat.zero_le g]
  have hdc : 2 * d * card (σ ⊕ ν) * g ≤ 2 * g * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl w375690) w320512) le_rfl
  have w356450 : d * card γ ≤ g * g := Nat.mul_le_mul w375690 (by omega)
  have hkk' : G (G (g + g * g) + g) ≤ km := by omega
  have w058584 : k + 1 ≤ km := by omega
  have w328261 : 0 < km := by omega
  have w844260 : (w536022 : ℝ) ≤ km := by exact_mod_cast (show w536022 ≤ km by omega)
  have w633647 : 2 * d * card (σ ⊕ ν) * (g : ℝ) ≤ km := by exact_mod_cast (show 2 * d * card (σ ⊕ ν) * g ≤ km by omega)
  have w972647 : (d : ℝ) * card γ ≤ km := by exact_mod_cast (show d * card γ ≤ km by omega)
  have w259516 : (2 * g : ℝ) ≤ km := by exact_mod_cast (show 2 * g ≤ km by omega)
  have w837573 : (0 : ℝ) < km := by exact_mod_cast w328261
  have w866273 : 1 / (km : ℝ) ≤ δ / 2 := by
    rw [div_le_div_iff₀ w837573 two_pos]
    nlinarith only [mul_le_mul_of_nonneg_right w259516 w522544.le, hδ]
  obtain ⟨w285131, w998494⟩ : ∃ w285131 : ℕ, w285131 = km + G (g + g * g) + 8 * (g + 1) ^ 2 := ⟨_, rfl⟩
  have hsq : g ≤ (g + 1) ^ 2 := (Nat.le_succ g).trans (Nat.le_self_pow two_ne_zero _)
  have w335495 : card φ * card ζ ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have w609937 : 2 * g * g + 10 * g + 6 ≤ 8 * (g + 1) ^ 2 := by ring_nf; nlinarith only [Nat.zero_le (g ^ 2), Nat.zero_le g]
  obtain ⟨w551051, w586188, w049457⟩ := w729032 (Option γ) (v810589 (σ ⊕ ν) φ) (v834387 ζ φ) (Option σ) den num
    v810589.v412643 (.inr (.inr 0)) n km d e w285131 r hn w328261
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
  obtain ⟨w873201, w401770⟩ : ∃ w873201 : ℝ,
      w873201 = min 1 (min (w551051 / (2 * d * card γ + 1)) (δ / (2 * (d + 1) * w536022 + 1))) := ⟨_, rfl⟩
  have w425593 : 0 < w873201 := by rw [w401770]; positivity
  have w897975 : w873201 ≤ 1 := by rw [w401770]; exact min_le_left _ _
  have w020675 : w873201 ≤ w551051 / (2 * d * card γ + 1) := by
    rw [w401770]; exact (min_le_right _ _).trans (min_le_left _ _)
  have w382497 : w873201 ≤ δ / (2 * (d + 1) * w536022 + 1) := by
    rw [w401770]; exact (min_le_right _ _).trans (min_le_right _ _)
  have w921895 : (0 : ℝ) < 2 * d * card γ + 1 := by positivity
  have w633376 : (0 : ℝ) < 2 * (d + 1) * w536022 + 1 := by positivity
  have w048134 : 2 * d * card γ * w873201 ≤ w551051 := by
    have := (le_div_iff₀ w921895).mp w020675
    linear_combination this + w425593.le
  have w013169 : ((d : ℝ) + 1) * w536022 * w873201 ≤ δ / 2 := by
    have := (le_div_iff₀ w633376).mp w382497
    linear_combination this / 2 + w425593.le / 2
  have w405464 : 1 ≤ (G' g : ℝ) * w873201 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, T = (2 * d * card γ + 1) * G w285131 + (2 * (d + 1) * w536022 + 1) * g + 1 := ⟨_, rfl⟩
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
    have ld : d ≤ G^[0] g := w375690
    have w389263 : card γ ≤ G^[0] g := show card γ ≤ g by omega
    have w492612 : d + 1 ≤ G^[1] g := by omega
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
    have w823203 := (w522362 hG (w522362 hG (w522362 hG w606791 ld).2 w389263).2 w152096).1
    have w748634 := (w522362 hG w823203 f1).2
    have w105799 := (w522362 hG (w522362 hG (w522362 hG w606791 w492612).2 nm).2 w152096).1
    have t10 := (w522362 hG (w522362 hG w748634 (w522362 hG w105799 w702372).2).1 w152096).1
    have w743664 : T ≤ G' g := hGG'.le ((le_of_eq hT).trans t10) (by decide)
    have hTR : (T : ℝ) = (2 * d * card γ + 1) * G w285131 + (2 * (d + 1) * w536022 + 1) * g + 1 := by rw [hT]; push_cast; ring
    have w544008 : (0 : ℝ) ≤ G w285131 := Nat.cast_nonneg _
    have w595136 : (0 : ℝ) ≤ w536022 := Nat.cast_nonneg _
    have w857782 : 1 ≤ (T : ℝ) * w873201 := by
      rw [w401770, mul_min_of_nonneg _ _ (Nat.cast_nonneg T), mul_min_of_nonneg _ _ (Nat.cast_nonneg T)]
      refine le_min ?_ (le_min ?_ ?_)
      · rw [hTR]
        have : (0 : ℝ) ≤ (2 * d * card γ + 1) * G w285131 + (2 * (d + 1) * w536022 + 1) * g := by positivity
        linarith only [this]
      · rw [← mul_div_assoc, le_div_iff₀ w921895, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left w586188 w921895.le
        have h2 : (0 : ℝ) ≤ ((2 * (d + 1) * w536022 + 1) * g + 1) * w551051 := by positivity
        nlinarith only [h1, h2]
      · rw [← mul_div_assoc, le_div_iff₀ w633376, one_mul, hTR]
        have h1 := mul_le_mul_of_nonneg_left hδ w633376.le
        have h2 : (0 : ℝ) ≤ ((2 * d * card γ + 1) * G w285131 + 1) * δ := by positivity
        nlinarith only [h1, h2]
    exact w857782.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w743664) w425593.le)
  refine ⟨w873201, w405464, ?_⟩
  intro F _ _ hd J c t ϑ a b hdisc hI hc w654578 w370961 hD w432456 hβ hfin hinf horder
  have w331450 : w627752 F ≤ w873201 * J := hdisc
  have w148091 : 1 ≤ w627752 F := (w727006 F).1
  have w632629 : 0 < J := by
    by_contra h
    have : w873201 * J ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w425593.le (not_lt.mp h)
    linarith only [this, w331450, w148091]
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left w632629.le w897975
    linarith only [this, w331450, w148091]
  have w036293 : w627752 F ≤ J := w331450.trans (mul_le_of_le_one_left w632629.le w897975)
  have w721259 : ∀ x : 𝓞 F, 0 ≤ w168457 x := fun x => ((w727006 F).2 x 0).2.2.2.1
  have w509994 : ∀ m : ℤ, w168457 (m : 𝓞 F) = v023688 m := fun m => ((w727006 F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have w564648 : (0 : ℝ) ≤ g * J := by positivity
  have w413845 : C0 * J ≤ g * J := mul_le_mul_of_nonneg_right w819175 w632629.le
  have w451196 : (g : ℝ) * J ≤ (g + 1) * J := by linarith only [w632629]
  have w916902 : ∀ i, ht (c i) ≤ (g + 1) * J := fun i => by
    have := mul_le_mul_of_nonneg_right w897975 w632629.le
    linarith only [hc i, this, w564648]
  have w262778 : ∀ l, ht (t l) ≤ (g + 1) * J := fun l => (w654578 l).trans (w413845.trans w451196)
  have w775709 : ht ϑ ≤ (g + 1) * J := w370961.trans (w413845.trans w451196)
  have hz : ∀ f i, ht (w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D) ≤ (w290879 : ℝ) * J := fun f i => by
    rw [w543904]; exact w249338 quot (hcover.2.2.1 f i) hcover.1 hcard hJ1 c t ϑ w916902 w262778 w775709
  have w312551 : ∀ f, w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D ≠ 0 ∧
      ht (w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) ≤ (w290879 : ℝ) * J := fun f =>
    ⟨div_ne_zero (hβ f) hD, by rw [w543904]; exact w249338 quot (hcover.2.2.2 f) hcover.1 hcard hJ1 c t ϑ w916902 w262778 w775709⟩
  obtain ⟨w102596, w281531, w882282, w385388, hyc⟩ := denominator F γ c
  obtain ⟨w417231, w595534, w745876, w249528, w500833⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (w873201 * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, w873201 * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((g : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (g : ℝ) * J := Finset.sum_le_sum fun l _ => (w654578 l).trans w413845
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w365406 : Real.log w102596 ≤ d * (Fintype.card γ * (w873201 * J)) := by
    rw [← hdR]; exact w385388.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have w430943 : ∀ g, w168457 (w281531 g) ≤ 2 * d * (Fintype.card γ * (w873201 * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have w768488 : Real.log w417231 ≤ d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by
    rw [← hdR]; exact w249528.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have w639003 : ∀ l, w168457 (w595534 l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (w500833 l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have w261530 : w168457 (w102596 : 𝓞 F) = Real.log w102596 := by
    rw [← w154764 w102596 w882282, ← w509994]; norm_cast
  have w860208 : w168457 (w417231 : 𝓞 F) = Real.log w417231 := by
    rw [← w154764 w417231 w745876, ← w509994]; norm_cast
  have w715338 : 2 * d * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right w633647 w632629.le
    linarith only [this]
  obtain ⟨nn, ww, w580876, gg, U, M, μ, w773892, w698586, w653346, hyg, w359384, w984884, w416294, w340323, w646646, w527116, w491374, hS0, w759487, hnorm⟩ :=
    w194011 F hd J (fun f i => w930919 c t ϑ (𝒜.z f i) / w021680 c t 𝒜.D)
      (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b w036293 hz w312551 hfin hinf
  obtain ⟨w085608, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have w221587 : 0 ≤ w773892 := (w721259 _).trans (w653346 w085608 true).2.1
  have w854187 : 0 ≤ w698586 := (w721259 _).trans (hyg w085608).1
  let x : v810589 (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (w417231 : 𝓞 F) w595534)
    (Sum.elim (fun q => if q.2 = 2 then w580876 q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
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
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      show algebraMap (𝓞 F) F (w281531 g) = algebraMap (𝓞 F) F (w102596 : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      show algebraMap (𝓞 F) F (w595534 l) = algebraMap (𝓞 F) F (w417231 : 𝓞 F) * t l
      rw [map_natCast]; exact (w500833 l).1) w432456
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
  have w277847 : 2 * ((d : ℝ) * (Fintype.card γ * (w873201 * J))) ≤ w551051 * J := by
    have := mul_le_mul_of_nonneg_right w048134 w632629.le
    linear_combination this
  have w574633 : 0 ≤ (d : ℝ) * (Fintype.card γ * (w873201 * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((g : ℝ) * J)) := by positivity
  have w167635 : w980936 den num km w551051 J c' w476996 τ (w102596 : ℤ) := by
    refine ⟨w331450.trans (mul_le_mul_of_nonneg_right ?_ w632629.le), ?_, ?_, ?_, ?_, ?_⟩
    · have : w873201 ≤ w551051 := w020675.trans (div_le_self w353351.le (by linarith [show (0 : ℝ) ≤ 2 * d * Fintype.card γ by positivity]))
      exact this
    · intro o
      cases o with
      | none =>
        show w168457 (w102596 : 𝓞 F) ≤ w551051 * J
        rw [w261530]
        linear_combination w365406 + w574633 + w277847
      | some g =>
        show w168457 (w281531 g) ≤ w551051 * J
        linear_combination w430943 g + w277847
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          show w168457 (w417231 : 𝓞 F) ≤ km * J
          rw [w860208]
          linear_combination w768488 + hpost + w715338
        | some l =>
          exact ⟨(w639003 l).trans w715338, le_rfl⟩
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
            exact (w527116.trans (mul_le_mul_of_nonneg_left w036293 (Nat.cast_nonneg w536022))).trans w023701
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
    show _ ≤ v023688 (Algebra.norm ℤ U)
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
  have w887369 : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (w102596 : ℤ) → ∀ s : 𝓞 F →+* WittVector p (w357961.w080701.w702044 p),
      v861911 p _ n (specialize (s ∘ c') den) (fun l => specialize (s ∘ c') (num l)) v810589.v412643 (.inr (.inr 0)) τ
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
      show s (w281531 g) = s (w102596 : 𝓞 F) * (↑hsN.unit⁻¹ * s (w281531 g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (v810589.v796865 f true)) ≤ w773892 / J ∧ τ (.inl (.inr (.inl (f, 2)))) ≤ w698586 / J ∧
        ∀ i, τ (.inr (some (f, true, i))) ≤ w773892 / J := fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    exact hk' p (s ∘ c') _ w673740 m Q A R h w767044 w768426 w834938 hQ τ (w773892 / J) (w698586 / J) (div_nonneg w221587 w632629.le) hτ km hkk'
  have w365541 := w049457 F hd J _ c' w476996 τ (w102596 : ℤ) w167635 w950555 w572919 w887369
  exact w302894 w727006 _ (w417231 : 𝓞 F) (Nat.cast_ne_zero.mpr w745876.ne') (fun l => w595534 (.inl l))
    (fun l => t (.inl l)) rfl (fun l => rfl) (fun l => by rw [map_natCast]; exact (w500833 (.inl l)).1) w365541

end w439130.V.w618655.v477383
