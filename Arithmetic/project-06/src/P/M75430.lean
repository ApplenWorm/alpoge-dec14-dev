import P.M77075
import P.M35996
import P.M93010

noncomputable section
namespace w439130.v262029.w374723.v477383
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307
open w439130.V w439130.V.w618655 w439130.V.v801307.w739217
open w439130.v896959 (w168457 w627752)
open Fintype (card)

namespace w079588

variable {G : ℕ → ℕ} {b : ℕ}

theorem w224220 (h : w767388 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x + y ≤ G^[l] b :=
  h.up (h.v707039 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem w977486 (h : w767388 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x * y ≤ G^[l] b :=
  h.up (h.v904578 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem w418660 (h : w767388 G) {i j l x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b)
    (hl : max i j + 1 ≤ l := by omega) : x ^ y ≤ G^[l] b :=
  h.up (h.v049081 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))) hl

theorem v922809 (h : w767388 G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) : G x ≤ G^[l] b :=
  h.up (h.v073861 hx) hl

theorem w476541 (h : w767388 G) {i l x : ℕ} (hx : x ≤ G^[i] b) (hl : i + 1 ≤ l := by omega) :
    x.factorial ≤ G^[l] b :=
  h.up (h.v435866 hx) hl

theorem w387647 (h : w767388 G) (c : ℕ) : c ≤ G^[c] b := (Nat.le_add_left c b).trans (h.w877084 c b)

theorem w417212 {G' : ℕ → ℕ} (w513829 : v383889 1 G G') {i x : ℕ} (hx : x ≤ G^[i] b) (hi : i ≤ 99 := by omega) :
    x ≤ G' b :=
  (v383889.lift (i := 0) w513829).le hx hi

theorem w558304 {d : ℕ} {μ : Type} [Fintype μ] [DecidableEq μ] {C C' : ℝ} (hC : C ≤ C')
    (h : w461228 d μ C) : w461228 d μ C' := by
  intro F _ _ hd y w L Y hL hy w463900 hind
  have w970660 : 1 ≤ w627752 F := (w692435 F).1
  have w144644 : C * w627752 F ≤ C' * w627752 F := mul_le_mul_of_nonneg_right hC (by linarith)
  obtain ⟨t, v, w557112, hb⟩ := h F hd y w L Y hL hy (by linarith) hind
  exact ⟨t, v, w557112, fun b i => ⟨(hb b i).1.trans (by linarith), (hb b i).2⟩⟩

theorem w532774 {x y z : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ x * y) (hz : 1 ≤ x * z) : 1 ≤ x * min y z := by
  rw [mul_min_of_nonneg _ _ hx]; exact le_min hy hz

end w079588


set_option maxHeartbeats 800000 in
open w079588 in
theorem w513673 : w079588 := by
  intro w698973 w922230 w735342 w720662 hP G G' w513829 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d a a' κ E g r
    hn hsize hden hnum hgr
  have hG : w767388 G := w513829.1
  have hg : 1 ≤ g := Nat.one_le_iff_ne_zero.2 (by rintro rfl; norm_num at hgr)
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨r₀, hr₀⟩ : ∃ x : ℝ, x = 1 / g := ⟨_, rfl⟩
  have w937546 : 0 < r₀ := by rw [hr₀]; positivity
  have w457223 : (g : ℝ) * r₀ = 1 := by rw [hr₀]; field_simp
  have w160203 : r₀ ≤ 1 := by nlinarith
  have hr₀r : r₀ ≤ r := by nlinarith
  have hN₀ : w417057 γ α den (G g) := by
    obtain ⟨h1, h2⟩ := bound γ α den g hden
    exact ⟨fun R _ c => (h1 R c).trans (hG.v269580 g).le, h2⟩
  have w854262 : ∀ q, w417057 γ (v409706 α β (w803328 σ κ))
      (w824710 den num e u a E (Subtype.val : w803328 σ κ → σ →₀ ℕ) q) (G (g + 2)) := by
    intro q
    obtain ⟨h1, h2⟩ := bound _ _ _ (g + 2) (w922230 γ α β σ den num e u a E κ g hden hnum (by omega) q)
    exact ⟨fun R _ c => (h1 R c).trans (hG.v269580 _).le, h2⟩
  obtain ⟨C, w579527, hC⟩ := short d (w803328 σ κ)
  obtain ⟨C₀, hC₀⟩ : ∃ x : ℝ, x = max C 0 := ⟨_, rfl⟩
  have w279872 : 0 ≤ C₀ := hC₀ ▸ le_max_right C 0
  have w664268 : |C₀| = C₀ := abs_of_nonneg w279872
  have w288573 : w461228 d (w803328 σ κ) C₀ := w558304 (hC₀ ▸ le_max_left C 0) hC
  have w822124 : C₀ ≤ (G (d + card (w803328 σ κ)) : ℝ) := hC₀ ▸ max_le w579527 (Nat.cast_nonneg _)
  obtain ⟨c₀, w563920, hc₀⟩ := algebra d (G g) n k a a' κ E hn
  obtain ⟨W₀, w783065⟩ : ∃ x : ℝ, x = r₀ + κ * k + |C₀| + 1 := ⟨_, rfl⟩
  obtain ⟨w369169, w773064⟩ : ∃ x : ℝ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = k + a * k + (d + 1 + E) * w369169 + 2 * W₀ := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = k + d * (2 * w369169 + W₀ + card (w803328 σ κ) * W₀ +
      (card (w803328 σ κ)).factorial) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℕ, x = 2 + κ * k + G (d + card (w803328 σ κ)) := ⟨_, rfl⟩
  obtain ⟨w153357, hpn⟩ : ∃ x : ℕ, x = G g * (k + 1) + 2 * d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℕ, x = k + a * k + (d + 1 + E) * w153357 + 2 * w := ⟨_, rfl⟩
  obtain ⟨w466947, haN⟩ : ∃ x : ℕ, x = c₀ * t + 1 + a' * w + d * a' * w := ⟨_, rfl⟩
  obtain ⟨w128421, w917417⟩ : ∃ x : ℕ, x = w466947 + w + g := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ x : ℕ, x = k + d * (2 * w153357 + w + card (w803328 σ κ) * w +
      (card (w803328 σ κ)).factorial) := ⟨_, rfl⟩
  have w896118 : (0 : ℝ) ≤ κ * k := by positivity
  have w971812 : 0 ≤ W₀ := by rw [w783065]; linarith [abs_nonneg C₀]
  have w972700 : W₀ ≤ w := by rw [w783065, w664268, hw]; push_cast; linarith
  have w617218 : w369169 = w153357 := by rw [w773064, hpn]; push_cast; ring
  have w421401 : T ≤ t := by rw [hT, ht, w617218]; push_cast; linarith
  have w404670 : 0 ≤ T := by
    rw [hT, w617218]
    have : (0 : ℝ) ≤ (d + 1 + E) * w153357 := by positivity
    have : (0 : ℝ) ≤ a * k := by positivity
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have w532532 : K₁ ≤ K := by
    rw [hK₁, hK, w617218]
    have := mul_le_mul_of_nonneg_left w972700 (by positivity : (0 : ℝ) ≤ d * (1 + card (w803328 σ κ)))
    push_cast; linarith
  have hAa : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ w466947 := by
    have := mul_le_mul_of_nonneg_left w421401 (by positivity : (0 : ℝ) ≤ c₀)
    have := mul_le_mul_of_nonneg_left w972700 (by positivity : (0 : ℝ) ≤ a' + d * a')
    rw [haN]; push_cast; linarith
  have w671926 : 0 ≤ c₀ * T + 1 + a' * W₀ + d * a' * W₀ := by
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ c₀) w404670
    have := mul_nonneg (by positivity : (0 : ℝ) ≤ a' + d * a') w971812
    linarith
  have w753549 : g ≤ w128421 := by rw [w917417]; omega
  have w278713 : w ≤ w128421 := by rw [w917417]; omega
  have w410805 : w466947 ≤ w128421 := by rw [w917417]; omega
  have w914168 : c₀ * T + 1 + a' * W₀ + d * a' * W₀ ≤ w128421 := hAa.trans (by exact_mod_cast w410805)
  have w703229 : W₀ ≤ w128421 := w972700.trans (by exact_mod_cast w278713)
  have hdb : d ≤ w128421 := by omega
  have w751357 : 1 ≤ (w128421 : ℝ) * r₀ := by
    have := mul_le_mul_of_nonneg_right (show (g : ℝ) ≤ w128421 by exact_mod_cast w753549) w937546.le
    linarith
  obtain ⟨Γ, hΓ, w945697⟩ := w720662 _ W₀ r₀ d w128421 w671926 w971812 w937546 w914168 w703229 hdb w751357
  have w031514 : ∑ j ∈ Finset.range d, Γ j ≤ d * (6 * w128421 ^ 3 + 2) ^ (d + 1) := by
    calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ _j ∈ Finset.range d, (6 * w128421 ^ 3 + 2) ^ (d + 1) :=
          Finset.sum_le_sum fun j hj => (w945697 j).trans
            (Nat.pow_le_pow_right (by omega) (by rw [Finset.mem_range] at hj; omega))
      _ = d * (6 * w128421 ^ 3 + 2) ^ (d + 1) := by simp
  obtain ⟨k₀, hk₀⟩ : ∃ x : ℕ, x = G (d + G g + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j) := ⟨_, rfl⟩
  have w145558 : w638915 d (G g) n k a a' κ E c₀ Γ k₀ := by rw [hk₀]; exact hc₀ Γ
  obtain ⟨k', hk'⟩ : ∃ x : ℕ, x = k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j +
      ∑ _q : β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ, G (g + 2) + ⌈K₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨ρ', w659815, w694965⟩ := wide d (v409706 α β (w803328 σ κ))
    (β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ) n (d + 1) k' hn (by omega)
  have w591935 : 0 < ρ' := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg _)
  have w553964 : g ≤ G^[0] g := le_rfl
  have ln : n ≤ G^[0] g := by show n ≤ g; omega
  have w265582 : k ≤ G^[0] g := by show k ≤ g; omega
  have ld : d ≤ G^[0] g := by show d ≤ g; omega
  have la : a ≤ G^[0] g := by show a ≤ g; omega
  have la' : a' ≤ G^[0] g := by show a' ≤ g; omega
  have w079753 : κ ≤ G^[0] g := by show κ ≤ g; omega
  have lE : E ≤ G^[0] g := by show E ≤ g; omega
  have lα : card α ≤ G^[0] g := by show card α ≤ g; omega
  have w977926 : card β ≤ G^[0] g := by show card β ≤ g; omega
  have w811440 : card σ ≤ G^[0] g := by show card σ ≤ g; omega
  have l1 : 1 ≤ G^[0] g := hg
  have w079641 : 2 ≤ G^[2] g := w387647 hG 2
  have w166225 : 3 ≤ G^[3] g := w387647 hG 3
  have w285968 : 4 ≤ G^[4] g := w387647 hG 4
  have w568345 : 6 ≤ G^[6] g := w387647 hG 6
  have w412565 : 8 ≤ G^[8] g := w387647 hG 8
  have w712745 : κ + 1 ≤ G^[1] g := w224220 hG w079753 l1
  have lm : card (w803328 σ κ) ≤ G^[2] g := (w735342 σ κ).trans (w418660 hG w712745 w811440)
  have w160015 : G g ≤ G^[1] g := v922809 hG w553964
  have w635617 : G (d + card (w803328 σ κ)) ≤ G^[4] g := v922809 hG (w224220 (l := 3) hG ld lm)
  have lw : w ≤ G^[5] g := by
    rw [hw]; exact w224220 hG (w224220 (l := 3) hG w079641 (w977486 (l := 1) hG w079753 w265582)) w635617
  have w091922 : w153357 ≤ G^[4] g := by
    rw [hpn]; exact w224220 hG (w977486 (l := 2) hG w160015 (w224220 (l := 1) hG w265582 l1)) (w977486 (l := 3) hG w079641 ld)
  have w492612 : d + 1 ≤ G^[1] g := w224220 hG ld l1
  have lt : t ≤ G^[7] g := by
    rw [ht]
    exact w224220 hG (w224220 (l := 6) hG (w224220 (l := 2) hG w265582 (w977486 (l := 1) hG la w265582))
      (w977486 (l := 5) hG (w224220 (l := 2) hG w492612 lE) w091922)) (w977486 (l := 6) hG w079641 lw)
  have w649134 : d + G g + n + k + a + a' + κ + E ≤ G^[8] g :=
    w224220 hG (w224220 (l := 7) hG (w224220 (l := 6) hG (w224220 (l := 5) hG (w224220 (l := 4) hG
      (w224220 (l := 3) hG (w224220 (l := 2) hG ld w160015) ln) w265582) la) la') w079753) lE
  have w608645 : c₀ ≤ G^[9] g := w563920.trans (v922809 hG w649134)
  have w402831 : w466947 ≤ G^[13] g := by
    rw [haN]
    exact w224220 hG (w224220 (l := 12) hG (w224220 (l := 11) hG (w977486 (l := 10) hG w608645 lt) l1)
      (w977486 (l := 6) hG la' lw)) (w977486 (l := 6) hG (w977486 (l := 1) hG ld la') lw)
  have w490170 : w128421 ≤ G^[15] g := by rw [w917417]; exact w224220 hG (w224220 (l := 14) hG w402831 lw) w553964
  have w274421 : ∑ j ∈ Finset.range d, Γ j ≤ G^[20] g := w031514.trans (w977486 hG ld (w418660 (l := 19) hG
    (w224220 (l := 18) hG (w977486 (l := 17) hG w568345 (w418660 (l := 16) hG w490170 w166225)) w079641) w492612))
  have w629093 : k₀ ≤ G^[22] g := by rw [hk₀]; exact v922809 hG (w224220 (l := 21) hG w649134 w274421)
  have w864910 : ⌈T⌉₊ ≤ G^[7] g := (Nat.ceil_le.2 w421401).trans lt
  have w309414 : card (w803328 σ κ) * card (w803328 σ κ) ≤ G^[3] g := w977486 hG lm lm
  have w275217 : card (β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ) =
      card β + (2 + card (w803328 σ κ) * card (w803328 σ κ)) := by
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_prod]
  have w454442 : card (β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ) ≤ G^[5] g := by
    rw [w275217]; exact w224220 hG w977926 (w224220 (l := 4) hG w079641 w309414)
  have w127291 : ∑ _q : β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ, G (g + 2) =
      card (β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ) * G (g + 2) := by
    simp [Finset.sum_const, Finset.card_univ]
  have w601451 : ∑ _q : β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ, G (g + 2) ≤ G^[6] g := by
    rw [w127291]; exact w977486 hG w454442 (v922809 (l := 4) hG (w224220 (l := 3) hG w553964 w079641))
  have w988597 : ⌈K₁⌉₊ ≤ G^[10] g := by
    refine (Nat.ceil_le.2 w532532).trans ?_
    rw [hK]
    exact w224220 hG w265582 (w977486 (l := 9) hG ld (w224220 (l := 8) hG (w224220 (l := 7) hG
      (w224220 (l := 6) hG (w977486 (l := 5) hG w079641 w091922) lw) (w977486 (l := 6) hG lm lw)) (w476541 (l := 3) hG lm)))
  have w426998 : k' ≤ G^[28] g := by
    rw [hk']
    exact w224220 hG (w224220 (l := 27) hG (w224220 (l := 26) hG (w224220 (l := 25) hG (w224220 (l := 24) hG
      (w224220 (l := 23) hG w629093 w265582) w079641) w864910) w274421) w601451) w988597
  have w788139 : card (v409706 α β (w803328 σ κ)) = card α + card β +
      (4 + (card (w803328 σ κ) + card (w803328 σ κ) * (card (w803328 σ κ) * 2))) := by
    simp only [v409706, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have w931653 : card (v409706 α β (w803328 σ κ)) ≤ G^[7] g := by
    rw [w788139]
    exact w224220 hG (w224220 (l := 1) hG lα w977926) (w224220 (l := 6) hG w285968 (w224220 (l := 5) hG lm
      (w977486 (l := 4) hG lm (w977486 (l := 3) hG lm w079641))))
  have w160503 : G (d + card (v409706 α β (w803328 σ κ)) +
      card (β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ) + n + (d + 1) + k') ≤ G^[30] g :=
    v922809 hG (w224220 (l := 29) hG (w224220 (l := 11) hG (w224220 (l := 10) hG (w224220 (l := 9) hG
      (w224220 (l := 8) hG ld w931653) w454442) ln) w492612) w426998)
  have w732275 : (1 : ℝ) ≤ G' g := by exact_mod_cast hg.trans (w417212 w513829 w553964)
  have w513308 : ((4 * g * (G (d + card (w803328 σ κ)) + 1) : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast w417212 w513829 (w977486 (l := 6) hG (w977486 (l := 5) hG w285968 w553964) (w224220 (l := 5) hG w635617 l1))
  have w846849 : ((8 * E * d ^ 2 + 1 : ℕ) : ℝ) ≤ G' g := by
    exact_mod_cast w417212 w513829 (w224220 (l := 11) hG (w977486 (l := 10) hG (w977486 (l := 9) hG w412565 lE)
      (w418660 (l := 3) hG ld w079641)) l1)
  have w169477 := w417212 w513829 (w977486 (l := 31) hG
    (w224220 (l := 7) hG w601451 l1) w160503)
  have w543247 : (0 : ℝ) ≤ G' g := by linarith
  have h₁ : (1 : ℝ) ≤ G' g * 1 := by linarith
  have h₂ : (1 : ℝ) ≤ G' g * (r₀ / (4 * (|C₀| + 1))) := by
    rw [w664268, hr₀, div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
    push_cast at w513308
    have := mul_le_mul_of_nonneg_left w822124 (by positivity : (0 : ℝ) ≤ 4 * g)
    linarith
  have h₃ : (1 : ℝ) ≤ G' g * (1 / (8 * E * d ^ 2 + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast w846849
  have h₄ : (1 : ℝ) ≤ G' g *
      (ρ' / (((∑ _q : β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ, G (g + 2) : ℕ) : ℝ) + 1)) := by
    generalize ∑ _q : β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ, G (g + 2) = S at w169477 ⊢
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    have h4 : ((S + 1 : ℝ)) * G (d + card (v409706 α β (w803328 σ κ)) +
        card (β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ) + n + (d + 1) + k') ≤ G' g := by
      exact_mod_cast w169477
    have := mul_le_mul_of_nonneg_right h4 w591935.le
    have := mul_le_mul_of_nonneg_left w659815 (by positivity : (0 : ℝ) ≤ S + 1)
    linarith
  obtain ⟨ρ, hρ⟩ : ∃ x : ℝ, x = min (min 1 (r₀ / (4 * (|C₀| + 1))))
      (min (1 / (8 * E * d ^ 2 + 1))
        (ρ' / (((∑ _q : β ⊕ Bool ⊕ w803328 σ κ × w803328 σ κ, G (g + 2) : ℕ) : ℝ) + 1))) := ⟨_, rfl⟩
  have w083854 : 0 < ρ := by
    rw [hρ]
    refine lt_min (lt_min one_pos (div_pos w937546 (by positivity))) (lt_min (by positivity) (div_pos w591935
      (by positivity)))
  refine ⟨ρ, ?_, ?_⟩
  · rw [hρ]
    exact w532774 w543247 (w532774 w543247 h₁ h₂) (w532774 w543247 h₃ h₄)
  have w857340 := w698973 w692435 hP γ α β σ den num e u n k d a a' κ E r₀ hn w937546 (G g) c₀ k₀ k' C₀ ρ' ρ
    (fun _ => G (g + 2)) Γ hN₀ w854262 w288573 w145558 (by subst w783065 w773064 hT hK₁; exact ⟨hΓ, hk'.ge⟩) w591935 w694965 w083854
    (hρ ▸ (min_le_left _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_left _ _).trans (min_le_right _ _))
    (hρ ▸ (min_le_right _ _).trans (min_le_left _ _)) (hρ ▸ (min_le_right _ _).trans (min_le_right _ _))
  intro F _ _ hd J γ' c z τ M hIP hγ' w619423 w225853
  obtain ⟨H, hH, hhom, w734129, w000881⟩ := w857340 F hd J γ' c z τ M hIP hγ' w619423 w225853
  have w632629 : 0 ≤ J := by
    have h1 := hIP.discr
    have h2 := (w692435 F).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h2.trans h1)) w083854.le).le
  exact ⟨H, hH, hhom, fun i => (w734129 i).trans (mul_le_mul_of_nonneg_right hr₀r w632629), w000881⟩

end w439130.v262029.w374723.v477383
