module
public import P.M99355
public import P.M46797
public import P.M95510
public import P.M76719
public import P.M70818
public import P.M05796
public import P.M83547
public import P.M73993
public import P.M19620
public import P.M37444
public import P.M25131
public import P.M49943
public import P.M44968
public import P.M00286
public import P.M08896
import P.M08107
import P.M17797
import P.M74183
import P.M25480
import P.M68071
import P.M94734
import P.M56445
import P.M09622
import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086.w808030

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem v753664.exit {w : w178017 L} {ω : v052466} {β : L ≃ₐ[ℚ] L} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : w263960 ω S n fun (_ : Nat.Primes) (_ : Unit) => a) {q : ℕ} [NeZero q]
    (hq : w.w323743 ω S n fun _ : Unit => q) {B e : ℝ} (hB : B ≤ G) (he₀ : 0 ≤ e) (he : e ≤ 1)
    (h : w.v753664 ω S n (fun (_ : Nat.Primes) (_ : Unit) => a) β (fun _ : Unit => q) B e) :
    Nonempty (w.w223076 ω β q n a (S ^ 3 + 1) (B + S ^ 30) (3 * (Real.sqrt (e + 1 / S) + 1 / S)) (v918804 S)
      (3 * (Real.sqrt (e + 1 / S) + 1 / S))) := by
  classical
  have hS : 100 ≤ S := hreg.1.1
  have w903318 : S ^ 50 ≤ G := hreg.1.2.1
  have hω : w.w231743 ω := hreg.2.1
  by_cases w640087 : ∃ X₀ : w131897 → w778835 w.D q, w369767 X₀
  swap
  · have w435720 : ∀ X₀ : w131897 → w778835 w.D q, ¬ w369767 X₀ := fun X₀ hX => w640087 ⟨X₀, hX⟩
    exact ⟨⟨fun _ => 0, fun _ E hE => absurd hE (w435720 E), fun X hX => absurd hX (w435720 X),
      fun X hX => absurd hX (w435720 X), fun X hX => absurd hX (w435720 X), fun X hX => absurd hX (w435720 X)⟩⟩
  obtain ⟨X₀, w640087⟩ := w640087
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : 0 < 1 / S := one_div_pos.2 hS0
  have w736210 : 0 ≤ G := le_trans (by positivity) w903318
  have hU₀ : w369767 fun o (_ : Unit) => X₀ o := w988446 w640087
  have hat := h (fun _ => X₀) hU₀
  have ht := w990789 w (β := β) (by linarith) hω ha hq (X := fun _ => X₀) hU₀
  obtain ⟨y, f, hy, hyz, w029106, w596599, hfd⟩ := hat.w800648 hreg ht (by linarith) (by linarith)
  set Z₀ : w131897 → Unit → 𝓞 L := fun o _ => w.w623945 β X₀ o with w901225
  set z := w831599 Z₀ y with hz
  have w716003 : v050344 Z₀ z := v155653.w348128 Z₀ y
  have w990265 : w704569 Z₀ X₀ := fun o o' ho => by
    funext u
    simp only [w901225, w178017.w623945, ho]
  have hfix : v050344 X₀ z := w716003.mono w990265
  have w441784 : dist y z ≤ 1 / S := hyz
  have hrc := w.w212095 z
  have w774790 : v050344 X₀ (w.v708981 z) := (w.w051416 z ∅ X₀).2 hfix
  have hP₀ : ∃ P ∈ ω.S, f P ≤ e + 1 / S := by
    by_contra w713276
    push_neg at w713276
    have hpos : ∃ P ∈ ω.S, 0 < ω.w P := by
      by_contra h0
      push_neg at h0
      have h1 : ∑ P ∈ ω.S, ω.w P ≤ 0 := Finset.sum_nonpos h0
      rw [ω.w654244] at h1
      norm_num at h1
    have hlt : ∑ P ∈ ω.S, ω.w P * (e + 1 / S) < ∑ P ∈ ω.S, ω.w P * f P := by
      apply Finset.sum_lt_sum
      · exact fun P hP => mul_le_mul_of_nonneg_left (w713276 P hP).le (ω.nonneg P)
      · obtain ⟨P, hP, hw⟩ := hpos
        exact ⟨P, hP, mul_lt_mul_of_pos_left (w713276 P hP) hw⟩
    rw [← Finset.sum_mul, ω.w654244, one_mul] at hlt
    linarith
  obtain ⟨P₀, w724075, w812197⟩ := hP₀
  have w604332 : P₀ ∈ w.w467740 := hω (Finset.mem_coe.2 w724075)
  obtain ⟨E₀, w636585⟩ := (ht.2.2 P₀ w724075).2.2.2
  have hd₀ := hfd P₀ w724075 E₀ w636585
  rw [w871910] at hd₀
  have w239835 := w808030.w379021 w.v886128 P₀ ((ha.1 P₀ w724075).1 ()) (w369767.v122109 w636585.1 ())
  have hpr : w225675 (w962033 z) ≤ e + 1 / S + 1 / S := by
    have h1 := w.small (w.w526876 P₀ w604332) z _ w239835
    have h2 : dist (w.w420401 (w.w526876 P₀ w604332) z) (w.w420401 (w.w526876 P₀ w604332) y) ≤ dist z y :=
      v166225.w586893 _ _ z y
    have h3 : dist (w.w420401 (w.w526876 P₀ w604332) y) (w.v886128.v439092 P₀ n a (E₀ ())) ≤ f P₀ := by
      rw [← w685423 w w604332]
      exact hd₀
    have h4 := dist_triangle (w.w420401 (w.w526876 P₀ w604332) z) (w.w420401 (w.w526876 P₀ w604332) y)
      (w.v886128.v439092 P₀ n a (E₀ ()))
    have h5 : dist z y ≤ 1 / S := by rw [dist_comm]; exact w441784
    linarith
  have w374205 : dist y (w.v708981 z) ≤ e + 1 / S + 1 / S + 1 / S := by
    have h1 : dist (w.v708981 z) z = w225675 (w962033 z) := hrc.2.2
    have h2 := dist_triangle y z (w.v708981 z)
    rw [dist_comm z (w.v708981 z)] at h2
    linarith
  set s := Real.sqrt (e + 1 / S) with hs
  have w162504 : 0 < e + 1 / S := by positivity
  have hs0 : 0 < s := Real.sqrt_pos.2 w162504
  have hss : s * s = e + 1 / S := Real.mul_self_sqrt w162504.le
  have w394366 : e ≤ s := by nlinarith [mul_nonneg he₀ (sub_nonneg.2 he)]
  have w062960 : ω.w953472 s fun P => f P ≤ s := by
    unfold v052466.w953472
    have h1 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * s ≤
        ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P :=
      Finset.sum_le_sum fun P hP => by
        have hP' := (Finset.mem_filter.1 hP).2
        exact mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hP')) (ω.nonneg P)
    have h2 : ∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P * f P ≤ ∑ P ∈ ω.S, ω.w P * f P :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
        mul_nonneg (ω.nonneg P) (w029106 P)
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ P ∈ ω.S.filter (fun P => ¬ f P ≤ s), ω.w P) * s ≤ s * s := by linarith
    exact le_of_mul_le_mul_right h3 hs0
  have w599502 : w.w851305 ω n a β X₀ (w.v708981 z) (3 * (s + 1 / S)) (v918804 S) (3 * (s + 1 / S)) := by
    refine v052466.w953472.mono ω w062960 (by linarith) fun P hP hfP E hE => ?_
    have hd := hfd P hP (fun _ => E) (w327160 hE)
    rw [w871910] at hd
    calc dist (w.v040221 P (w.v708981 z)) (w.v886128.v439092 P n a E)
        ≤ dist (w.v040221 P (w.v708981 z)) (w.v040221 P y) + dist (w.v040221 P y) (w.v886128.v439092 P n a E) := dist_triangle _ _ _
      _ ≤ dist (w.v708981 z) y + f P := add_le_add (w.w412318 P (w.v708981 z) y) hd
      _ ≤ 3 * (s + 1 / S) := by rw [dist_comm]; linarith
  have w000881 := w621449 w640087 w774790
  refine ⟨⟨w963006 X₀ (w.v708981 z), w000881.1, fun X hX => ?_, fun X hX => w000881.1.v062926 hX, fun X hX => ?_, fun X hX => ?_⟩⟩
  · obtain ⟨g, rfl⟩ := w369767.conj w640087 hX
    rw [w470654 w774790 g]
    have hN := (w.w212095 (g • z)).1
    rwa [w.w466020 g z] at hN
  · obtain ⟨g, rfl⟩ := w369767.conj w640087 hX
    rw [w470654 w774790 g]
    refine ⟨g • y, hy.v481252 g, ?_⟩
    rw [_root_.dist_smul]
    linarith
  · obtain ⟨g, rfl⟩ := w369767.conj w640087 hX
    rw [w470654 w774790 g]
    exact w954220 w hω (fun P hP => (ha.1 P hP).1 ()) w640087 w599502 g

theorem w223076.w557796 {w : w178017 L} {ω : v052466} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {n : ℕ}
    {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {ϱ : ℝ≥0} (w041845 : ∀ i μ, a i μ ≤ ϱ) {S R B e τ τ' ε : ℝ}
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) (hτ : τ ≤ τ') (hτ' : τ' ≤ 1 / 4)
    (w441161 : ∀ X : w131897 → w778835 w.D q, w369767 X → ∀ P ∈ ω.S, ∃ E : w131897 → ZMod ((P : ℕ) ^ n),
      w.w625872 P n τ E (w.w623945 β X))
    (h : Nonempty (w.w223076 ω β q n a R B e τ ε)) :
    Nonempty (w.w223076 ω β q n a R B (e + 4 * ϱ * w001460 (2 * τ') S) τ' ε) := by
  obtain ⟨ζ⟩ := h
  have w336326 : 0 ≤ 4 * (ϱ : ℝ) * w001460 (2 * τ') S := by
    unfold w001460
    positivity
  refine ⟨⟨ζ.Y, ζ.eqv, ζ.w252960, ζ.fix,
    fun X hX => w178017.v090508.mono w (ζ.approx X hX) le_rfl le_rfl (by linarith), fun X hX => ?_⟩⟩
  have hN := ζ.names X hX
  unfold w178017.w851305 at hN ⊢
  refine v052466.w953472.mono ω hN le_rfl ?_
  intro P hP hQ E' w745764
  obtain ⟨E, hE⟩ := w441161 X hX P hP
  have d1 := hQ E hE
  have hpr := w625872.w652197 hE w745764
  have hp0 : 0 ≤ τ := (w063112.w814336 _).trans hE.2
  have w463900 : 0 ≤ (n : ℝ) * Real.log P := by
    have : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (P.2.one_lt.le)
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg this)
  have d2 := w883580.w178017.w016761 w.v886128 P (a := fun _ : Unit => a) (fun _ => ha) (ϱ := (ϱ : ℝ))
    (fun _ m μ => by exact_mod_cast w041845 m μ) (w988446 hE.1) (w988446 w745764.1)
    (τ' := τ + τ') (by linarith) (by linarith) (fun _ => hpr)
  rw [w858370, w858370] at d2
  simp only [Fintype.card_unit, Nat.cast_one, mul_one] at d2
  have hk : w001460 (τ + τ') (n * Real.log P) ≤ w001460 (2 * τ') S := by
    unfold w001460
    apply Real.sqrt_le_sqrt
    have h1 : (τ + τ') ^ ((3 : ℝ) / 4) ≤ (2 * τ') ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h2 : (τ + τ') * (n * Real.log P) ≤ 2 * τ' * S :=
      mul_le_mul (by linarith) (hn P hP) w463900 (by linarith)
    linarith
  have w729198 : (0 : ℝ) ≤ ϱ := ϱ.2
  calc dist (w.v040221 P (ζ.Y X)) (w.v886128.v439092 P n a E')
      ≤ dist (w.v040221 P (ζ.Y X)) (w.v886128.v439092 P n a E) + dist (w.v886128.v439092 P n a E) (w.v886128.v439092 P n a E') :=
        dist_triangle _ _ _
    _ ≤ e + 4 * (ϱ : ℝ) * w001460 (2 * τ') S := by
        have : 4 * (ϱ : ℝ) * w001460 (τ + τ') (n * Real.log P) ≤ 4 * (ϱ : ℝ) * w001460 (2 * τ') S :=
          mul_le_mul_of_nonneg_left hk (by positivity)
        linarith

end w178017

end w883580.Field.v690086
