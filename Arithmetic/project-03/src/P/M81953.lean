module
public import P.M64160
public import P.M90936
public import P.M72173
public import P.M24412
public import P.M90108
public import P.M95083
public import P.M43052
public import P.M95679
public import P.M44599
public import P.M99423
public import P.M14702
public import P.M14653
public import P.M60159
public import P.M65215

@[expose] public section

noncomputable section
namespace w387988.w898504
open Finset NumberField IsDedekindDomain w944816 w735119
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma w289081 {Ω γ : Type} (μ : w403676 Ω) (hμ : μ.w249543) (W : Ω → γ) : (μ.v003468 W).w249543 := by
  refine ⟨w677773.w245776 μ hμ W, ?_⟩
  have h := w099631.w647791 μ W hμ fun _ => True
  simp only [w403676.w987722, filter_true] at h
  rw [h]
  exact hμ.2

private lemma w097594 (q : HeightOneSpectrum (𝓞 K)) {k : ℤ} {x y : K}
    (h : x - y ∈ w775179 q k) : w055047 q k x = w055047 q k y := by
  ext z
  constructor
  · intro hz
    change z - y ∈ w775179 q k
    have := (w775179 q k).add_mem (show z - x ∈ w775179 q k from hz) h
    rwa [sub_add_sub_cancel] at this
  · intro hz
    change z - x ∈ w775179 q k
    have := (w775179 q k).sub_mem (show z - y ∈ w775179 q k from hz) h
    rwa [sub_sub_sub_cancel_right] at this

private lemma w095380 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : x ∈ w055047 q k x := by
  change x - x ∈ w775179 q k
  rw [sub_self]
  exact (w775179 q k).zero_mem

private def v918387 {X : Type} [Zero X] (s : Set X) : X := if h : s.Nonempty then h.some else 0

private lemma w668783 {X : Type} [Zero X] {s : Set X} (h : s.Nonempty) : v918387 s ∈ s := by
  simp only [v918387, h, ↓reduceDIte]
  exact h.some_mem

private def v338238 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (v : ℤ × Set K × Set K × Set K × Set K) : ℤ × Set K :=
  (v.1, w055047 q (lift Δ + v.1) ((v918387 v.2.2.1 - v918387 v.2.1) / (v918387 v.2.2.2.1 - v918387 v.2.2.2.2)))

private lemma w930811 {P : Finset (HeightOneSpectrum (𝓞 K))} {B C : Finset K} {σ : v750023 K}
    (w547986 : (0 : K) ∉ C) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    {x : (K × K × K) × (K × K × K)}
    (hx : x ∈ ((σ.v008408 B C).v003468 fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)).supp)
    (hG : x.1.1 - x.2.1 ∉ w775179 q (σ.n q + 1)) :
    v338238 q Δ (v538031 q m Δ x.1.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        w055047 q (σ.n q + lift Δ + v538031 q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        w055047 q (σ.n q + lift Δ) x.1.2.1, w055047 q (σ.n q + lift Δ) x.2.2.1) =
      (v538031 q m Δ x.1.2.2, w055047 q (lift Δ + v538031 q m Δ x.1.2.2) x.1.2.2) := by
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
  simp only [w403676.v003468, v750023.v008408, w403676.v656763, mem_filter, mem_product, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, hsum, hres⟩ := hx
  simp only at hG ⊢
  have hc0 : c ≠ 0 := fun h => w547986 (h ▸ hc)
  have w222448 : a - a' ∈ w775179 q (σ.n q) := (w861951 q σ.n a a' hq).1 (congrFun hres q)
  have ht : a' - a ≠ 0 := by
    intro h
    apply hG
    rw [sub_eq_zero.1 h, sub_self]
    exact (w775179 q _).zero_mem
  have hn : v121985 q (a' - a) = σ.n q := by
    rw [w628587]
    rcases w222448 with h | h
    · exact absurd (by rw [h]; exact (w775179 q _).zero_mem) hG
    · by_contra w713276
      exact hG (Or.inr (by omega))
  have hlift : 1 ≤ lift Δ := by unfold lift w364845; omega
  have he := w048757 q m hΔ c
  set e := v538031 q m Δ c
  set k := σ.n q + lift Δ
  have hY := w668783 ⟨b, w095380 q k b⟩
  have hY' := w668783 ⟨b', w095380 q k b'⟩
  have hX := w668783 ⟨a * c, w095380 q (k + e) (a * c)⟩
  have hX' := w668783 ⟨a' * c, w095380 q (k + e) (a' * c)⟩
  have ht₀ : (v918387 (w055047 q k b) - v918387 (w055047 q k b')) - (a' - a) ∈ w775179 q (σ.n q + lift Δ) := by
    have h1 : (v918387 (w055047 q k b) - v918387 (w055047 q k b')) - (a' - a) =
        (v918387 (w055047 q k b) - b) - (v918387 (w055047 q k b') - b') + ((a + b) - (a' + b')) := by ring
    rw [h1, hsum, sub_self, add_zero]
    exact (w775179 q k).sub_mem hY hY'
  have w407711 : (v918387 (w055047 q (k + e) (a' * c)) - v918387 (w055047 q (k + e) (a * c))) - (a' - a) * c ∈
      w775179 q (σ.n q + lift Δ + e) := by
    have h1 : (v918387 (w055047 q (k + e) (a' * c)) - v918387 (w055047 q (k + e) (a * c))) - (a' - a) * c =
        (v918387 (w055047 q (k + e) (a' * c)) - a' * c) - (v918387 (w055047 q (k + e) (a * c)) - a * c) := by ring
    rw [h1]
    exact (w775179 q (k + e)).sub_mem hX' hX
  have hmem := w636703 q ht hn hlift hc0 he ht₀ w407711
  simp only [v338238, Prod.mk.injEq, true_and]
  refine w097594 q ?_
  have := (w775179 q (lift Δ + e)).neg_mem hmem
  rwa [neg_sub] at this

private theorem w682624 (hE : w003576) (hC' : w346242) {ε κ w241775 w506343 : ℝ} (hκ : 0 < κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : v750023 K} (hB : B.Nonempty)
    (hC : C.Nonempty) (w547986 : (0 : K) ∉ C) (hst : σ.w587621 P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    (h1 : κ < ((σ.v008408 B C).v003468 fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)).w987722
      fun p => p.1.1 - p.2.1 ∉ w775179 q (σ.n q + 1))
    (hy : (σ.v008408 B C).w974530 (fun ω => w055047 q (σ.n q + lift Δ) ω.2.1) (fun ω => v711957 P σ.n ω.2.1) ≤ w241775)
    (hξ : (σ.v008408 B C).w974530
      (fun ω => (v538031 q m Δ ω.2.2, w055047 q (σ.n q + lift Δ + v538031 q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ w506343) :
    (κ / 8 * Real.exp (-8 * (2 * w241775 + 2 * w506343) / κ)) ^ 2 ≤ σ.w062294 B C q Δ R₀ := by
  have hμ := w677773.w586212 hst.1.2.1 hB hC
  have hν := w289081 (σ.v008408 B C) hμ fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)
  have w370334 := w264029.w640760 hB hC hst q (σ.n q + 1) h1
  have h5 := w213837.w336523 hE hB hC hst m hy hξ
  obtain ⟨τ, hτ⟩ := hC' _ _ _ (fun x => x.1.1 - x.2.1 ∉ w775179 q (σ.n q + 1) ∧ R₀ ≤ σ.w949345 C x.1.1 x.1.2.2) _ _ hν
    (by positivity : (0 : ℝ) < κ / 4) h5 w370334
  have w465785 : κ / 4 / 2 * Real.exp (-2 * (2 * w241775 + 2 * w506343) / (κ / 4)) =
      κ / 8 * Real.exp (-8 * (2 * w241775 + 2 * w506343) / κ) := by
    congr 1
    · ring
    · congr 1; field_simp; ring
  rw [w465785] at hτ
  have w911673 : κ / 8 * Real.exp (-8 * (2 * w241775 + 2 * w506343) / κ) ≤ (σ.v008408 B C).w987722 fun ω =>
      (v538031 q m Δ ω.2.2, w055047 q (lift Δ + v538031 q m Δ ω.2.2) ω.2.2) =
        v338238 q Δ (τ (Quotient.mk σ.F (ω.1, ω.2.2), v711957 P σ.n ω.2.1)) ∧ R₀ ≤ σ.w949345 C ω.1 ω.2.2 := by
    rw [← w099631.w647791 (σ.v008408 B C) (fun ω => (ω.1 + ω.2.1, v711957 P σ.n ω.1)) hμ]
    refine hτ.trans (w677773.w000654 _ hν.1 fun x hx hx' => ?_)
    obtain ⟨⟨w688451, hrx⟩, hT⟩ := hx'
    refine ⟨?_, hrx⟩
    rw [← hT]
    exact (w930811 w547986 hq hΔ m hx w688451).symm
  obtain ⟨b₀, -, hb⟩ := w674781.w420156 σ.A' B C hB fun a b c =>
    (v538031 q m Δ c, w055047 q (lift Δ + v538031 q m Δ c) c) =
      v338238 q Δ (τ (Quotient.mk σ.F (a, c), v711957 P σ.n b)) ∧ R₀ ≤ σ.w949345 C a c
  exact w677773.w545477 hB hC w547986 hst.1 q hΔ m R₀
    (fun f => v338238 q Δ (τ (f, v711957 P σ.n b₀))) (by positivity) (w911673.trans hb)

end w387988.w898504

namespace w387988.w898504.w363232
open Finset NumberField IsDedekindDomain
open scoped Classical

theorem w773187 (t : ℕ) (ht : (1 : ℝ) ≤ t) :
    0 ≤ w193132.w072161 t ∧ w193132.w072161 t ≤ 7 * t := by
  unfold w193132.w072161
  have h1 : 0 ≤ Real.log (2 + 3 * (t : ℝ)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 3 * (t : ℝ)) ≤ 2 + 3 * t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  constructor <;> linarith

theorem w401676 (t : ℕ) (ε : ℝ) (w003393 : 1 ≤ ε * t) :
    1 / (4 * t) * Real.exp (-(84 * (t : ℝ) ^ 3)) ≤ w184609.w044663 ε (1 / t) t := by
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have ht : (1 : ℝ) ≤ t := by
    have w147913 : t ≠ 0 := by
      rintro rfl
      norm_num at w003393
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr w147913)
  have hinv : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  obtain ⟨w262360, w566668⟩ := w773187 t ht
  have w102878 : w184609.w072161 t = w193132.w072161 t := rfl
  have hbc : w184609.w709888 ε t ≤ 21 * (t : ℝ) ^ 2 := by
    unfold w184609.w709888
    rw [w102878]
    have h1 : 2 * w193132.w072161 t / ε ≤ 2 * w193132.w072161 t * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have h2 : w193132.w072161 t * t ≤ 7 * t * t := mul_le_mul_of_nonneg_right w566668 w846707
    nlinarith
  unfold w184609.w044663
  have e : -4 * w184609.w709888 ε t / (1 / (t : ℝ)) = -(4 * t * w184609.w709888 ε t) := by
    field_simp
  have e2 : 1 / (4 * (t : ℝ)) = 1 / t / 4 := by ring
  rw [e, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 4 * t)
  nlinarith

theorem w483111 (t : ℕ) (ε κ : ℝ) (w003393 : 1 ≤ ε * t) (w411376 : 1 ≤ κ * t) :
    1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) ≤
      (κ / 8 * Real.exp (-8 * (2 * (2 * Real.log 2 / (ε * w184609.w044663 ε (1 / t) t)) + 2 *
          (w193132.w072161 t +
        (w193132.w072161 t + 2 * Real.log 2 / (ε * w184609.w044663 ε
            (1 / t) t)) / ε)) / κ)) ^ 2 := by
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have w147913 : t ≠ 0 := by
    rintro rfl
    norm_num at w003393
  have w652632 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr w147913
  have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr w652632
  have w060154 : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  have w478363 : 1 / κ ≤ t := by rw [div_le_iff₀ hκ]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (84 * (t : ℝ) ^ 3) := ⟨_, rfl⟩
  have w400209 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hs := w401676 t ε w003393
  have w162720 : Real.exp (-(84 * (t : ℝ) ^ 3)) = 1 / E := by rw [hE, Real.exp_neg, one_div]
  rw [w162720] at hs
  set sF := w184609.w044663 ε (1 / t) t with hsF
  set L := w193132.w072161 t with hL
  obtain ⟨w262360, w566668⟩ := w773187 t ht
  have hs0 : 0 < 1 / (4 * t) * (1 / E) := by positivity
  have w492318 : 0 < sF := lt_of_lt_of_le hs0 hs
  have w667311 := Real.log_two_gt_d9
  have w437485 := Real.log_two_lt_d9
  set w241775 := 2 * Real.log 2 / (ε * sF) with w958467
  have w400862 : 0 ≤ w241775 := div_nonneg (by linarith) (by positivity)
  have w091223 : w241775 ≤ 8 * (t : ℝ) ^ 2 * E := by
    have hden : 1 / (4 * (t : ℝ) ^ 2 * E) ≤ ε * sF := by
      have h1 : 1 / (t : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (4 * (t : ℝ) ^ 2 * E) = 1 / t * (1 / (4 * t) * (1 / E)) := by field_simp
        _ ≤ ε * sF := mul_le_mul h1 hs hs0.le hε.le
    have w313712 : 1 ≤ 4 * (t : ℝ) ^ 2 * E * (ε * sF) := by
      rw [div_le_iff₀ (by positivity)] at hden
      linarith
    rw [w958467, div_le_iff₀ (by positivity)]
    nlinarith
  have w198148 : (L + w241775) / ε ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := by
    calc (L + w241775) / ε = (L + w241775) * (1 / ε) := by ring
      _ ≤ (L + w241775) * t := mul_le_mul_of_nonneg_left    w060154 (by linarith)
      _ ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := mul_le_mul_of_nonneg_right (by linarith) w846707
  have w140129 : 0 ≤ (L + w241775) / ε := div_nonneg (by linarith) hε.le
  have w342257 : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht (by norm_num)
  have w000344 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  have w404545 : (t : ℝ) ≤ (t : ℝ) ^ 4 := le_self_pow₀ ht (by norm_num)
  have w427030 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) w400209
  have hA2 : (t : ℝ) ^ 2 * E ≤ (t : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right w000344 (by linarith)
  set X := 2 * w241775 + 2 * (L + (L + w241775) / ε) with hX
  have w966046 : 0 ≤ X := by rw [hX]; linarith
  have w948457 : X ≤ 60 * (t : ℝ) ^ 3 * E := by
    have h1 : (7 * t + 8 * (t : ℝ) ^ 2 * E) * t = 7 * (t : ℝ) ^ 2 + 8 * ((t : ℝ) ^ 3 * E) := by ring
    rw [hX]
    nlinarith
  have w238992 : E ≤ (2 : ℝ) ^ (122 * t ^ 3) := by
    have e : (2 : ℝ) ^ (122 * t ^ 3) = Real.exp (((122 * t ^ 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hE, e, Real.exp_le_exp]
    push_cast
    have : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    nlinarith
  have w083233 : 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ (200 * t ^ 3) := by
    have h4 : t ^ 4 ≤ 2 ^ (4 * t) := by
      rw [pow_mul', ]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    have h31 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ w652632
    calc 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ 11 * 2 ^ (4 * t) * 2 ^ (122 * t ^ 3) := by
          gcongr
          norm_num
      _ = 2 ^ (11 + 4 * t + 122 * t ^ 3) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (200 * t ^ 3) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have w688553 : (2048 : ℝ) * (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by exact_mod_cast w083233
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by positivity
  have key : 16 * (t : ℝ) + 16 * t * X ≤ (2 : ℝ) ^ (200 * t ^ 3) * Real.log 2 := by
    have hX' : 16 * (t : ℝ) * X ≤ 16 * t * (60 * (t : ℝ) ^ 3 * E) := mul_le_mul_of_nonneg_left w948457 (by positivity)
    have hT : (t : ℝ) ≤ (t : ℝ) ^ 4 * E := w404545.trans (le_mul_of_one_le_right (by positivity) w400209)
    have hB : (t : ℝ) ^ 4 * E ≤ (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) := mul_le_mul_of_nonneg_left w238992 (by positivity)
    have e : 16 * (t : ℝ) * (60 * (t : ℝ) ^ 3 * E) = 960 * ((t : ℝ) ^ 4 * E) := by ring
    nlinarith
  have hy : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ κ / 8 * Real.exp (-8 * X / κ) := by
    have h1 : 1 / (8 * (t : ℝ)) ≤ κ / 8 := by
      have : 1 / (t : ℝ) ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (8 * (t : ℝ)) = 1 / t / 8 := by ring
        _ ≤ κ / 8 := by gcongr
    have h2 : -(8 * t * X) ≤ -8 * X / κ := by
      have : 8 * X * (1 / κ) ≤ 8 * X * t := mul_le_mul_of_nonneg_left w478363 (by linarith)
      have e : -8 * X / κ = -(8 * X * (1 / κ)) := by ring
      rw [e]
      linarith
    have h3 : Real.exp (-(8 * (t : ℝ))) ≤ 1 / (8 * t) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp (8 * (t : ℝ))
      linarith
    calc Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ Real.exp (-(8 * (t : ℝ)) + -(8 * t * X)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(8 * (t : ℝ))) * Real.exp (-(8 * t * X)) := Real.exp_add _ _
      _ ≤ κ / 8 * Real.exp (-8 * X / κ) :=
          mul_le_mul (h3.trans h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  have e1 : (1 : ℝ) / 2 ^ 2 ^ (200 * t ^ 3) = Real.exp (-(((2 ^ (200 * t ^ 3) : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have e2 : ((2 ^ (200 * t ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ (200 * t ^ 3) := by push_cast; ring
  have w694113 : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2)) =
      Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, w694113]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hy 2

theorem w604219 : w951215 := by
  intro t ε κ w003393 w411376 hA R₀ K _ _ P A B C σ hB hC w547986 hst q hq Δ m w890153
  have hE : w003576 := w112242
  have hC' : w346242 := w678465 w112242
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have w147913 : t ≠ 0 := by
    rintro rfl
    norm_num at w003393
  have hK₁ : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero w147913
  have hκ₁ : (0 : ℝ) < 1 / t := by positivity
  set w241775 := 2 * Real.log 2 / (ε * w184609.w044663 ε (1 / t) t) with w958467
  set w506343 := w193132.w072161 t + (w193132.w072161 t + w241775) / ε with w198148
  have w681560 : q ∈ P := (mem_filter.1 hq).1
  have h1 := w730416.w743238.w148377 hA hB hC hst w681560
  obtain ⟨x₀, hx₀⟩ := w184609.w576552 hE hC' hε hκ₁ hK₁ hB hC w547986 hst w681560 w890153
  have hpos : 0 < w184609.w044663 ε (1 / t) t := by
    unfold w184609.w044663; positivity
  have hy := w169325.w897213 hE hε hpos hB hC hst w681560 w890153.1 x₀ hx₀
  have hξ := w193132.w076774 hE hε hK₁ hB hC w547986 hst w681560 w890153 hy
  exact (w483111 t ε κ w003393 w411376).trans (w682624 hE hC' hκ hB hC w547986 hst w681560 w890153.1 m h1 hy hξ)


end w387988.w898504.w363232
