module

public import P.M07945
import P.M88703
import P.M67128
import P.M96174
import P.M07097
import P.M61577
import P.M11882
import P.M89781
import P.M52114
import P.M00188
import P.M81629
import P.M26432

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v359527.w514321

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.v477383 w920300.v173046

variable {w : w883580.w178017}

private theorem w669433 {L : Type} [w694147 L] {x : w560912 L} {R : ℝ} (h : w032032 x R) : x.v804745 R :=
  ⟨fun _ ha => top_unique (h.1 ▸ x.anti ha), h.2⟩

private theorem w600793 {L : Type} [w694147 L] {x : w560912 L} {R : ℝ} (h : x.v804745 R) : w032032 x R :=
  ⟨h.low _ le_rfl, h.high⟩

private theorem w805149 {z : w.A.M.F} {R R' : ℕ} (h : w904492.w327685 z R) (hR : R ≤ R') :
    w904492.w327685 z R' := by
  have hR' : (R : ℝ) ≤ R' := by exact_mod_cast hR
  refine ⟨h.1, top_unique (h.2.1 ▸ z.anti (by linarith)), bot_unique (h.2.2 ▸ z.anti (by linarith))⟩

private theorem w637316 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : w032032 u (R / t)) : (t • u).v804745 (R : ℝ≥0) := by
  have w846707 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  have hc : (t • u).v311397 (R : ℝ≥0) = t • u := by
    apply w560912.ext
    funext a
    rw [w560912.w664324, w560912.w927538 (ne_of_gt ht)]
    split_ifs with c1 c2
    · symm
      apply top_unique
      rw [← h1]
      apply u.anti
      push_cast at c1
      rw [div_le_iff₀ w846707, neg_mul, div_mul_cancel₀ _ w846707.ne']
      linarith
    · rfl
    · symm
      apply h2
      push_cast at c2
      exact div_lt_div_of_pos_right (by linarith) w846707
  have := w560912.w750666 (t • u) (R : ℝ≥0)
  rwa [hc] at this


private theorem w783533 (a : ℤ) : v232916 (w004295 a) ≤ 1 + a.natAbs := by
  unfold v232916
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [w004295]

private theorem w280201 {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (y : Fin k → w.A.M.F) (N : ℕ) (hy : ∀ v, w904492.w327685 (y v) N) (hf : ∀ v, w.A.w152852 (y v)) :
    w.A.w152852 ((w480057 hν y N hy).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) ∧
    w.d.D ((w480057 hν y N hy).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
      ((k : ℝ) * N) ^ 2 * ht pt + 2000 * ((k : ℝ) * N) ^ 2 *
        Real.log (2 * (Finset.univ.sup fun v => v232916 (w004295 (ν v)) : ℕ) * ((k : ℝ) * N)) := by
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 w167635.1
  have w281843 : ∀ v, w004295 (ν v) 0 0 * pt.1 + w004295 (ν v) 0 1 * pt.2 ≠ 0 := fun v => by
    have := w167635.2 v
    simp only [w004295, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    intro h
    apply this
    linarith
  let E : v746865.w494126 w.A k := w883580.w952030 (fun v => w004295 (ν v)) (fun v => w734484 (ν v))
    (w318072 hν) y N hy hf (Finset.univ.sup fun v => v232916 (w004295 (ν v)))
    (fun v => Finset.le_sup (f := fun v => v232916 (w004295 (ν v))) (Finset.mem_univ v))
  have hoff : E.w932892 (v385319 pt) := w883580.w192740 (fun v => w734484 (ν v)) (w318072 hν) hp w281843 y N hy
  have hE : w480057 hν y N hy = E.tov999155 := rfl
  have w181890 : (E.w492462 : ℝ) = k * N :=
    w883580.w101984 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y N hy
  have key := w.w727006.w688688 E pt hp hoff
  have hq : ((pt.1 : ℚ), (pt.2 : ℚ)) = v385319 pt := rfl
  rw [hE, hq, w904492.v999155.w775319 E.tov999155 hoff]
  refine ⟨v746865.w893040 E.tov999155 hf (v385319 pt), ?_⟩
  rw [w181890] at key
  exact key

private theorem w907836 {z r u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {G D e o : ℝ}
    (hr : IsRat w.d r G D) (w505982 : dist r z ≤ e) (hu : w032032 u (R / t)) (w769121 : dist u z ≤ o) :
    ∃ y, w.A.w152852 y ∧ w904492.w327685 y (2 * R + 1) ∧ w.d.D y ≤ t * D ∧
      dist (w904492.w381057 R (t • z)) y ≤ 3 + 3 * (t * e) + 2 * (t * o) := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have hs := w883580.IsRat.w687812 hr t
  have hc := IsRat.v311397 w.w727006 hs (R : ℝ≥0)
  set c := (t • r).v311397 (R : ℝ≥0) with w839225
  set m := |c.v463997| with w358442
  have hcR : w032032 c R := by simpa using w600793 (w560912.w750666 (t • r) (R : ℝ≥0))
  have w944736 : m ≤ R := (w032032.w847700 hcR hm).2
  have hW : c.w219048.v804745 ((R : ℝ≥0) + m) := w669433 hc.range
  obtain ⟨y, hfy, w331628, w215061, hdy⟩ := w357961.w075803.w700974.w665973 w.d hc.fin hW 1
  rw [one_smul] at hdy
  have hce : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ + 1 ≤ 2 * R + 1 := by
    have : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ ≤ 2 * R := by
      apply Nat.ceil_le.2
      push_cast
      linarith
    omega
  have hzr : dist (t • z) (t • r) ≤ t * e := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left w505982 t.2
  have hzu : dist (t • z) (t • u) ≤ t * o := by
    rw [w357961.w903466.v039638, dist_comm]
    exact mul_le_mul_of_nonneg_left w769121 t.2
  have a1 : dist (w904492.w381057 R (t • z)) ((t • z).v311397 (R : ℝ≥0)) ≤ 1 := by
    have h1 := w560912.w756577 (δ := 1) (θ := 0) one_pos ((t • z).v311397 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    rw [dist_comm]
    exact h1
  have a2 : dist ((t • z).v311397 (R : ℝ≥0)) c ≤ t * e := by
    have h := (w560912.w743507 (R : ℝ≥0)).dist_le_mul (t • z) (t • r)
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hzr
  have w592256 : (t • r).v463997 = 0 := hs.mean
  have a3 : dist c c.w219048 ≤ 2 * (t * e + t * o) := by
    rw [w357961.w075803.w352097.w979750 hm]
    have h1 := w560912.w869930 hm c (t • r)
    rw [w592256, sub_zero] at h1
    have h2 := w560912.w813828 (x := t • r) (w637316 ht hu)
    have h3 : dist (t • r) (t • u) ≤ t * e + t * o := by
      calc dist (t • r) (t • u) ≤ dist (t • r) (t • z) + dist (t • z) (t • u) := dist_triangle _ _ _
        _ ≤ t * e + t * o := by rw [dist_comm (t • r)]; linarith
    rw [dist_comm] at h1
    linarith
  have w560602 : dist c.w219048 y ≤ 2 := by rw [dist_comm]; exact hdy
  refine ⟨y, hfy, w805149 w331628 hce, ?_, ?_⟩
  · calc w.d.D y ≤ (1 : ℝ≥0) * w.d.D c.w219048 := w215061
      _ ≤ t * D := by simpa using hc.ht
  · have := dist_triangle4 (w904492.w381057 R (t • z)) ((t • z).v311397 (R : ℝ≥0)) c y
    have := dist_triangle c c.w219048 y
    linarith

private theorem w568453 {k t G a N Hn h S D : ℝ} (w578897 : 1 ≤ k) (hka : k ≤ a) (haG : a ≤ G)
    (hG : 216010 ≤ G) (w038255 : 1 ≤ t) (w595136 : 0 ≤ N) (hN : N ≤ 3 * G ^ 4) (w081190 : 0 ≤ Hn) (w691000 : Hn ≤ 2 * G)
    (w767044 : 0 ≤ h) (hh : h ≤ a) (hS : S ≤ k * t * G ^ 20)
    (hD : D ≤ S + (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N))) :
    3 * ((k * t)⁻¹ * D) ≤ G ^ 30 := by
  have w417284 : 1 ≤ G := by linarith
  have w736210 : 0 ≤ G := by linarith
  have w532320 : 0 ≤ k := by linarith
  have w240220 : 1 ≤ k * t := by nlinarith
  have w435752 : 0 < k * t := by linarith
  have w009056 : k ≤ G := hka.trans haG
  have w739744 : h ≤ G := hh.trans haG
  have w015423 : 0 ≤ k * N := mul_nonneg w532320 w595136
  have w844260 : k * N ≤ 3 * G ^ 5 := by
    calc k * N ≤ G * (3 * G ^ 4) := mul_le_mul w009056 hN w595136 w736210
      _ = 3 * G ^ 5 := by ring
  have w294975 : (k * N) ^ 2 ≤ 9 * G ^ 10 := by
    calc (k * N) ^ 2 ≤ (3 * G ^ 5) ^ 2 := pow_le_pow_left₀ w015423 w844260 2
      _ = 9 * G ^ 10 := by ring
  have hP1 : (k * N) ^ 2 * h ≤ 9 * G ^ 11 := by
    calc (k * N) ^ 2 * h ≤ (9 * G ^ 10) * G := mul_le_mul w294975 w739744 w767044 (by positivity)
      _ = 9 * G ^ 11 := by ring
  have hP2 : 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 216000 * G ^ 16 := by
    have e1 : 2 * Hn * (k * N) ≤ 2 * (2 * G) * (3 * G ^ 5) :=
      mul_le_mul (by linarith) w844260 w015423 (by positivity)
    calc 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 2000 * (9 * G ^ 10) * (2 * (2 * G) * (3 * G ^ 5)) := by
          gcongr
      _ = 216000 * G ^ 16 := by ring
  have w060343 : G ^ 11 ≤ G ^ 16 := pow_le_pow_right₀ w417284 (by norm_num)
  have w667348 : 216009 * G ^ 16 ≤ G ^ 20 := by
    have : G ^ 20 = G ^ 4 * G ^ 16 := by ring
    have h4 : 216009 ≤ G ^ 4 := le_trans (by linarith) (le_self_pow₀ w417284 (by norm_num : 4 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have w410772 : 6 * G ^ 20 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 10 * G ^ 20 := by ring
    have w754179 : 6 ≤ G ^ 10 := le_trans (by linarith) (le_self_pow₀ w417284 (by norm_num : 10 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right w754179 (by positivity)
  set P := (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) with w799076
  have hP0 : 0 ≤ P := by positivity
  have w704251 : P ≤ 216009 * G ^ 16 := by linarith
  have w348618 : D ≤ k * t * G ^ 20 + P := by linarith
  have w248363 : (k * t)⁻¹ * P ≤ P := by
    rw [inv_mul_le_iff₀ w435752]
    nlinarith
  have hfin : (k * t)⁻¹ * D ≤ 2 * G ^ 20 := by
    calc (k * t)⁻¹ * D ≤ (k * t)⁻¹ * (k * t * G ^ 20 + P) :=
          mul_le_mul_of_nonneg_left w348618 (inv_nonneg.2 w435752.le)
      _ = G ^ 20 + (k * t)⁻¹ * P := by field_simp
      _ ≤ 2 * G ^ 20 := by linarith
  linarith


theorem w577562 {sc : w816080} (w890153 : w648824.w841544 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (w602379 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (w167635 : w318935 ν pt) (w240261 : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (w449538 : (t : ℝ) ≤ sc.G) (R : ℕ) (w889387 : (R : ℝ) ≤ sc.G ^ 4)
    (z : Fin k → w889322 w Γ) {o : ℝ} (ho : ∀ v, w790130 (z v) (R / t) o)
    (hz : ∀ v, v477383.v542217 (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) :
    v477383.v542217 (w889322.smul 3 (w482450 hν pt t R z)) (sc.G ^ 4) (sc.G ^ 30) (3 * (3 * o + 20 / sc.T)) := by
  classical
  intro X hX
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  obtain ⟨w798747, -, -⟩ := w890153
  have w857782 : (216010 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (216010 : ℝ) ≤ 10 ^ 6)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 6 ≤ 5000))) w798747
  clear w798747
  have w532320 : 0 < k := by omega
  have w942730 : (0 : ℝ) < k := by exact_mod_cast w532320
  have w733085 : (0 : ℝ) < (t : ℝ) := by linarith
  have w846707 : (0 : ℝ≥0) < t := by exact_mod_cast w733085
  choose r hr w505982 using fun v => hz v X hX
  choose u hu w769121 using fun v => ho v X hX
  have w116903 : 0 ≤ o := le_trans dist_nonneg (w769121 ⟨0, w532320⟩)
  choose y hfy w331628 w215061 hdy using fun v => w907836 w846707 (hr v) (w505982 v) (hu v) (w769121 v)
  obtain ⟨w674138, w184031⟩ := w280201 hν w167635 y (2 * R + 1) w331628 hfy
  have w190203 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    obtain ⟨hg, -⟩ := w167635
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D', hD'⟩ : ∃ D', D' = w480057 hν y (2 * R + 1) w331628 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = w143472 hν t R z X := ⟨_, rfl⟩
  rw [← hD'] at w674138 w184031
  have w410011 : w904492.w327685 (D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) D'.w492462 := w904492.v999155.w093978 D' w190203
  have w181890 : (D'.w492462 : ℝ) = k * ((2 * R + 1 : ℕ) : ℝ) := by
    rw [hD']
    exact w883580.w101984 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y _ w331628
  have w203289 := IsRat.w219048 w.w727006 w674138 (w883580.w165265 w410011)
  have w392273 := w883580.IsRat.w687812 w203289 (((k : ℝ≥0) * t)⁻¹)
  have w896231 := w883580.IsRat.w687812 w392273 3
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hcoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  have w435752 : (0 : ℝ) < k * t := mul_pos w942730 w733085
  have hG : (216010 : ℝ) ≤ sc.G := by linarith
  have w394784 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨_, w896231.mono ?_ ?_, ?_⟩
  · rw [hcoe, h3]
    have w850081 : |(D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).v463997| ≤ D'.w492462 :=
      (w032032.w847700 (w883580.w165265 w410011) hm).2
    have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    calc 3 * (((k : ℝ) * t)⁻¹ * ((D'.w492462 : ℝ) + |(D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).v463997|))
        ≤ 3 * (((k : ℝ) * t)⁻¹ * (2 * (k * (2 * R + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 w435752.le)
          rw [w181890] at w850081 ⊢
          push_cast at w850081 ⊢
          linarith
      _ = 6 * (2 * R + 1) / t := by field_simp; ring
      _ ≤ sc.G ^ 4 := by
          rw [div_le_iff₀ w733085]
          have : sc.G ^ 4 * 18 ≤ sc.G ^ 4 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · rw [hcoe, h3]
    set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with ha
    have w404379 : a ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have haG : a ≤ sc.G := by linarith
    have hsup : ((Finset.univ.sup fun v => v232916 (w004295 (ν v)) : ℕ) : ℝ) ≤ 2 * sc.G := by
      obtain ⟨v, -, w573381⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
        ⟨⟨0, w532320⟩, Finset.mem_univ _⟩ fun v => v232916 (w004295 (ν v))
      rw [w573381]
      have h1 : ((v232916 (w004295 (ν v)) : ℕ) : ℝ) ≤ ((1 + (ν v).natAbs : ℕ) : ℝ) := by
        exact_mod_cast w783533 (ν v)
      have h2 : (((ν v).natAbs : ℕ) : ℝ) = |(ν v : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast at h1
      rw [h2] at h1
      have := w240261.1 v
      linarith
    have w721156 : 0 ≤ ht pt := by unfold ht; exact Real.log_natCast_nonneg _
    have w772175 : ht pt ≤ a := by
      unfold ht
      refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
      have h1 : (((pt.1).natAbs : ℕ) : ℝ) = |(pt.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (((pt.2).natAbs : ℕ) : ℝ) = |(pt.2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [Nat.cast_max, h1, h2]
      exact max_le w240261.2.1 w240261.2.2
    have hS : ∑ v, w.d.D (y v) ≤ k * t * sc.G ^ 20 := by
      calc ∑ v, w.d.D (y v) ≤ ∑ _v : Fin k, (t : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => w215061 v
        _ = k * t * sc.G ^ 20 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN : (((2 * R + 1 : ℕ) : ℕ) : ℝ) ≤ 3 * sc.G ^ 4 := by push_cast; linarith
    have w463900 : Real.log (2 * ((Finset.univ.sup fun v => v232916 (w004295 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) ≤ 2 * ((Finset.univ.sup fun v => v232916 (w004295 (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := Real.log_le_self (by positivity)
    have w750152 : w.d.D (D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 * ht pt + 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 *
        (2 * ((Finset.univ.sup fun v => v232916 (w004295 (ν v)) : ℕ) : ℝ) * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) := by
      refine w184031.trans ?_
      have : 0 ≤ 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      nlinarith
    exact w568453 (by exact_mod_cast (by omega : 1 ≤ k)) w602379 haG hG (by linarith) (Nat.cast_nonneg _) hN
      (Nat.cast_nonneg _) hsup w721156 w772175 hS w750152
  · have hY : (w889322.smul 3 (w482450 hν pt t R z)).Y X =
        (3 : ℝ≥0) • (((k : ℝ≥0) * t)⁻¹ • (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))).w219048) := by
      rw [hD]; rfl
    have hgg : D'.g = D.g := by rw [hD', hD]; rfl
    have w737349 : ∀ v, D'.z v = y v := fun v => by rw [hD']; rfl
    have w201816 : ∀ v, D.z v = w904492.w381057 R (t • (z v).Y X) := fun v => by rw [hD]; rfl
    have w110546 := w904492.w477901 D' D hgg _ w190203
    have w469865 : ∑ v, dist (D'.z v) (D.z v) ≤ k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
      calc _ ≤ ∑ _v : Fin k, (3 + 3 * ((t : ℝ) * (1 / sc.T)) + 2 * ((t : ℝ) * o)) :=
            Finset.sum_le_sum fun v _ => by rw [w737349, w201816, dist_comm]; exact hdy v
        _ = k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have w999239 := w560912.w473092 hm (D'.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
    rw [hY, w357961.w903466.v039638, w357961.w903466.v039638, hcoe, h3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)
    have w404670 : (0 : ℝ) < sc.T := by linarith
    have e1 : ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) = 3 / t + 3 / sc.T + 2 * o := by
      field_simp
    have e2 : (3 : ℝ) / t ≤ 3 / sc.T := div_le_div_of_nonneg_left (by norm_num) w404670 htT
    have w694113 : (0 : ℝ) ≤ 1 / sc.T := by positivity
    calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) :=
          mul_le_mul_of_nonneg_left (w999239.trans (w110546.trans w469865)) (inv_nonneg.2 w435752.le)
      _ ≤ 3 * o + 20 / sc.T := by
          rw [e1]
          have : (3 : ℝ) / sc.T + 3 / sc.T ≤ 20 / sc.T := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) w404670.le
          linarith


end w920300.v359527.w514321
