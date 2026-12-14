module

public import P.M51188
public import P.M26220
public import P.M61051
public import P.M77814
public import P.M58155
public import P.M92513
public import P.M13696
public import P.M88703
public import P.M30227
public import P.M06874
import P.M00188

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w561867

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def v815809 (e : w561867 Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.w342685 a Q)) : ZMod (e.w342685 a Q (e.up ())) :=
  X' (e.up ())

theorem w569893 (e : w561867 Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q) : v527728 (e.v815809 (Q := Q) a) := by
  exact w836660.w370506 (Q := e.w342685 a Q) (e.up ())

def w919783 (e : w561867 Unit Empty σ) {Q : σ → ℕ} (a : ℕ) (X' : Box (e.w342685 a Q)) : ZMod (Q (e.lo ())) :=
  ((e.w146183 a X' () : ℕ) : ZMod (Q (e.lo ())))

theorem w974005 (e : w561867 Unit Empty σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q) : v527728 (e.w919783 (Q := Q) a) := by
  exact w836660.w550591 e ha ()

set_option maxHeartbeats 800000 in
open Classical in
theorem w792770 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} (e : w561867 Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a Q α)] (ha : e.w077896 a Q), a ≤ 2 →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    Hn * sc.T ^ 4 * Q (e.lo ()) ≤ Q (e.up ()) → ∀ t : ℝ≥0, 1 ≤ t → ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R →
    ∀ {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q α) (st α)) {X Y : ℕ → ℝ → ℝ≥0}
      (w165267 : w.w514595 sc (e.w342685 a Q (e.up ())) X) (w757713 : w.w514595 sc (Q (e.lo ())) Y) (δ₀ : ℝ),
    sc.ω.w953472 (1 / 8) (fun P =>
      ∀ E₁ E₂ : w131897 → ZMod ((P : ℕ) ^ sc.n), w369767 (v908891 E₁ E₂) →
        (Function.Injective fun v => ((ν v : ℤ) : w637941 P)) → ((a : ℕ) : w637941 P) ≠ 0 →
        (∀ v, (((a : ℤ) * (wi - ν v) + 1 : ℤ) : w637941 P) ≠ 0) →
        ∀ z : OnePoint (w637941 P) → (w.A.res P).M.F,
          (∀ v, z (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) =
            t • (w.v439092 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
              w.v439092 P sc.n (st (e.lo ())) E₂)) →
          dist (((k : ℝ≥0) * t)⁻¹ • w926984 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) z
              ((((wi : ℤ) : w637941 P) + ((a : ℕ) : w637941 P)⁻¹ : w637941 P) : OnePoint (w637941 P)))
            (w.v439092 P sc.n X (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.v439092 P sc.n Y E₂) ≤ δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      w623087 (v663963 (e.ex a wi) (e.w142416 ha wi)
          (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 fun α => (J α).tow223076.tow889322)))
        (add (v663963 (e.v815809 a) (e.w569893 ha) w165267.tow223076.tow889322)
          (v663963 (e.w919783 a) (e.w974005 ha) w757713.tow223076.tow889322))
        (δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t) := by
  refine ⟨1000, ?_⟩
  intro w sc e Q _ a _ ha w158765 k ν hν w809222 w602379 Hn w198784 wi hw0 hwH hoff w700731 hQ t ht hΛ R hR st J w686601 sY w165267 w757713 δ₀
    hyp he X' hX'
  open w658928 in
  have hT : 100 ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w404670 : 0 < sc.T := by linarith
  have he0 : 0 < sc.e := sc.w126749
  have w038255 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have w217079 : 0 < t := lt_of_lt_of_le one_pos ht
  have w532320 : 0 < k := by omega
  have w350689 : 1 ≤ a := ha.1
  have w119855 : 1 ≤ Hn := le_trans (by exact_mod_cast (w198784 ⟨0, w532320⟩).1) (w198784 ⟨0, w532320⟩).2
  have w910656 : sc.T ^ 2 ≤ sc.T ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w441559 : sc.e ≤ (sc.T ^ 2)⁻¹ := he.trans (inv_anti₀ (by positivity) w910656)
  obtain ⟨w222472, -, -, w890737⟩ := v818318 hT w743664 w038255 hΛ
  set w248530 : w131897 → Box Q := fun o => e.ex a wi (X' o) with w901089
  have w221785 : w369767 w248530 := w723595 (e.w142416 ha wi) X' hX'
  obtain ⟨w241313, w800715, w069565, w873329⟩ := w909884 e ha w158765 hw0 w119855 hwH (T := sc.T) (by linarith) hQ hX'
  set z : Fin k → w889322 w (Box Q) := fun v =>
    v663963 (e.w381272 (ν v)) (e.w259327 (ν v)) (w889322.v361912 fun α => (J α).tow223076.tow889322) with w080598
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with w408637
  have w167635 : w318935 ν pt :=
    ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by simp [w408637]; ring⟩,
      fun v h => hoff v (by simp only [w408637] at h; linear_combination h)⟩
  set S₁ : ℝ := sc.G * sc.T ^ 2 with hS₁
  have w346408 : sc.T ^ 3 ≤ S₁ := by rw [hS₁, pow_succ']; nlinarith [pow_pos w404670 2]
  have w104535 : 100 ≤ S₁ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 3]
  have w930051 : sc.G ≤ S₁ := by rw [hS₁]; nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hT 2]
  set R₁ : ℝ := sc.G + sc.G + 1 / S₁ with hR₁
  set D₁ : ℝ := sc.G + sc.G + 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ with w731726
  set o : ℝ := sc.e + sc.e + 1 / S₁ with ho
  have w615373 : ∀ {w430436 w027923 : ℕ} [NeZero w430436] [NeZero w027923] {a' c' : ℕ → ℝ → ℝ≥0} (w611616 : w.w514595 sc w430436 a')
      (w269734 : w.w514595 sc w027923 c') {B : w131897 → ZMod w430436} {V : w131897 → ZMod w027923}, w369767 B → w369767 V →
      w.v090508 (w611616.Y B ⊞₂ w269734.Y V) R₁ D₁ o := by
    intro w430436 w027923 _ _ a' c' w611616 w269734 B V hB hV
    exact w275606 sc.ω w104535 w930051 w930051 w930051 w930051 (w222472.trans' (by rw [hS₁])) (w611616.approx _ hB) (w269734.approx _ hV)
  have w833458 : ∀ X : w131897 → Box Q, w369767 X → ∀ v, w.v090508 ((z v).Y X) R₁ D₁ o := by
    intro X hX v
    rw [w080598, w252854 e J (ν v) X]
    exact w615373 (J _) (J _) (w750216 (w723595 (e.w259327 (ν v)) X hX) _)
      (w750216 hX _)
  have w475902 : 0 < S₁ := by linarith
  have w488685 : 1 / S₁ ≤ (sc.T ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (by rw [hS₁]; exact le_mul_of_one_le_left (by positivity) (by linarith))
  have w997684 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by
    rw [one_div]; refine inv_anti₀ (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 2; norm_num at this ⊢; linarith
  have w296410 : 0 ≤ 1 / S₁ := by positivity
  have w116903 : 0 ≤ o := by rw [ho]; linarith
  have w144416 : o ≤ 3 * (sc.T ^ 2)⁻¹ := by rw [ho]; linarith
  have w122121 : o ≤ 1 := by linarith
  have w775914 : 1 ≤ R₁ := by rw [hR₁]; linarith
  have w840191 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have w831166 : 0 ≤ D₁ := by
    rw [w731726]; have : 0 ≤ 10 ^ 4 * (sc.G + sc.G + 1) * Real.log S₁ := mul_nonneg (by linarith) w840191
    linarith
  have w840934 : R₁ + o ≤ 2 * sc.G + 1 := by
    have h1 : sc.e ≤ 1 / 100 := sc.w174030.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT)
    rw [hR₁, ho]; linarith
  set R₀ : ℕ := ⌈(t : ℝ) * (R₁ + o) + 4⌉₊ with hR₀
  have w488907 : (t : ℝ) * (R₁ + o) + 4 ≤ R₀ := Nat.le_ceil _
  have w028032 : (R₀ : ℝ) ≤ t * (R₁ + o) + 5 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * (R₁ + o) + 4); linarith
  have w791282 : R₀ ≤ R := by
    apply Nat.ceil_le.2
    have : (t : ℝ) * (R₁ + o) ≤ t * (2 * sc.G + 1) := mul_le_mul_of_nonneg_left w840934 (by positivity)
    linarith
  have w041158 : ∀ v, w790130 (z v) ((R₀ : ℝ) / t) o := by
    intro v Z w512847
    obtain ⟨u, hu, hdu⟩ := w833458 Z w512847 v
    refine ⟨u, w032032.mono hu.range ?_, hdu⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < t)]
    have h1 : (0 : ℝ) ≤ t * o := mul_nonneg (by positivity) w116903
    linarith
  have w003223 := w046047 hν w167635 w532320 w217079 w791282 z w041158 w248530 w221785
  set u : ℝ := sc.T ^ (1 / 100 : ℝ) with hu
  have hu3 : 3 ≤ u := le_trans (by exact_mod_cast w809222) w602379
  have w850548 : u ^ (100 : ℕ) = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul w404670.le]; norm_num
  have w415606 : (100 : ℝ) ≤ u ^ (99 : ℕ) := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu3 99)
  have w000959 : 100 * u ≤ sc.T := by
    rw [← w850548, show (100 : ℕ) = 99 + 1 from rfl, pow_succ]
    have := mul_le_mul_of_nonneg_right w415606 (by linarith : (0 : ℝ) ≤ u); linarith
  have w752295 : (k : ℝ) ≤ sc.T := by linarith
  set w478572 : ℝ := 3 * Hn with w050718
  have w178992 : 1 ≤ w478572 := by rw [w050718]; linarith
  have w560250 : ∀ v, |(ν v : ℝ)| ≤ w478572 := fun v => by
    have h0 : (0 : ℝ) ≤ ν v := by exact_mod_cast (by linarith [(w198784 v).1] : (0 : ℤ) ≤ ν v)
    rw [abs_of_nonneg h0, w050718]; linarith [(w198784 v).2]
  have w317100 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have w417228 : Real.log w478572 ≤ sc.T := by
    rw [w050718, Real.log_mul (by norm_num) (by linarith)]; linarith
  have w492100 : (0 : ℝ) ≤ wi := by exact_mod_cast hw0
  have w440422 : (1 : ℝ) ≤ a := by exact_mod_cast w350689
  have w996628 : (a : ℝ) ≤ 2 := by exact_mod_cast w158765
  have w989458 : |(pt.1 : ℝ)| ≤ w478572 ∧ |(pt.2 : ℝ)| ≤ w478572 := by
    have w353309 : (0 : ℝ) ≤ a * wi := mul_nonneg (by linarith) w492100
    have w112422 : (a : ℝ) * wi ≤ 2 * Hn := (mul_le_mul_of_nonneg_right w996628 w492100).trans (by linarith)
    show |((((a : ℤ) * wi + 1 : ℤ)) : ℝ)| ≤ 3 * Hn ∧ |(((a : ℤ)) : ℝ)| ≤ 3 * Hn
    push_cast
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, w867987, hr1, w367731⟩ := w244561 (w := w) (sc := sc) (Γ := Box Q) w532320 w752295 hν w178992 w560250
    w417228 w167635 w989458 ht w775914 w831166 w116903 w122121 w488907 w028032 (v818318 hT w743664 w038255 hΛ).2.1 z w248530 w221785 (w833458 w248530 w221785)
  have hUp : w369767 fun o => e.v815809 a (X' o) := w723595 (e.w569893 ha) X' hX'
  have w285542 : w369767 fun o => e.w919783 a (X' o) := w723595 (e.w974005 ha) X' hX'
  set tgt := w165267.Y (fun o => e.v815809 a (X' o)) ⊞₂ w757713.Y (fun o => e.w919783 a (X' o)) with w007697
  have w355219 : w.v090508 tgt R₁ D₁ o := w615373 w165267 w757713 hUp w285542
  have w729526 : (fun o => e.w919783 a (X' o)) = fun o => w248530 o (e.lo ()) := funext fun o => w800715 o
  have hB : ∀ v, w369767 fun o => e.w381272 (ν v) (w248530 o) (e.up ()) := fun v =>
    w750216 (w723595 (e.w259327 (ν v)) w248530 w221785) _
  have w266014 : w369767 fun o => w248530 o (e.lo ()) := w750216 w221785 _
  have w975856 := sc.ω.w600634 Finset.univ (fun _ => 3 / sc.T) _ (fun v _ =>
    w563354 w441559 (J (e.up ())) (J (e.lo ())) (hB v) w266014)
  have w245137 := w563354 w441559 w165267 w757713 hUp w285542
  have w509288 := w029133 sc.ω hν w119855 w198784 w350689 w158765 hw0 hwH hoff
  have hτ : sc.τ ≤ (sc.T ^ 4)⁻¹ / 16 := by
    have w176982 : sc.e ≤ 1 / 2 := sc.w174030.trans (by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by linarith))
    have h1 : sc.e / sc.T ≤ 1 / (2 * sc.T) := by
      rw [div_le_div_iff₀ w404670 (by positivity)]; nlinarith only [w176982, w404670]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.w840497
      _ ≤ (1 / (2 * sc.T)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = (sc.T ^ 4)⁻¹ / 16 := by field_simp; ring
  have w216720 : 0 ≤ (sc.T ^ 4)⁻¹ := by positivity
  haveI : Nonempty (Fin k) := ⟨⟨0, w532320⟩⟩
  have w869096 := v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω
      (v052466.w953472.v873474 sc.ω w367731 hyp) w975856) w245137) w509288) le_rfl (Q' := fun P =>
      dist (w.A.w420401 P r) (w.A.w420401 P tgt) ≤ 15 / sc.T + o + 10 / t + δ₀) (by
    rintro P w572634 ⟨⟨⟨⟨hP1, hP2⟩, w169846⟩, w368823⟩, hinj, w745873, w389090⟩
    obtain ⟨E₁, E₂, hE, w371426, w463963⟩ := w113626 e J w221785 w572634
    have w308939 : w369767 E₂ := w949131 hE
    set y : Fin k → (w.A.res P).M.F := fun v =>
      w.v439092 P sc.n (st (e.up ())) (fun ω => E₁ ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) ⊞₂
        w.v439092 P sc.n (st (e.lo ())) E₂ with hy
    have hyv : ∀ v, dist (w.A.w420401 P ((z v).Y w248530)) (y v) ≤ 5 / sc.T := by
      intro v
      have w178908 := w252854 e J (ν v) w248530
      rw [show (z v).Y w248530 = _ from w178908]
      refine w169846 v (Finset.mem_univ _) _ E₂ ?_ w308939 ?_ (w463963.trans (by linarith))
      · have := w374796 hE (c₁ := 1) ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) isUnit_one
        simpa only [one_mul] using this
      · have h1 := w580511 (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := w136914 fun o => w248530 o (e.up ()))
          (V₂ := w136914 fun o => w248530 o (e.lo ())) (W := w136914 fun o => e.w381272 (ν v) (w248530 o) (e.up ())) 1 (ν v)
        have h3 : v780494 (fun o => w136914 (fun o => e.w381272 (ν v) (w248530 o) (e.up ())) o ≠
            1 * w136914 (fun o => w248530 o (e.up ())) o + ν v * w136914 (fun o => w248530 o (e.lo ())) o) ≤ (sc.T ^ 4)⁻¹ := by
          simp only [one_mul]
          exact w873329 (ν v) (by linarith [(w198784 v).1]) (w198784 v).2
        simp only [Int.cast_one, one_mul] at h1 h3
        linarith
    have w850081 : ∀ v, |(y v).v463997| ≤ 5 / sc.T := by
      intro v
      have h0 : (w.A.w420401 P ((z v).Y w248530)).v463997 = 0 := by
        rw [w836660.w276963]; exact (z v).mean w248530 w221785
      have := w560912.w869930 (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass)
        (w.A.w420401 P ((z v).Y w248530)) (y v)
      rw [h0, zero_sub, abs_neg] at this
      exact this.trans (hyv v)
    have w376249 : Function.Injective fun v : Fin k => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) :=
      fun v v' h => hinj (OnePoint.coe_injective h)
    set z' : OnePoint (w637941 P) → (w.A.res P).M.F := fun p =>
      t • y (Function.invFun (fun v : Fin k => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) p) with hz'
    have w332761 : ∀ v, z' (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P)) = t • y v := fun v =>
      congrArg (fun x => t • y x) (Function.leftInverse_invFun w376249 v)
    set s : w637941 P := ((wi : ℤ) : w637941 P) + ((a : ℕ) : w637941 P)⁻¹ with hs
    have w109850 : ∀ v, s ≠ ((ν v : ℤ) : w637941 P) := by
      intro v h
      apply w389090 v
      push_cast
      rw [← h, hs]
      field_simp
      ring
    have w195330 : s * (pt.2 : w637941 P) = (pt.1 : w637941 P) := by
      rw [w408637, hs]; push_cast; field_simp
    have hA := hP1 hinj s w109850 w195330 y z' w332761
    have hH := hP2 E₁ E₂ hE hinj w745873 w389090 z' w332761
    have hunit : IsUnit ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := by
      have hnd : ¬ (P : ℕ) ∣ a := fun hd => w745873 ((CharP.cast_eq_zero_iff (w637941 P) (P : ℕ) a).2 hd)
      have hcop : Nat.Coprime a ((P : ℕ) ^ sc.n) :=
        Nat.Coprime.pow_right sc.n ((Nat.Prime.coprime_iff_not_dvd P.2).2 hnd).symm
      rw [Int.cast_natCast]; exact (ZMod.isUnit_iff_coprime a _).2 hcop
    have w669738 : w369767 fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω := by
      have := w374796 hE (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) hunit
      convert this using 2 with ω
      push_cast; ring
    have w486081 : v780494 (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
        (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠
          w398963 _ (w136914 fun o => e.v815809 a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      have h1 := w580511 (M := (P : ℕ) ^ sc.n) (E₁ := E₁) (E₂ := E₂) (V₁ := w136914 fun o => w248530 o (e.up ()))
        (V₂ := w136914 fun o => w248530 o (e.lo ())) (W := w136914 fun o => e.v815809 a (X' o)) (a : ℤ) ((a : ℤ) * wi + 1)
      have h3 : v780494 (fun o => w136914 (fun o => e.v815809 a (X' o)) o ≠ (a : ℤ) * w136914 (fun o => w248530 o (e.up ())) o +
          ((a : ℤ) * wi + 1) * w136914 (fun o => w248530 o (e.lo ())) o) ≤ 2 * (sc.T ^ 4)⁻¹ := by
        refine le_of_eq_of_le ?_ w069565
        congr 1; funext o; congr 1; simp only [w136914, w561867.v815809]; ring
      have h2 : v780494 (fun o => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
          (E₁ o + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o) + E₂ o ≠ w398963 _ (w136914 fun o => e.v815809 a (X' o)) o) =
          v780494 (fun o => ((a : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₁ o +
            (((a : ℤ) * wi + 1 : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ o ≠ w398963 _ (w136914 fun o => e.v815809 a (X' o)) o) := by
        congr 1; funext o; congr 1; push_cast; ring
      rw [h2]; linarith
    have w445428 : v780494 (fun o => E₂ o ≠ w398963 _ (w136914 fun o => e.w919783 a (X' o)) o) ≤ 3 * (sc.T ^ 4)⁻¹ := by
      rw [w729526]; linarith
    have hT' := w368823 _ E₂ w669738 w308939 w486081 w445428
    have hsum : (∑ v, (dist (w.A.w420401 P ((z v).Y w248530)) (y v) + |(y v).v463997|)) / k ≤ 10 / sc.T := by
      have w037248 : (0 : ℝ) < k := by exact_mod_cast w532320
      rw [div_le_iff₀ w037248]
      calc (∑ v, (dist (w.A.w420401 P ((z v).Y w248530)) (y v) + |(y v).v463997|)) ≤ ∑ _v : Fin k, 10 / sc.T :=
            Finset.sum_le_sum fun v _ => (add_le_add (hyv v) (w850081 v)).trans_eq (by ring)
        _ = 10 / sc.T * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    calc dist (w.A.w420401 P r) (w.A.w420401 P tgt)
        ≤ dist (w.A.w420401 P r) (((k : ℝ≥0) * t)⁻¹ • w926984 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) z' (s : OnePoint (w637941 P))) +
            dist (((k : ℝ≥0) * t)⁻¹ • w926984 (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : w637941 P) : OnePoint (w637941 P))) z' (s : OnePoint (w637941 P)))
              (w.v439092 P sc.n w686601 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.v439092 P sc.n sY E₂) +
            dist (w.v439092 P sc.n w686601 (fun ω => ((a : ℕ) : ZMod ((P : ℕ) ^ sc.n)) *
                (E₁ ω + ((wi : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E₂ ω) + E₂ ω) ⊞₂ w.v439092 P sc.n sY E₂)
              (w.A.w420401 P tgt) := dist_triangle4 _ _ _ _
      _ ≤ (10 / sc.T + o + 10 / t) + δ₀ + 5 / sc.T := by
          rw [dist_comm _ (w.A.w420401 P tgt)]
          gcongr
          exact hA.trans (by linarith)
      _ = 15 / sc.T + o + 10 / t + δ₀ := by ring)
  have w437587 : 0 < sc.ω.Λ := by have w911673 := pow_pos w404670 6; linarith
  have w531659 : 1 / sc.T + 1 / 8 + ∑ _v : Fin k, 3 / sc.T + 3 / sc.T +
      ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h2 : (k : ℝ) * (3 / sc.T) ≤ 3 / 100 := by
      have w367410 : (k : ℝ) * 100 ≤ sc.T := by linarith only [w602379, w000959]
      rw [mul_div_assoc', div_le_div_iff₀ w404670 (by norm_num)]; linarith only [w367410]
    have w137266 : Real.log (6 * Hn) ≤ sc.T := by
      rw [Real.log_mul (by norm_num) (by linarith only [w119855])]
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6), w700731, w000959, hu3]
    have w599581 : 0 ≤ Real.log (6 * Hn) := Real.log_nonneg (by linarith only [w119855])
    have h3 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ sc.ω.Λ / 100 := by
      have w578897 : ((k : ℝ) + 1) ^ 2 ≤ (2 * sc.T) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith only [w602379, w000959, hT, hu3]) 2
      have w954857 : (4 : ℝ) ≤ sc.T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3; norm_num at this; linarith
      have w828013 : 4 * sc.T ^ 3 ≤ sc.T ^ 6 := by
        calc 4 * sc.T ^ 3 ≤ sc.T ^ 3 * sc.T ^ 3 := mul_le_mul_of_nonneg_right w954857 (by positivity)
          _ = sc.T ^ 6 := by ring
      calc ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) ≤ (2 * sc.T) ^ 2 * sc.T := by gcongr
        _ = 4 * sc.T ^ 3 := by ring
        _ ≤ sc.ω.Λ / 100 := w828013.trans w890737
    have h4 : ((k : ℝ) + 1) ^ 2 * Real.log (6 * Hn) / sc.ω.Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ w437587]; linarith only [h3]
    have h5 : 3 / sc.T ≤ 3 / 100 := by rw [div_le_div_iff₀ w404670 (by norm_num)]; linarith only [hT]
    calc _ ≤ (1 / 100 + 1 / 8 + 3 / 100 + 3 / 100 + 1 / 100 : ℝ) := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have w612204 : R₁ + o + 10 + 2 * (1 / sc.T) ≤ 3 * sc.G := by
    have : 1 / sc.T ≤ 1 / 100 := by rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    have h1 : 1 / S₁ ≤ 1 := by linarith only [w488685, w997684]
    have h2 : sc.e ≤ 1 := sc.w174030.trans (by linarith only [this])
    rw [hR₁, ho]; linarith only [this, h1, h2, hT, w743664]
  have hSt : R₁ + 2 * (1 / sc.T) ≤ 3 * sc.G := by linarith only [w612204, w116903]
  have hfin := w883580.w178017.w761885 (w := w) (x := r) (x' := tgt) (e := 0) ⟨r, w867987, (dist_self r).le⟩ w355219
    (one_div_pos.2 w404670) w612204 hSt
    (inv_pos.2 (mul_pos (mul_pos (by norm_num) (by linarith only [hT, w743664])) (pow_pos w404670 2)))
    sc.ω w869096 ((add_le_add w531659 (v818318 hT w743664 w038255 hΛ).2.2.1).trans_lt (by norm_num))
  have w748697 : sc.G ≠ 0 := by linarith only [hT, w743664]
  have w172530 : sc.T ≠ 0 := w404670.ne'
  have hsq : Real.sqrt (8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹) = 1 / sc.T := by
    rw [show 8 * (3 * sc.G) * (8 * (3 * sc.G) * sc.T ^ 2)⁻¹ = (1 / sc.T) ^ 2 by field_simp]
    exact Real.sqrt_sq (one_div_pos.2 w404670).le
  rw [hsq] at hfin
  have w740289 := w608361 hT
  have w295840 : 8 * o ≤ 6 / sc.T := by
    have h4 : (sc.T ^ 2)⁻¹ ≤ (4 * sc.T)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hT]) w404670.le)
    have w911673 : (24 : ℝ) * (4 * sc.T)⁻¹ = 6 / sc.T := by field_simp; ring
    linarith only [w144416, h4, w911673]
  have w201509 : 24 / (t : ℝ) ≤ 30 / t := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  show dist ((w482450 hν pt t R z).Y w248530) tgt ≤ _
  calc dist ((w482450 hν pt t R z).Y w248530) tgt
      ≤ dist ((w482450 hν pt t R z).Y w248530) ((w482450 hν pt t R₀ z).Y w248530) + dist ((w482450 hν pt t R₀ z).Y w248530) r +
          dist r tgt := dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 4 / t) + (o + 10 / t) + (15 / sc.T + o + 10 / t + δ₀ + 2 * (0 + o + 4 * (1 / sc.T)) + 1 / sc.T) := by
        rw [dist_comm, dist_comm _ r]
        gcongr
    _ ≤ δ₀ + sc.T ^ (-((1 / 3 : ℝ) ^ 5)) + 30 / t := by
        have : 24 / (t : ℝ) = 4 / t + 10 / t + 10 / t := by ring
        have h2 : 24 / sc.T + 8 * o ≤ 30 / sc.T := by
          have h7 : (24 : ℝ) / sc.T + 6 / sc.T = 30 / sc.T := by ring
          linarith only [w295840, h7]
        have h3 : 15 / sc.T + 8 * (1 / sc.T) + 1 / sc.T = 24 / sc.T := by ring
        linarith only [this, h2, h3, w740289, w201509]

end w920300.w502244.w561867
