import P.M21367
import P.M95065
import P.M69458
import P.M35350
import P.M69347
import P.M89165
import P.M81211

open scoped BigOperators
open Classical
noncomputable section
namespace w439130.Flat.One
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain
open w439130.w000119 w439130.w000119.v692232
open w357961.w080701 (w702044)

namespace w274618
variable {F : Type} [Field F] [NumberField F]

def w441683 (r o δ : ℕ) : Prop := 0 < o ∧ ((r ^ 2 ≤ o ∧ r * δ ≤ o) ∨ (o < r ^ 2 ∧ δ ≤ 1))

def w135656 (r o : ℕ) : ℕ := if o < r ^ 2 then o else r

def w140923 (r o : ℕ) : ℕ := if o < r ^ 2 then 1 else o / r

def w309884 (r : ℕ) (hr : 1 ≤ r) (j : Fin 3) (o : ℕ) : v943885 r :=
  (j, some ⟨min (w135656 r o - 1) (r ^ 2 - 1), by have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr; omega⟩)

theorem w512885 (r : ℕ) (hr : 2 ≤ r) (j : Fin 3) {o : ℕ} (ho : 0 < o) : (w309884 r (by omega) j o).e = w135656 r o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  simp only [w309884, v943885.e, Option.elim, w135656]
  split_ifs with h <;> omega

theorem w590682 {r o δ : ℕ} (hr : 2 ≤ r) (h : w441683 r o δ) :
    0 < w140923 r o ∧ δ ≤ w140923 r o ∧ w135656 r o * w140923 r o ≤ o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  obtain ⟨h0, h⟩ := h
  simp only [w140923, w135656]
  split_ifs with ho
  · refine ⟨one_pos, ?_, by omega⟩
    rcases h with h | h
    · omega
    · exact h.2
  · rcases h with h | h
    · refine ⟨Nat.div_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [h.2]),
        Nat.mul_div_le o r⟩
    · omega

theorem w005148 {x : F} {t : ℕ} (hsize : (v455516 t : ℝ) * w399445 (order t) F ≤ w351061.ht x)
    (w560937 : 40 ≤ w399445 (order t) F) : 8 * w399445 (order t) F ≤ w351061.ht x := by
  have : (8 : ℝ) ≤ v455516 t := by
    have : 8 ≤ v455516 t := by
      simp only [v455516, w484530, w265872]; nlinarith [Nat.zero_le (order t)]
    exact_mod_cast this
  nlinarith

theorem w756529 {x : F} {t : ℕ} (hsize : (v455516 t : ℝ) * w399445 (order t) F ≤ w351061.ht x)
    (w560937 : 40 ≤ w399445 (order t) F) : 4 * (w484530 t : ℝ) ≤ w351061.ht x + w399445 (order t) F := by
  have : (w484530 t : ℝ) ≤ v455516 t := by
    have : w484530 t ≤ v455516 t := by
      have hm1 : 1 ≤ w484530 t := by unfold w484530 w265872; omega
      have h2 : 1 ≤ w484530 t ^ 2 + order t := by nlinarith
      simp only [v455516]
      calc w484530 t = w484530 t * 1 := (mul_one _).symm
        _ ≤ w484530 t * (w484530 t ^ 2 + order t) := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ w484530 t := Nat.cast_nonneg _
  nlinarith

theorem w995019 {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (w578199 : ∀ k : Fin 2, w158898 2 (m + 1) k = (fun _ : Fin 2 ⊕ ι => m + 1) (Sum.inl k)) (h : MvPolynomial (Fin 2) (w702044 p)) :
    rename (w357961.w560388.w846893.w270500.w405203 Sum.inl w578199) (w199037 p (w158898 2 (m + 1)) (w702044 p) h) =
      w199037 p (fun _ : Fin 2 ⊕ ι => m + 1) (w702044 p) (rename Sum.inl h) := by
  have key : (rename (w357961.w560388.w846893.w270500.w405203 Sum.inl w578199)).comp (w199037 p (w158898 2 (m + 1)) (w702044 p)) =
      (w199037 p (fun _ : Fin 2 ⊕ ι => m + 1) (w702044 p)).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w199037, w199037, aeval_X, aeval_X, map_pow,
      ← w357961.w560388.w846893.w270500.w023259 (p := p) (K := w702044 p) (dep := fun _ : Fin 2 ⊕ ι => m + 1)
        (w103486 := w158898 2 (m + 1)) (φ := Sum.inl) w578199 y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key h

theorem w783478 (x : 𝓞 F) (n : ℕ) : w168457 (x ^ n) ≤ n * w168457 x := by
  induction n with
  | zero => simp [w168457, house_eq_sup']
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [(w042895.w732037 F (x ^ n) x).1]

theorem v232594 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v121985 v (x * y) = v121985 v x + v121985 v y := by
  unfold v121985
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem v976526 (v : HeightOneSpectrum (𝓞 F)) : v121985 v (1 : 𝓞 F) = 0 := by
  unfold v121985; rw [Ideal.span_singleton_one]
  have w247376 : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit w247376 (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem v182947 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : v121985 v (x ^ n) = n * v121985 v x := by
  induction n with
  | zero => simp [v976526]
  | succ n ih => rw [pow_succ, v232594 v (pow_ne_zero _ hx) hx, ih]; ring

theorem w308325 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ v121985 v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem w315742 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

theorem w573565 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : Real.log (v (x : F)) ≤ w168457 x :=
  (Real.log_le_iff_le_exp (w315742 hx v)).2 (w439130.w906888.w042895.v999155.w334696.w863370 v x)

theorem w009076 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ v296260 v := by
  have w573381 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 w573381)

theorem w643381 : 2 ≤ w640820 F := by
  unfold w640820
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp (w904142 F)
  have w469865 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

theorem v780876 {w491099 w733006 lv θ R G w230289 : ℝ} (w978985 : 0 < w491099) (w153357 : 0 < w733006) (hR : 0 < R) (hG : 0 ≤ G) (w050874 : 0 ≤ w230289)
    (h1 : R * Real.log w491099 ≤ (R - 1) * θ + Real.log lv) (h2 : (R + 1) * θ - 2 * R ≤ Real.log w733006) (n k : ℕ)
    (hn : (n : ℝ) = G) (hk : (k : ℝ) = w230289) :
    w491099 ^ n * Real.exp (G * (θ - Real.log lv) / R - 2 * R * w230289 + w230289 * (R + 1) * θ) ≤ w733006 ^ k * Real.exp (G * θ) := by
  have w593734 : G * Real.log w491099 ≤ G * (((R - 1) * θ + Real.log lv) / R) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (by linarith)) hG
  have w362322 : G * (((R - 1) * θ + Real.log lv) / R) + G * (θ - Real.log lv) / R = G * θ := by
    field_simp; ring
  have w058641 : w230289 * ((R + 1) * θ - 2 * R) ≤ w230289 * Real.log w733006 := mul_le_mul_of_nonneg_left h2 w050874
  have e1 : w491099 ^ n = Real.exp (n * Real.log w491099) := by rw [Real.exp_nat_mul, Real.exp_log w978985]
  have e2 : w733006 ^ k = Real.exp (k * Real.log w733006) := by rw [Real.exp_nat_mul, Real.exp_log w153357]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, hn, hk]
  exact Real.exp_le_exp.2 (by linarith)

theorem w479518 {t : ℕ} (hCE : w154991) (w336452 : w316428 3 (w697493 3) (w671148 3) (w634447 3))
    (c : v748001 F (order t) (v838020 t) (w667447 (w484530 t)) (v943885 (w484530 t)) (v943885 (w484530 t)) Unit)
    (hρ : c.ρ = v943885.v748800) (hw : c.w = v668546 (w484530 t))
    (hΛ : ∀ f, c.Λ f = X (.inr (f, 2)) ^ w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)))
    (w605702 : ∀ f, c.lam f = w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) * f.v668546 2)
    (hμ : ∀ f, c.μ f = fun _ => X (.inr (f, 0)) ^ f.w464261 (w697493 3) (v563674 t) (w671148 3 (v563674 t)))
    (w952903 : ∀ f, c.mu f = fun _ => f.w464261 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) * f.v668546 0)
    (w379113 : ∀ f, c.use f = Finset.univ) (hE : c.E = v258190 (w697493 3) (v563674 t) (w671148 3 (v563674 t))) :
    ∀ (p : ℕ) [Fact p.Prime], v838020 t < p →
      ∃ (h : MvPolynomial (Fin 2) (w702044 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ v838020 t ∧
        w199037 p (fun _ : w667447 (w484530 t) => order t) (w702044 p) (rename .inl h) ∈
          Submodule.span (w702044 p) {P | c.w779492 p P} * w271546 p _ (w702044 p) 1 (v838020 t) := by
  intro p _ hp
  have hr1 : 1 ≤ (w484530 t) := by unfold w484530 w265872; omega
  obtain ⟨hn1, -, hn3, w520164, w748074⟩ := w522807.w849280 t
  have hcd : w634447 3 (v563674 t) ≤ v838020 t := Nat.le_add_left _ _
  have hsq := w522807.w237948 t
  have w688879 : (w484530 t) ^ 2 < p := by omega
  have w493947 : w634447 3 (v563674 t) < p := by omega
  have w634891 : ((v258190 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) : ℕ) : ℝ) ≤ v838020 t := by
    exact_mod_cast hn3.trans (w522807.w395192 t)
  have hk : 4 * ((w484530 t) ^ 2 + 2) * w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) + 1 ≤ v838020 t := by
    generalize w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) = C at w520164 w748074 ⊢
    generalize w484530 t ^ 2 = w678882 at hn1 w748074 ⊢
    generalize v838020 t = k at w748074 ⊢
    nlinarith
  have hinj : Function.Injective (fun v : Fin 3 => ((v485831 v : v608917 p)).coeff 0) := by
    have hp3 : 3 ≤ p := by omega
    have hc : ∀ z : ℤ, ((z : v608917 p)).coeff 0 = (z : w702044 p) := fun z =>
      map_intCast (WittVector.constantCoeff (p := p) (R := w702044 p)) z
    have h2 : (2 : w702044 p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : w702044 p) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff (w702044 p) p] at h'
      have := Nat.le_of_dvd two_pos h'; omega
    intro i j hij
    simp only [hc] at hij
    fin_cases i <;> fin_cases j <;> simp [v485831] at hij ⊢ <;>
      first | (apply h2; linear_combination hij) | (apply h2; linear_combination -hij)
  obtain ⟨h, δ, w767044, hhom, hδ, hmem⟩ := w336452 (v563674 t) p (w702044 p) (fun j => (v485831 j : v608917 p)) ((w484530 t) ^ 2) hinj w688879 w493947
  refine ⟨h, δ, w767044, hhom, hδ.trans hcd, ?_⟩
  have w578199 : ∀ k : Fin 2, w158898 2 ((w671148 3 (v563674 t)) + 1) k = (fun _ : w667447 (w484530 t) => (w671148 3 (v563674 t)) + 1) (Sum.inl k) := fun _ => rfl
  have w290478 : ev (w702044 p) (w158898 2 ((w671148 3 (v563674 t)) + 1)) (fun i => w317477 p (fun _ : w667447 (w484530 t) => (w671148 3 (v563674 t)) + 1) (w702044 p) (.inl i)) =
      rename (w357961.w560388.w846893.w270500.w405203 Sum.inl w578199) :=
    w357961.w560388.w846893.w270500.w195429 (p := p) (K := w702044 p) (dep := fun _ : w667447 (w484530 t) => (w671148 3 (v563674 t)) + 1)
      (w103486 := w158898 2 ((w671148 3 (v563674 t)) + 1)) (φ := Sum.inl) w578199
  have ho : order t = w671148 3 (v563674 t) + 1 := rfl
  have w640775 : w199037 p (fun _ : w667447 (w484530 t) => order t) (w702044 p) (rename .inl h) =
      rename (w357961.w560388.w846893.w270500.w405203 Sum.inl w578199) (w199037 p (w158898 2 ((w671148 3 (v563674 t)) + 1)) (w702044 p) h) :=
    (w995019 (ι := v943885 (w484530 t) × Fin 3) p (w671148 3 (v563674 t)) w578199 h).symm
  rw [w640775]
  refine Submodule.span_induction (p := fun x _ => rename (w357961.w560388.w846893.w270500.w405203 Sum.inl w578199) x ∈ _)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span ?_) ?_
    · have hP1 : P ∈ w271546 p (w158898 2 ((w671148 3 (v563674 t)) + 1)) (w702044 p) 1 (2 * ((w355979 (w671148 3 (v563674 t)) : ℝ) * ((v563674 t) + (w697493 3)))) := (Submodule.mem_inf.1 hP).1
      refine ⟨?_, fun f => ?_⟩
      · refine w357961.w560388.w846893.w270500.w682818 (p := p) (K := w702044 p)
          (dep := fun _ : w667447 (w484530 t) => (w671148 3 (v563674 t)) + 1) (w103486 := w158898 2 ((w671148 3 (v563674 t)) + 1)) (φ := Sum.inl) (ω := 1) w578199 fun a ha => ?_
        have h1 := hP1 ha
        have h2 : (2 * ((w355979 (w671148 3 (v563674 t)) : ℝ) * ((v563674 t : ℝ) + (w697493 3 : ℝ)))) =
            ((v258190 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) : ℕ) : ℝ) := by
          push_cast [v258190]; ring
        exact h1.trans (h2.le.trans w634891)
      · have := hCE p (w484530 t) (w697493 3) (v563674 t) (w671148 3 (v563674 t)) (v838020 t) f P hr1 hk hP
        rw [w290478] at this
        rw [hρ, hw, hΛ, w605702, hμ, w952903, w379113, hE]
        exact this
    · refine w357961.w560388.w846893.w270500.w682818 (p := p) (K := w702044 p)
          (dep := fun _ : w667447 (w484530 t) => (w671148 3 (v563674 t)) + 1) (w103486 := w158898 2 ((w671148 3 (v563674 t)) + 1)) (φ := Sum.inl) (ω := 1) w578199 fun a ha => ?_
      have h1 := hA ha
      have h2 : (δ : ℝ) ≤ v838020 t := by exact_mod_cast hδ.trans hcd
      exact h1.trans h2
  · simp only [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

end w274618

theorem w516704 : w274618 := by
  intro hFE w694619 w674138 w926984 w538962 hCE w336452 F _ _ x t hx0 hx1 hsize w062432
  set r := w484530 t with w125413
  set l := v563674 t with w109504
  set m := w671148 3 (v563674 t) with w206037
  set s := w697493 3 with w333378
  set C := w839360 s l m with w328731
  have w367731 : 2 ≤ r := by simp only [w125413, w484530, w265872]; omega
  obtain ⟨Δ, w647932, w344744, w103094, w560937⟩ := hFE F (order t) (by simp [order])
  set ν := w399445 (order t) F with w494031
  have w376869 : 8 * ν ≤ w351061.ht x := w274618.w005148 hsize w560937
  obtain ⟨a, b, hB, hN⟩ := w694619 F x Δ ν hx0 hx1 w647932 w103094 w376869
  set θ := w351061.ht x + ν with w394272
  have w554280 : 4 * (r : ℝ) ≤ θ := w274618.w756529 hsize w560937
  obtain ⟨S0, j, j', w417284, w688451, w623868, w849314⟩ := w538962 F x Δ θ a b hB
  set o : HeightOneSpectrum (𝓞 F) → ℕ := fun v => v121985 v (v532100 (j v) a b) with w832495
  set S := S0.filter (fun v => w274618.w441683 r (o v) (v121985 v Δ)) with w457018
  set cls : HeightOneSpectrum (𝓞 F) → v943885 r := fun v => w274618.w309884 r (by omega) (j v) (o v) with w709671
  set y : HeightOneSpectrum (𝓞 F) → ℕ := fun v => w274618.w140923 r (o v) with w964859
  have w144120 : ∀ f : v943885 r, ∃ w589363 : Fin 3 → 𝓞 F, w813601 f Δ θ a b w589363 ∧
      (∀ v ∈ S, cls v = f → v121985 v (w589363 0) = y v ∧ v121985 v (w589363 2) = v121985 v Δ) ∧
      (f.2 = none → ∀ v : InfinitePlace F, r * Real.log (v (w589363 0)) ≤ (r - 1) * θ +
        Real.log (v ((v532100 f.1 a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (w589363 2))) := by
    intro f
    obtain ⟨w271445, i⟩ := f
    cases i with
    | none =>
      obtain ⟨w589363, hF, w573381⟩ := w926984 F x Δ θ a b r w271445 w367731 w554280 hB
      exact ⟨w589363, hF, fun v _ hc => absurd (congrArg Prod.snd hc) (by simp [cls, w274618.w309884]), fun _ => w573381⟩
    | some i =>
      obtain ⟨w589363, hF, w573381⟩ := w674138 F x Δ θ a b r (w271445, some i) (S.filter (fun v => cls v = (w271445, some i))) y hB rfl
        (fun v w573381 => by
          obtain ⟨w651042, hc⟩ := Finset.mem_filter.1 w573381
          obtain ⟨_, hk⟩ := Finset.mem_filter.1 w651042
          have hj : j v = w271445 := congrArg Prod.fst hc
          have he : v943885.e ((w271445, some i) : v943885 r) = w274618.w135656 r (o v) := by
            rw [← hc]; exact w274618.w512885 r w367731 _ hk.1
          obtain ⟨h1, h2, h3⟩ := w274618.w590682 w367731 hk
          refine ⟨h1, h2, ?_⟩
          rw [he, ← hj]; exact h3)
      exact ⟨w589363, hF, fun v w651042 hc => w573381 v (Finset.mem_filter.2 ⟨w651042, hc⟩), fun h => by simp at h⟩
  choose tt hF hfin hinf using w144120
  set z : w667447 r → 𝓞 F := Sum.elim ![a, b] fun q => tt q.1 q.2 with w287964
  set g : v943885 r → ℕ := fun f => f.w464261 s l m with w697879
  set w514497 : InfinitePlace F → ℝ := fun v => θ - Real.log (v ((v532100 (j' v) a b : 𝓞 F) : F)) with w885324
  set V : InfinitePlace F → ℝ := fun v => g ((j' v, none) : v943885 r) * w514497 v / r - 2 * r * C with w794312
  have w221587 : 0 ≤ ν := by linarith
  have w721156 : 0 ≤ w351061.ht x := by linarith
  have w965683 : 0 ≤ θ := by linarith
  have w947021 : ∀ w : 𝓞 F, Δ ∣ w → w780992 (order t) w := by
    rintro w ⟨c, rfl⟩; exact w344744 c
  have w240261 : w399445 (order t) F ≤ θ ∧ v258190 s l m ≤ v838020 t ∧ ∀ q, 0 < v668546 r q ∧ v668546 r q ≤ v838020 t ∧
      w780992 (order t) (z q) ∧ w168457 (z q) ≤ v668546 r q * θ := by
    refine ⟨by linarith, (w522807.w849280 t).2.2.1.trans (w522807.w395192 t), fun q => ?_⟩
    obtain ⟨hw1, w503105⟩ := w522807.w112956 t q
    refine ⟨hw1, w503105, ?_, ?_⟩
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · exact w947021 _ hB.mem.1
        · exact w947021 _ hB.mem.2.1
      · exact w947021 _ ((hF f).1 i).2.1
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · show w168457 a ≤ ((1 : ℕ) : ℝ) * θ
          simpa using hB.le.1
        · show w168457 b ≤ ((1 : ℕ) : ℝ) * θ
          have := hB.le.2 0
          simpa [v532100, v485831] using this
      · exact ((hF f).1 i).2.2
  have hrel : ∀ f : v943885 r, (∃ D, w232148 (v838020 t) (v668546 r) (v943885.v748800 f) D) ∧
      aeval z (v943885.v748800 f) = 0 := fun f => ⟨⟨_, w522807.w351943 t f⟩, by
    have h := (hF f).2
    simp only [v943885.v748800, v532100, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    show tt f 2 * (b - (v485831 f.1 : 𝓞 F) * a) - tt f 0 ^ f.e * tt f 1 = 0
    simp only [v532100] at h
    rw [h, sub_self]⟩
  have hlead : ∀ f : v943885 r, w232148 (v838020 t) (v668546 r) (X (.inr (f, 2)) ^ C) (C * f.v668546 2) ∧
      aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (w667447 r) ℤ) ≠ 0 ∧
      w168457 (aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (w667447 r) ℤ)) ≤ ((C * f.v668546 2 : ℕ) : ℝ) * θ := fun f => by
    refine ⟨w522807.w329805 t _ (w522807.w395192 t), ?_, ?_⟩
    · rw [map_pow, aeval_X]; exact pow_ne_zero _ ((hF f).1 2).1
    · rw [map_pow, aeval_X]
      refine (w274618.w783478 _ _).trans ?_
      have h := ((hF f).1 2).2.2
      push_cast
      calc (C : ℝ) * w168457 (z (.inr (f, 2))) ≤ C * (f.v668546 2 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = C * f.v668546 2 * θ := by ring
  have w220495 : ∀ f : v943885 r, ∀ ψ ∈ (Finset.univ : Finset Unit),
      w232148 (v838020 t) (v668546 r) (X (.inr (f, 0)) ^ g f) (g f * f.v668546 0) ∧
      w168457 (aeval z (X (.inr (f, 0)) ^ g f : MvPolynomial (w667447 r) ℤ)) ≤ ((g f * f.v668546 0 : ℕ) : ℝ) * θ := fun f _ _ => by
    refine ⟨w522807.w329805 t _ (w522807.w152924 t f), ?_⟩
    rw [map_pow, aeval_X]
    refine (w274618.w783478 _ _).trans ?_
    have h := ((hF f).1 0).2.2
    push_cast
    calc (g f : ℝ) * w168457 (z (.inr (f, 0))) ≤ g f * (f.v668546 0 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = g f * f.v668546 0 * θ := by ring
  have hfinite : ∀ v ∈ S, ∀ ψ ∈ (Finset.univ : Finset Unit),
      aeval z (X (.inr (cls v, 0)) ^ g (cls v) : MvPolynomial (w667447 r) ℤ) ∈ v.asIdeal ^ (g (cls v) * y v) := by
    intro v w573381 _ _
    rw [map_pow, aeval_X]
    refine w274618.w308325 v ?_
    have h0 : z (.inr (cls v, 0)) ≠ 0 := ((hF (cls v)).1 0).1
    rw [w274618.v182947 v h0]
    have h1 := (hfin (cls v) v w573381 rfl).1
    show g (cls v) * y v ≤ g (cls v) * v121985 v (tt (cls v) 0)
    rw [h1]
  have w431234 : ∀ v : InfinitePlace F, ∀ ψ ∈ (Finset.univ : Finset Unit),
      v ((aeval z (X (.inr (((j' v, none) : v943885 r), 0)) ^ g (j' v, none) : MvPolynomial (w667447 r) ℤ) : 𝓞 F) : F) *
        Real.exp (V v + ((C * v943885.v668546 ((j' v, none) : v943885 r) 2 : ℕ) : ℝ) * θ) ≤
      v ((aeval z (X (.inr (((j' v, none) : v943885 r), 2)) ^ C : MvPolynomial (w667447 r) ℤ) : 𝓞 F) : F) *
        Real.exp (((g (j' v, none) * v943885.v668546 ((j' v, none) : v943885 r) 0 : ℕ) : ℝ) * θ) := by
    intro v _ _
    obtain ⟨h1, h2⟩ := hinf ((j' v, none) : v943885 r) rfl v
    have w597482 : z (.inr (((j' v, none) : v943885 r), 0)) ≠ 0 := ((hF _).1 0).1
    have w143865 : z (.inr (((j' v, none) : v943885 r), 2)) ≠ 0 := ((hF _).1 2).1
    have w864074 := w274618.w315742 w597482 v
    have w153357 := w274618.w315742 w143865 v
    have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have w503105 : v943885.v668546 ((j' v, none) : v943885 r) 2 = r + 1 := rfl
    have hw0 : v943885.v668546 ((j' v, none) : v943885 r) 0 = 1 := rfl
    have hb := w274618.v780876 w864074 w153357 hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2 (g (j' v, none)) C rfl rfl
    rw [w503105, hw0, map_pow, aeval_X, map_pow, aeval_X]
    push_cast
    rw [map_pow, map_pow]
    convert hb using 3
    all_goals (try simp only [w794312, w885324])
    all_goals ring
  have w847363 : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = w484530 t ∧ y v = o v / w484530 t ∧ w484530 t ^ 2 ≤ o v := by
    intro v w573381
    have hk := (Finset.mem_filter.1 w573381).2
    have he := w274618.w512885 r w367731 (j v) hk.1
    simp only [w274618.w135656] at he
    by_cases ho : o v < r ^ 2
    · left; rw [if_pos ho] at he; exact ⟨he, by simp [y, w274618.w140923, ho]⟩
    · right; rw [if_neg ho] at he; exact ⟨he, by show w274618.w140923 r (o v) = o v / r; simp [w274618.w140923, ho], Nat.le_of_not_lt ho⟩
  have w008524 : ∀ v ∈ S0, v ∉ S → o v ≤ w484530 t ^ 2 * v121985 v Δ := by
    intro v w573381 w651042
    have hnk : ¬ w274618.w441683 r (o v) (v121985 v Δ) := fun hk => w651042 (Finset.mem_filter.2 ⟨w573381, hk⟩)
    unfold w274618.w441683 at hnk
    push_neg at hnk
    have hr1 : r ≤ r ^ 2 := by nlinarith
    by_cases h0 : o v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hA, hB'⟩ := hnk (Nat.pos_of_ne_zero h0)
      by_cases ho : r ^ 2 ≤ o v
      · have h1 := hA ho
        nlinarith [Nat.mul_le_mul_right (v121985 v Δ) hr1]
      · have h2 := hB' (by omega)
        nlinarith
  have hL : 4 * w168457 Δ ≤ ν := by
    have := w274618.w643381 (F := F)
    have h3 : 0 ≤ Real.log (3 * w640820 F) := Real.log_nonneg (by linarith)
    linarith
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have w543004 : ∀ v, 0 ≤ w514497 v := fun v => by
    have h1 := w274618.w573565 (hB.eq.2 (j' v)) v
    have h2 := hB.le.2 (j' v)
    show 0 ≤ θ - _
    linarith
  obtain ⟨hb', hg'⟩ := w634684.w554715 t (Finset.filter_subset _ S0) o (fun v => v121985 v Δ) y cls v296260 j'
    (fun v => (v.mult : ℝ)) w514497 (fun v => w274618.w009076 v) (fun v => Nat.cast_nonneg _) hd w543004 w847363
    w008524 w417284 w688451 w623868 w849314 hL (w634684.w989732 t F) hsize w062432
  have hbounded : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * v296260 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * |V v| ≤
      finrank ℚ F * ((v838020 t : ℝ) ^ 3 * θ) := hb'
  have w486666 : ∀ v ∈ S, v121985 v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (w667447 r) ℤ)) = C * v121985 v Δ := by
    intro v w573381
    have h0 : z (.inr (cls v, 2)) ≠ 0 := ((hF (cls v)).1 2).1
    rw [map_pow, aeval_X, w274618.v182947 v h0]
    show C * v121985 v (tt (cls v) 2) = _
    rw [(hfin (cls v) v w573381 rfl).2]
  have w328243 : (finrank ℚ F : ℝ) * (((v258190 s l m : ℕ) + 4) * θ) ≤
      ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - v121985 v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (w667447 r) ℤ))) *
        v296260 v + ∑ v : InfinitePlace F, (v.mult : ℝ) * V v := by
    refine hg'.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun v w573381 => ?_
    rw [w486666 v w573381]
  refine ⟨v748001.mk θ (v668546 r) z v943885.v748800 (fun f => X (.inr (f, 2)) ^ C) (fun f => C * f.v668546 2)
      (fun f _ => X (.inr (f, 0)) ^ g f) (fun f _ => g f * f.v668546 0) (fun _ => Finset.univ) S cls
      (fun v => g (cls v) * y v) (fun v => (j' v, none)) V (v258190 s l m)
      w240261 hrel hlead w220495 hfinite w431234 hbounded w328243, ?_, ?_, ?_⟩
  · show w351061.ht x ≤ θ
    linarith
  · refine ⟨fun _ => rfl, ?_, fun v => hB.ge v, ?_⟩
    · show 8 * w399445 (order t) F ≤ θ
      linarith
    · show 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ
      have h0 : 0 ≤ (finrank ℚ F : ℝ) * (w351061.ht x - 3 * ν - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  · exact w274618.w479518 hCE w336452 _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl

end w439130.Flat.One
