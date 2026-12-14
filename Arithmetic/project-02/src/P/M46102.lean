module
public import P.M66931
public import P.M83746

@[expose] public section

noncomputable section
namespace w439130.w534333
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.V.w052580 w439130.v875870 w439130.w056610 w439130.w056610.w637777 Real

private theorem w858737 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (ha : a ∈ z.A) (e : ℕ) :
    z.val (a ^ e) = z.val a ^ e := by
  rw [w557432 z ha, w557432 z (z.A.pow_mem ha e)]
  exact map_pow z.φ ⟨a, ha⟩ e

private theorem w566193 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

private theorem w179941 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 1 = 1 := by
  rw [w557432 z z.A.one_mem]
  exact map_one z.φ

private theorem w134446 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a : K} (ha : a ∈ z.A)
    (hi : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ := by
  have h := v939105 z ha hi
  rw [mul_inv_cancel₀ h0, w179941] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem w636136 (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) (x : F) (e : ℕ) :
    w.norm (x ^ e) = w.norm x ^ e := by
  have hl := (hPL F).1 w
  induction e with
  | zero =>
    have h1 := (hl 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hl 1 1).2.2.2.1).1 h)
    rw [mul_one] at h1
    rw [pow_zero, pow_zero]
    exact (mul_right_eq_self₀.mp h1.symm).resolve_right h0
  | succ k ih => rw [pow_succ, (hl _ _).1, ih, pow_succ]

private theorem w479401 (hPL : w110534) {F : Type} [Field F] [NumberField F] (w : w877358 F) {a c : ℕ}
    (h : a ≤ c) : w.bound (v038148 a) ≤ w.bound (v038148 c) := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : v038148 c = v038148 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (hPL F).2.1 w
  rw [he, (hl (v038148 a) ⟨m, hm0⟩).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans (hl (v038148 a) 1).1) (hl ⟨m, hm0⟩ 1).1

private theorem w306198 {σ F : Type} [Field F] {p : MvPolynomial σ ℤ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : F) (x : σ → F) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hp (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private theorem w766518 {σ : Type} (s : σ) {k g : ℕ} (h : k ≤ g) : v992012 g (X s ^ k : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X_pow]; exact h, ?_⟩
  rw [support_X_pow]
  simp [X_pow_eq_monomial, Nat.one_le_two_pow]

private theorem w462417 {K ι : Type} [Field K] (O : ValuationSubring K) (w : ι → K) (hw : ∀ l, w l ∈ O)
    (p : MvPolynomial ι ℤ) : aeval w p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem w750311 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O)
    (h0 : c ≠ 0) : 1 ≤ O.valuation c⁻¹ := by
  have h1 := (O.valuation_le_one_iff c).2 hc
  have hm : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := hm.symm
    _ ≤ 1 * O.valuation c⁻¹ := by gcongr
    _ = O.valuation c⁻¹ := one_mul _

private theorem w904435 {K : Type} [Field K] (O : ValuationSubring K) {c : K} (hc : c ∈ O) (hi : c⁻¹ ∈ O)
    (h0 : c ≠ 0) : O.valuation c = 1 := by
  refine le_antisymm ((O.valuation_le_one_iff c).2 hc) ?_
  simpa using w750311 O hi (inv_ne_zero h0)

private theorem w314206 {P : Pair} {m k : ℕ} {f : P.K} (hf : w287141 P m k f) (w029106 : f ≠ 0)
    (b : Fin (P.M + 1)) (O : ValuationSubring P.K) (hO : w556954 ℚ P.n O) (ht : ∀ i, P.x i / P.x b ∈ O) :
    ∃ u : Fin P.n → P.K, P.w965591 u ≠ 0 ∧ 1 ≤ O.valuation (P.x b ^ k / f * P.w965591 u ^ m) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u l) = 1) := by
  obtain ⟨u, w513829, hc, hu⟩ := hf O b hO ht
  refine ⟨u, w513829, ?_, hu⟩
  have hc0 : f / (P.x b ^ k * P.w965591 u ^ m) ≠ 0 :=
    div_ne_zero w029106 (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ w513829))
  have he : P.x b ^ k / f * P.w965591 u ^ m = (f / (P.x b ^ k * P.w965591 u ^ m))⁻¹ := by
    rw [inv_div]; ring
  rw [he]
  exact w750311 O hc hc0

private theorem w381266 (hPL : w110534) (P : Pair) {F ι : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (c : ι → F) (w : w877358 F) (h : ¬ ∃ v, w = .inr v ∧ ¬ w874488.w621167 P y v) :
    w625083 w c ≤ w921011 P y w := by
  have hn : 0 ≤ w.w370835 := ((hPL F).2.1 w 1 1).2.2.1
  have hc : w625083 w c ≤ w.w370835 := by
    unfold w625083; split_ifs
    · exact le_rfl
    · exact hn
  rcases w with v | v
  · have h0 : w921011 P y (.inl v) ≥ 0 := by
      unfold w921011; split_ifs
      · exact hn
      · exact le_rfl
    exact hc.trans ((show w877358.w370835 (Sum.inl v : w877358 F) = 0 from rfl).le.trans h0)
  · have hm : w874488.w621167 P y v := by
      by_contra hm; exact h ⟨v, rfl, hm⟩
    unfold w921011
    rw [if_pos ⟨v, rfl, hm⟩]
    exact hc

theorem w220517 : w125046 := by
  intro hPL G G' w922230 hS w572634 w254772 w064394 g P T m k N f w768197 hT hDiv w029106 F _ _ z w hz
  have hG := w922230.1
  have w982678 := w768197.1
  have w756856 := w768197.2.1
  have w596599 := (w572634 g P T m k N f w768197 hT).1
  let E : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, w982678.2.1⟩
  have w571516 := hS.1
  have w890316 := hS.2.1
  have w196225 : g + 2 ≤ G g := w188650 hG g
  have c0 : g ≤ G g := (Nat.le_add_right g 2).trans w196225
  have c1 : G g ≤ G (G g) := hG.1 c0
  have c2 : G (G g) ≤ G (G (G g)) := hG.1 c1
  have w915672 : G (G (G g)) ≤ G (G (G (G g))) := hG.1 c2
  have hfin : G (G (G (G g))) ≤ G' g :=
    (w496146 hG (show 4 ≤ 99 by norm_num) g).trans (w922230.2 g)
  have hA : ∀ {s : ℕ} {x : P.K}, s ≤ G (G (G (G g))) → w854558 s (P.x ∘ T) x → x ∈ z.A :=
    fun hs hx => hz _ (w968506 (hs.trans hfin) hx)
  have hgen : w845992 (G (G (G (G g)))) (P.x ∘ T) z := fun x hx => hz x (w968506 hfin hx)
  have hM : P.M + 1 + 1 ≤ G (G (G g)) := by
    have := w188650 hG g
    have := w982678.1
    omega
  have hm1 : m ≤ G (G (G g)) := by have := w756856; omega
  have hxs : ∀ b, w854558 g (P.x ∘ T) (P.x b) := w982678.2.2.1
  have w852013 : ∀ b, w854558 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => (w571516 E g _ _ (hxs b) (hxs b)).2.2.2.1
  have w082701 : ∀ b j, w854558 (G (G g)) (P.x ∘ T) (P.x j / P.x b) := fun b j => by
    rw [div_eq_mul_inv]; exact (w571516 E (G g) _ _ (w968506 c0 (hxs j)) (w852013 b)).2.1
  have w494443 : ∀ i, w854558 (G (G g)) (P.x ∘ T) (f i)⁻¹ := fun i => (w571516 E (G g) _ _ (w596599 i) (w596599 i)).2.2.2.1
  have hbs : ∀ b i, f i ≠ 0 → w854558 (G (G g)) (P.x ∘ T) (P.x b ^ k / f i) := by
    intro b i hi
    refine (w890316 E (G g) (Option (Fin (P.M + 1)))).1 (fun o => o.elim (f i) P.x) _ ?_ ?_
    · intro o; cases o with
      | none => exact w596599 i
      | some c => exact w968506 c0 (hxs c)
    · refine ⟨X (some b) ^ k, X none ^ 1, w766518 _ (by omega), w766518 _ (by omega), ?_, ?_⟩
      · simpa using hi
      · simp only [map_pow, aeval_X, Option.elim, pow_one]; field_simp
  have hxA : ∀ b, P.x b ∈ z.A := fun b => hA (by omega) (hxs b)
  have w171864 : ∀ b, (P.x b)⁻¹ ∈ z.A := fun b => hA (by omega) (w852013 b)
  have hfA : ∀ i, f i ∈ z.A := fun i => hA (by omega) (w596599 i)
  have w794279 : ∀ i, (f i)⁻¹ ∈ z.A := fun i => hA (by omega) (w494443 i)
  have hl := (hPL F).1 w
  have w700477 := (hPL F).2.1 w
  have w510773 : ∀ x : F, 0 ≤ w.norm x := fun x => (hl x x).2.2.1
  have w963538 : ∀ x : F, x ≠ 0 → 0 < w.norm x := fun x hx =>
    lt_of_le_of_ne (w510773 x) (fun h => hx ((hl x x).2.2.2.1.1 h.symm))
  obtain ⟨w277002, w055743⟩ := exists_eq_ciSup_of_finite (f := fun b => w.norm (z.val (P.x b)))
  have hle : ∀ b, w.norm (z.val (P.x b)) ≤ w.norm (z.val (P.x w277002)) := fun b => by
    rw [w055743]; exact le_ciSup (f := fun b => w.norm (z.val (P.x b))) (Finite.bddAbove_range _) b
  have hb01 : 1 ≤ w.norm (z.val (P.x w277002)) := by
    have := hle 0
    rwa [P.x_zero, w179941, ← pow_zero (1 : F), w636136 hPL, pow_zero] at this
  have w504567 : 0 < w.norm (z.val (P.x w277002)) := zero_lt_one.trans_le hb01
  obtain ⟨w674330, hi1⟩ : ∃ i, f i ≠ 0 := by
    by_contra h; push_neg at h; exact w029106 (funext h)
  haveI : Nonempty (Fin N) := ⟨w674330⟩
  obtain ⟨i0, w802658⟩ := exists_eq_ciSup_of_finite (f := fun i => w.norm (z.val (f i)))
  have w858944 : ∀ i, w.norm (z.val (f i)) ≤ w.norm (z.val (f i0)) := fun i => by
    rw [w802658]; exact le_ciSup (f := fun i => w.norm (z.val (f i))) (Finite.bddAbove_range _) i
  have w371150 : z.val (f w674330) ≠ 0 := by
    have h := v939105 z (hfA w674330) (w794279 w674330)
    rw [mul_inv_cancel₀ hi1, w179941] at h
    exact left_ne_zero_of_mul_eq_one h.symm
  have w248887 : 0 < w.norm (z.val (f i0)) := (w963538 _ w371150).trans_le (w858944 w674330)
  have w404198 : z.val (f i0) ≠ 0 := fun h => by rw [h, (hl 0 0).2.2.2.1.2 rfl] at w248887; exact lt_irrefl _ w248887
  have w001124 : f i0 ≠ 0 := fun h => w404198 (by rw [h, w566193])
  obtain ⟨w128421, w917417⟩ : ∃ w128421, w128421 = P.x w277002 ^ k / f i0 := ⟨_, rfl⟩
  have w992106 : w128421 ≠ 0 := by rw [w917417]; exact div_ne_zero (pow_ne_zero _ (P.x_ne w277002)) w001124
  have w766727 : w854558 (G (G g)) (P.x ∘ T) w128421 := w917417 ▸ hbs w277002 i0 w001124
  have w245906 : z.val w128421 = z.val (P.x w277002) ^ k * (z.val (f i0))⁻¹ := by
    rw [w917417, div_eq_mul_inv, v939105 z (z.A.pow_mem (hxA w277002) k) (w794279 i0), w858737 z (hxA w277002),
      w134446 z (hfA i0) (w794279 i0) w001124]
  have w822521 : w.norm (z.val w128421) = w.norm (z.val (P.x w277002)) ^ k * (w.norm (z.val (f i0)))⁻¹ := by
    rw [w245906, (hl _ _).1, w636136 hPL, (hl _ 1).2.1]
  have w876953 : 0 < w.norm (z.val w128421) := by rw [w822521]; positivity
  have w036682 : log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) =
      -log (w.norm (z.val w128421)) := by
    rw [← w055743, ← w802658, w822521, log_mul (pow_ne_zero _ w504567.ne') (inv_ne_zero w248887.ne'), log_pow, log_inv]
    ring
  obtain ⟨t, htd⟩ : ∃ t : Fin (P.M + 1) → P.K, t = fun j => P.x j / P.x w277002 := ⟨_, rfl⟩
  have w271128 : ∀ j, t j = P.x j / P.x w277002 := fun j => by rw [htd]
  have htA : ∀ j, t j ∈ z.A := fun j => w271128 j ▸ hA (by omega) (w082701 w277002 j)
  have hvt : ∀ j, z.val (t j) = z.val (P.x j) * (z.val (P.x w277002))⁻¹ := fun j => by
    rw [w271128, div_eq_mul_inv, v939105 z (hxA j) (w171864 w277002), w134446 z (hxA w277002) (w171864 w277002) (P.x_ne w277002)]
  have hnt : ∀ j, w.norm (z.val (t j)) ≤ 1 := fun j => by
    rw [hvt, (hl _ _).1, (hl _ 1).2.1, ← div_eq_mul_inv, div_le_one w504567]
    exact hle j
  have w157548 := fun O hO (w494166 : ∀ j, t j ∈ O) =>
    w314206 (hDiv i0) w001124 w277002 O hO (fun j => w271128 j ▸ w494166 j)
  have hB : log (w.bound (v038148 (G (G (G (G g)))))) ≤ log (w.bound (v038148 (G' g))) :=
    log_le_log (zero_lt_one.trans_le (w700477 _ 1).1) (w479401 hPL w hfin)
  have w452441 : 0 ≤ ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l)))) :=
    add_nonneg (Finset.sum_nonneg fun i _ => posLog_nonneg)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => posLog_nonneg))
  have w262360 : 0 ≤ (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
      ((g : ℝ) + 1) := div_nonneg w452441 (by positivity)
  by_cases w869464 : ∃ v, w = .inr v ∧ ¬ w874488.w621167 P (z.val ∘ P.x) v
  ·
    obtain ⟨v, hwv, hnm⟩ := w869464
    have w562577 : w921011 P (z.val ∘ P.x) w = 0 := by
      unfold w921011
      rw [if_neg]
      rintro ⟨v', hv', hm⟩
      rw [hwv] at hv'
      obtain rfl := Sum.inr_injective hv'
      exact hnm hm
    simp only [w874488.w621167, not_forall, not_exists, not_lt] at hnm
    obtain ⟨j, hj⟩ := hnm
    obtain ⟨h, w061861⟩ : ∃ h, h = aeval t (P.g j) := ⟨_, rfl⟩
    have w147219 := w958761 z t htA (P.g j)
    rw [← w061861] at w147219
    have w735866 : z.val h = (z.val (P.x w277002))⁻¹ ^ P.deg j * aeval (fun b => z.val (P.x b)) (P.g j) := by
      rw [w147219.2, ← w306198 (P.homogeneous j)]
      have w990265 : (fun l => z.val (t l)) = fun i => (z.val (P.x w277002))⁻¹ * z.val (P.x i) :=
        funext fun l => by rw [hvt, mul_comm]
      rw [w990265]
    have w240097 : 1 ≤ w.norm (z.val h) := by
      rw [w735866, (hl _ _).1, w636136 hPL, (hl _ 1).2.1, inv_pow, ← div_eq_inv_mul,
        one_le_div (pow_pos w504567 _), hwv]
      simp only [w877358.norm]
      exact hj w277002
    have w767044 : h ≠ 0 := fun h0 => by
      rw [h0, w566193, (hl 0 0).2.2.2.1.2 rfl] at w240097; exact absurd w240097 (by norm_num)
    have w722660 : w854558 (G (G (G g))) (P.x ∘ T) h⁻¹ := by
      refine (w890316 E (G (G g)) (Fin (P.M + 1))).1 t h⁻¹ (fun l => w271128 l ▸ w082701 w277002 l) ⟨X 0 ^ 0, P.g j,
        w766518 _ (Nat.zero_le _), w586498 (c0.trans c1) (w982678.2.2.2 j), w061861 ▸ w767044, ?_⟩
      rw [← w061861, mul_inv_cancel₀ w767044]; simp
    have w392557 : h⁻¹ ∈ z.A := hA (by omega) w722660
    have w459381 : w.norm (z.val h⁻¹) ≤ 1 := by
      rw [w134446 z w147219.1 w392557 w767044, (hl _ 1).2.1]; exact inv_le_one_of_one_le₀ w240097
    obtain ⟨t', w758230, ht's⟩ : ∃ t' : Fin (P.M + 1 + 1) → P.K, t' 0 = h⁻¹ ∧ ∀ j, t' j.succ = t j :=
      ⟨Fin.cons h⁻¹ t, rfl, fun j => rfl⟩
    have w298347 : w464824 (G (G (G g))) P T m t' w128421 := by
      refine ⟨w864752 (c0.trans (c1.trans c2)) w982678, hT, hM, hm1, Fin.forall_fin_succ.2 ⟨?_, fun l => ?_⟩,
        w968506 c2 w766727, w992106, ?_⟩
      · rw [w758230]; exact w722660
      · rw [ht's, w271128]; exact w968506 c2 (w082701 w277002 l)
      · intro O hO hC
        have w791811 : ∀ l, t l ∈ O := fun l => ht's l ▸ hC.2 l.succ
        obtain ⟨u, -, h1, hu⟩ := w157548 O hO w791811
        refine ⟨u, hu ⟨j, ?_⟩, w917417 ▸ h1⟩
        have hm : aeval (fun i => P.x i / P.x w277002) (P.g j) = h := by rw [w061861, htd]
        rw [hm]
        exact w904435 O (w061861 ▸ w462417 O t w791811 (P.g j)) (w758230 ▸ hC.2 0) w767044
    obtain ⟨u, hu, hineq⟩ := w064394 (G (G (G g))) P T m (P.M + 1 + 1) t' w128421 w298347 F z w hgen
      (Fin.forall_fin_succ.2 ⟨by rw [w758230]; exact w459381, fun l => by rw [ht's]; exact hnt l⟩)
    refine ⟨u, ⟨fun l => w968506 hfin (hu.1 l), hu.2⟩, ?_⟩
    rw [w036682, w562577, add_zero]
    have hinv : log⁺ (w.norm (z.val w128421))⁻¹ ≤ ∑ i, log⁺ (w.norm (z.val (f i))) := by
      refine (posLog_le_posLog (by linarith [inv_nonneg.2 (w510773 (z.val w128421))]) ?_).trans
        (Finset.single_le_sum (f := fun i => log⁺ (w.norm (z.val (f i)))) (fun i _ => posLog_nonneg)
          (Finset.mem_univ i0))
      rw [w822521, mul_inv, inv_inv]
      exact mul_le_of_le_one_left (w510773 _) (inv_le_one_of_one_le₀ (one_le_pow₀ hb01))
    have hgg : (g : ℝ) + 1 ≤ (G (G (G g)) : ℕ) + 1 := by
      have : g ≤ G (G (G g)) := c0.trans (c1.trans c2)
      exact_mod_cast Nat.add_le_add_right this 1
    have hdl : (log⁺ (w.norm (z.val w128421))⁻¹ + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) /
        ((G (G (G g)) : ℕ) + 1 : ℝ) ≤
        (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / ((g : ℝ) + 1) :=
      (div_le_div_of_nonneg_right (by linarith [hinv]) (by positivity)).trans
        (div_le_div_of_nonneg_left w452441 (by positivity) hgg)
    linarith
  ·
    obtain ⟨u, i, hu, w513829, hineq⟩ := w254772 (G (G (G g))) P T (P.M + 1) 1 m t (fun _ => w128421)
      (w864752 (c0.trans (c1.trans c2)) w982678) hT (by omega) (by omega) hm1
      (fun l => by rw [w271128]; exact w968506 c2 (w082701 w277002 l)) (fun _ => w968506 c2 w766727) ⟨0, w992106⟩
      (fun O hO hC => by obtain ⟨u, -, h1, -⟩ := w157548 O hO hC.2; exact ⟨u, 0, w917417 ▸ h1⟩) F z w hgen
      (fun l => (hnt l).trans (w700477 _ 1).1)
    beta_reduce at hineq
    refine ⟨u, ⟨fun l => w968506 hfin (hu l), w513829⟩, ?_⟩
    rw [w036682]
    have w672386 := w381266 hPL P (z.val ∘ P.x) (z.val ∘ u) w w869464
    have hB1 : 0 < w.bound (v038148 (G (G (G (G g))))) := zero_lt_one.trans_le (w700477 _ 1).1
    have w812727 : 0 < w.norm (z.val (P.w965591 u)) ^ m := by
      refine lt_of_le_of_ne (pow_nonneg (w510773 _) _) fun h0 => ?_
      rw [← h0, mul_zero, mul_zero] at hineq
      exact absurd hineq (by norm_num)
    have w463900 := log_le_log one_pos hineq
    rw [log_one, log_mul hB1.ne' (mul_pos w876953 w812727).ne', log_mul w876953.ne' w812727.ne', log_pow] at w463900
    have w171211 : 0 ≤ (m : ℝ) * (w921011 P (z.val ∘ P.x) w - w625083 w (z.val ∘ u)) :=
      mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.2 w672386)
    have he : (m : ℝ) * (log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) +
        w921011 P (z.val ∘ P.x) w) = m * log (w.norm (z.val (P.w965591 u))) +
        m * (w921011 P (z.val ∘ P.x) w - w625083 w (z.val ∘ u)) := by ring
    rw [he]
    linarith

end w439130.w534333
