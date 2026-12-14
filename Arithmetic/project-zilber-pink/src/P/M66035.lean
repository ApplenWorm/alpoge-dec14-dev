import P.M47403
import P.M87746
import P.M26085
import P.M58449
import P.M51751
import P.M88707
import P.M15518
import P.M25368
import P.M90307

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.H
open Matrix Complex Filter Topology
open W (w225675 w093127 w039537 w921278 w739545 w409063)
open w964983 (v376252 w595371 v930430 w731612 w379299 w488775 w854751)
open N (v298013 w165337)
open N.w019269 (w508730 w863079 w356276 w402188)
open w964983.Y (w007744 v554185 w754151 w911380 w354353 w038680 w241474 w043041 w697322 w341187 w766587 w868153)
open w964983.P (w733844 w611667 w350410)
open U
open scoped N.w931005

theorem w109143 : N.w781405 := L.w337615
theorem v157470 : N.w722121 := L.w172982
theorem w557745 : N.w943397 := w581521.N.w593959.w059429 v157470 w109143
theorem v990159 : w731612 := w964983.P.w393001 v157470 w109143 L.w764984 L.w926741 L.w409144 L.w885815

theorem w615511 (p : Polynomial ℂ) {a b : ℂ} {t : ℝ} {m : ℕ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (d : p.natDegree ≤ m)
    (h : ∀ r, p.eval r = 0 → t * ‖a - r‖ ≤ ‖b - r‖) : t ^ m * ‖p.eval a‖ ≤ ‖p.eval b‖ := by
  have k : ∀ s : Multiset ℂ, (∀ r ∈ s, t * ‖a - r‖ ≤ ‖b - r‖) →
      t ^ s.card * ‖(s.map (a - ·)).prod‖ ≤ ‖(s.map (b - ·)).prod‖ := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, norm_mul, norm_mul, Multiset.card_cons,
        pow_succ', mul_mul_mul_comm]
      exact mul_le_mul (h r (Multiset.mem_cons_self _ _)) (ih fun a m => h a (Multiset.mem_cons_of_mem m)) (by positivity)
        (norm_nonneg _)
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, (IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t0 t1 (p.card_roots'.trans d))
    (norm_nonneg _)).trans (k _ fun r m => h r (Polynomial.isRoot_of_mem_roots m))) (norm_nonneg _)
open Polynomial in
theorem w881399 {n : ℕ} (A B E : w427199 n ℂ) : ∃ p : ℂ[X], p.natDegree ≤ n * 2 ∧ ∀ ζ, p.eval ζ = (A + ζ • B + ζ ^ 2 • E).det := by
  refine ⟨(of fun i j => C (E i j) * X ^ 2 + C (B i j) * X + C (A i j)).det, ?_, fun ζ => ?_⟩
  · rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add]
    exact (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => natDegree_quadratic_le).trans (by simp))
  · refine (RingHom.map_det (evalRingHom ζ) _).trans (congrArg det (Matrix.ext fun i j => ?_))
    simp
    ring

variable {D : w063846} {x y : w295602 D.n ℝ} {f : w295602 D.n ℝ → ℂ} {k : ℕ} {ζ : ℂ} {γ : w473129 D.n}
theorem w820551 (h : x ∈ D.X) : 0 < v376252 D x := w964983.P.w668820 v157470 w109143 h
theorem w425330 (h : x ∈ D.X) : v376252 D x ≤ 1 := let ⟨_, _, c, _⟩ := (v990159 D).2.2.2.2; (c x h).2.1
theorem w392489 (hx : x ∈ D.X) (hy : y ∈ D.X) : D.w825404 (w595371 D x) y ≠ 0 := fun c => (mul_pos (w820551 hx) (w820551 hy)).ne' (by
  rw [← w964983.P.v569334 v157470 w109143 hx hy, c, norm_zero, zero_pow two_ne_zero, mul_zero])
theorem w206181 {M : ℕ} (h : γ ∈ D.w499190 M) : w323984 D.L D.y₀ γ := (((L.w229411 D M).1 γ).1 h).1
theorem w923726 : 0 ≤ w225675 D k f y := mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
theorem w803044 : w225675 D k f y ^ 2 = ‖f y‖ ^ 2 * v376252 D y ^ k := by
  rw [w225675, mul_pow, Real.sq_sqrt (x := v376252 D y ^ k) (pow_nonneg (norm_nonneg _) _)]
theorem w847700 (h : y ∈ D.X) : w225675 D k f y ≤ ‖f y‖ :=
  mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (w820551 h).le (w425330 h)))
theorem w191001 (h : w323984 D.L D.y₀ γ) (hy : y ∈ D.X) (e : ‖f (v089970 γ y)‖ = ‖D.w825404 (v930430 D γ) y‖ ^ k * ‖f y‖) :
    w225675 D k f (v089970 γ y) = w225675 D k f y := (sq_eq_sq₀ w923726 w923726).1 (by
  rw [w803044, w803044, e, ← (w733844 v990159 h hy).2.2]; ring)
theorem v817012 {n : ℕ} (A B : w427199 n ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem w731153 {g : w427199 D.n ℝ} (h : v298013 D g) : v298013 D (g.map ofReal) := ⟨(ofRealHom.map_det g).subst (h.1.map ofRealHom), fun x => by
  obtain ⟨u, v, rfl⟩ : ∃ u v, x = v337716 u + I • v337716 v := ⟨re ∘ x, im ∘ x, funext fun i => by simp [v337716, mul_comm I]⟩
  simp only [L.w512220, L.w758509, mulVec_add, mulVec_smul, ← L.w801708, L.w108612, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    ← v817012, h.2]⟩
theorem w131990 {n : ℕ} (v : w295602 n ℤ) : w283547 v = fun i => (v i : ℝ) := funext fun _ => Rat.cast_intCast _
def w277091 (Z : w295602 D.n ℝ) : w427199 D.n ℝ := 1 + ad D.L ℝ Z + (2⁻¹ : ℝ) • ad D.L ℝ Z ^ 2
theorem w861370 (Z : w295602 D.n ℝ) : D.e2 (v337716 Z) = (w277091 Z).map ofReal := by
  change _ = ofRealHom.mapMatrix _
  rw [w277091, map_add, map_add, map_one, w063846.e2, show ad D.L ℂ (v337716 Z) = ofRealHom.mapMatrix (ad D.L ℝ Z) from L.w108612 Z, ← map_pow]
  congr 1
  ext
  simp
theorem w221752 (Z v : w295602 D.n ℝ) : w277091 Z *ᵥ v = v + ⁅Z, v⁆ + (2⁻¹ : ℝ) • ⁅Z, ⁅Z, v⁆⁆ := by
  rw [w277091, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]; rfl

variable (a : D.w498032) (c : w295602 a.m ℝ)
def w249891 : w295602 D.n ℝ := ∑ j, c j • w283547 (a.N j)
def G (ζ : ℂ) : w427199 D.n ℂ := D.e2 (a.w366591 (ζ • v337716 c))
def w495851 (x : w295602 D.n ℝ) (ζ : ℂ) : ℂ := D.w825404 (w595371 D x * G a c ζ) x
def w146112 (k : ℕ) (f : w295602 D.n ℝ → ℂ) (x : w295602 D.n ℝ) (ζ : ℂ) : ℂ := f (w007744 x (G a c ζ)) / D.w825404 (G a c ζ) x ^ k
theorem w345340 (ζ : ℂ) : a.w366591 (ζ • v337716 c) = ζ • v337716 (w249891 a c) := by
  ext i; simp [w063846.w498032.w366591, w249891, v337716, w131990, Finset.mul_sum, mul_assoc]
theorem w115279 (j : Fin a.m) : w249891 a (Pi.single j 1) = w283547 (a.N j) := by simp [w249891, Pi.single_apply]
theorem w648397 (j : Fin a.m) (ζ : ℂ) : G a (Pi.single j 1) ζ = D.e2 (a.w366591 (Pi.single j ζ)) :=
  congrArg (fun z => D.e2 (a.w366591 z)) (funext fun i => by by_cases e : i = j <;> simp [v337716, e])
theorem w667625 (ζ : ℂ) : v298013 D (G a c ζ) := w038680 w109143 a _
theorem w726535 (ζ ζ' : ℂ) : G a c (ζ + ζ') = G a c ζ * G a c ζ' := by rw [G, add_smul, (w109143 D).2.1]; rfl
theorem w926412 : G a c 0 = 1 := by rw [G, w345340, zero_smul, w043041]
theorem w528688 (ζ : ℂ) : G a c ζ = 1 + ζ • D.w046811 (w249891 a c) + ζ ^ 2 • (2 : ℂ)⁻¹ • D.w046811 (w249891 a c) ^ 2 := by
  rw [G, w345340, w063846.e2, L.w758509, smul_pow, smul_comm]; rfl
theorem w168052 (p : ℂ) : w508730 (w356276 p) (G a c) :=
  w863079.e2 (D := D) (w863079.v714144 (c := fun ζ : ℂ => ζ • v337716 c) (w402188.2 (analyticAt_id.smul analyticAt_const)) _)
theorem w775830 (s : ℝ) : G a c s = (w277091 (s • w249891 a c)).map ofReal := by
  rw [G, w345340, ← w861370]; congr 1; ext; simp [v337716]
theorem w391801 (j : Fin a.m) : ∃ γ ∈ D.w499190 3, ∀ i : ℕ, v930430 D (γ ^ i) = G a (Pi.single j 1) ((6 * i : ℝ) : ℂ) := by
  obtain ⟨γ, g1, -, w731638⟩ := w868153 w109143 a 3 (Pi.single j 1)
  refine ⟨γ, g1, fun i => ?_⟩
  induction i with
  | zero => rw [pow_zero, Nat.cast_zero, mul_zero, ofReal_zero, w926412]; exact L.w533388
  | succ i ih =>
    rw [pow_succ, w964983.P.w099627, ih, Nat.cast_succ, mul_add, ofReal_add, w726535, w648397 a j (6 * 1 : ℝ), w731638]
    refine congrArg (fun z => _ * D.e2 (a.w366591 z)) (funext fun i => ?_)
    by_cases e : i = j
    · simp [e]; norm_num
    · simp [e]
theorem w253892 (g : w427199 D.n ℂ) (x : w295602 D.n ℝ) (p : ℂ) : AnalyticAt ℂ (fun q => D.w825404 (g * G a c q) x) p :=
  w697322 ((w508730.const g).mul (w168052 a c p)) x
theorem w544199 (x : w295602 D.n ℝ) : ∃ p : Polynomial ℂ, p.natDegree ≤ D.n * 2 ∧ ∀ ζ, p.eval ζ = w495851 a c x ζ := by
  refine (w881399 (D.v132842 D.y₀ * w595371 D x * D.e2 (D.co D.y₀ x) * D.v132842 D.y₀ + (1 - D.v132842 D.y₀))
    (D.v132842 D.y₀ * w595371 D x * D.w046811 (w249891 a c) * D.e2 (D.co D.y₀ x) * D.v132842 D.y₀)
    (D.v132842 D.y₀ * w595371 D x * ((2 : ℂ)⁻¹ • D.w046811 (w249891 a c) ^ 2) * D.e2 (D.co D.y₀ x) * D.v132842 D.y₀)).imp fun p h => ⟨h.1, fun ζ => ?_⟩
  rw [h.2, w495851, w063846.w825404, w528688]
  simp only [mul_add, add_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]
  congr 1
  abel
theorem w971189 : ‖w495851 a c x 0‖ = v376252 D x := by rw [w495851, w926412, mul_one, w964983.v376252]
variable (hx : x ∈ D.X)
include hx
theorem w018793 (s : ℝ) : w165337 D (G a c s) x (w277091 (s • w249891 a c) *ᵥ x) := by
  obtain ⟨y, t⟩ := a.pos ((s : ℂ) • v337716 c) (fun j => by simp [v337716]) x hx
  have t' : w165337 D (G a c s) x y := t
  have e := w341187 (w775830 a c s ▸ t')
  rwa [← e]
theorem w528074 (j : Fin a.m) : ⁅w283547 (a.N j), x⁆ ≠ 0 := fun h => by
  have h3 : ad D.L ℝ x *ᵥ w283547 (a.N j) = 0 := by rw [L.w605519, neg_eq_zero]; exact h
  have h4 := (w964983.P.v749107 hx).2.dotProduct_mulVec_pos (x := w283547 (a.N j)) fun e => a.ind.ne_zero j (funext fun i =>
    Int.cast_eq_zero.1 (congrFun ((w131990 _).symm.trans e) i))
  rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h3,
    mulVec_zero, smul_zero, add_zero, dotProduct_neg, L.w891079, (isNilpotent_trace_of_isNilpotent ⟨2, by
      rw [sq, ← mul_assoc, w131990, w964983.Y.w902578, ← map_mul, ← map_mul, (a.w067924 j j j).2, map_zero, zero_mul]⟩).eq_zero,
    neg_zero] at h4
  exact lt_irrefl _ h4
theorem w879900 : w146112 a c k f x 0 = f x := by
  rw [w146112, w926412, w911380 w109143 hx N.w019269.w069774 (N.w019269.w005828 hx), w964983.P.w827375 v990159 hx, one_pow, div_one]
variable {a c}
theorem w005637 (h : ∃ y, w165337 D (G a c (I * ζ.im)) x y) : ∃ y, w165337 D (G a c ζ) x y := h.elim fun y t => ⟨_, by
  have := (w354353 w109143 hx (w667625 a c _) t (w667625 a c ζ.re)).1 (w018793 a c t.1 _)
  rwa [← w726535, mul_comm I, re_add_im] at this⟩
section
variable (t : w165337 D (G a c ζ) x y)
include t
theorem w915672 : v376252 D y * ‖D.w825404 (G a c ζ) x‖ ^ 2 = ‖w495851 a c x (I * (2 * ζ.im : ℝ))‖ := (w241474 w109143 a v990159 (z := ζ • v337716 c) hx t).trans (by
  rw [w495851, G, show -star (ζ • v337716 c) + ζ • v337716 c = (I * (2 * ζ.im : ℝ)) • v337716 c by
    ext j; apply Complex.ext <;> simp [v337716, two_mul, add_mul]])
theorem w452934 : D.w825404 (G a c ζ) x ≠ 0 := ((v990159 D).1 _ (w667625 a c ζ) x hx y t).1
theorem w982918 (g : w427199 D.n ℂ) : D.w825404 (g * G a c ζ) x = D.w825404 g y * D.w825404 (G a c ζ) x := ((v990159 D).1 _ (w667625 a c ζ) x hx y t).2.1 g
theorem w061174 : w495851 a c x ζ ≠ 0 := (w982918 hx t _).trans_ne (mul_ne_zero (w392489 hx t.1) (w452934 hx t))
theorem w246585 (h : D.w750543 f) : AnalyticAt ℂ (fun q => f (w007744 x (G a c q))) ζ :=
  let ⟨e, _, b⟩ := w754151 w109143 w557745 hx (w168052 a c ζ) (w667625 a c) t; w766587 h (e.mono fun _ h => h.1) b
theorem w899878 (h : D.w750543 f) : AnalyticAt ℂ (w146112 a c k f x) ζ := (w246585 hx t h).div
  (AnalyticAt.pow (f := fun q => D.w825404 (G a c q) x) (w697322 (w168052 a c ζ) x) k) (pow_ne_zero _ (w452934 hx t))
theorem w568782 : ‖w146112 a c k f x ζ‖ ^ 2 * ‖w495851 a c x (I * (2 * ζ.im : ℝ))‖ ^ k = w225675 D k f y ^ 2 := by
  have := norm_ne_zero_iff.2 (w452934 hx t)
  rw [← w915672 hx t, w146112, w911380 w109143 hx (w667625 a c ζ) t, w803044, norm_div, norm_pow, mul_pow, div_pow, pow_right_comm _ 2 k]
  field_simp
theorem w064028 (h : w323984 D.L D.y₀ γ) {p : ℂ} (e : v930430 D γ = G a c p) (l : f (v089970 γ y) = D.w825404 (v930430 D γ) y ^ k * f y) :
    w146112 a c k f x (ζ + p) = w146112 a c k f x ζ := by
  have := (w354353 w109143 hx (w667625 a c ζ) t (w611667 h).1).1 ((w611667 h).2.2 y t.1)
  rw [w146112, w146112, add_comm, w726535, ← e, w911380 w109143 hx (N.w019269.w165106 (w611667 h).1 (w667625 a c ζ)) this, w911380 w109143 hx (w667625 a c ζ) t,
    w982918 hx t, l, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ (w733844 v990159 h t.1).1)]
theorem w256488 : w687699 D y x * ‖w495851 a c x ζ‖ ^ 2 = v376252 D x * ‖w495851 a c x (I * (2 * ζ.im : ℝ))‖ := by
  have := norm_ne_zero_iff.2 (w392489 hx t.1)
  rw [← w915672 hx t, w495851, w982918 hx t, w687699, norm_mul]
  field_simp
end
theorem w810220 {S : Set ℂ} (T : ∀ ζ ∈ S, ∃ y, w165337 D (G a c ζ) x y) {u v : ℂ} {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h : ∀ r ∉ S, t * ‖u - r‖ ≤ ‖v - r‖) : t ^ (D.n * 2) * ‖w495851 a c x u‖ ≤ ‖w495851 a c x v‖ := by
  obtain ⟨p, d, e⟩ := w544199 a c x
  rw [← e, ← e]
  exact w615511 p t0 t1 d fun r z => h r fun m => (T r m).elim fun _ t => w061174 hx t ((e r).symm.trans z)
theorem w287314 (T : ∀ ζ : ℂ, 0 ≤ ζ.im → ∃ y, w165337 D (G a c ζ) x y) {s t : ℝ} (s0 : 0 ≤ s) (l : s ≤ t) :
    ‖w495851 a c x (I * s)‖ ≤ ‖w495851 a c x (I * t)‖ := by
  have := w810220 hx (S := {ζ | 0 ≤ ζ.im}) T (u := I * s) (v := I * t) zero_le_one le_rfl fun r m => by
    have m : r.im < 0 := not_le.1 m
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, I_mul_re, I_mul_im, ofReal_re, ofReal_im]
    nlinarith
  rwa [one_pow, one_mul] at this
theorem w206136 (j : Fin a.m) : Tendsto (fun t : ℝ => ‖w495851 a (Pi.single j 1) x (I * (2 * t : ℝ))‖) atTop atTop := by
  obtain ⟨p, -, hp⟩ := w544199 a (Pi.single j 1) x
  have d : 0 < p.degree := not_le.1 fun h => w528074 a hx j (by
    have fix : ∀ s : ℝ, x = w277091 (s • w283547 (a.N j)) *ᵥ x := fun s => by_contra fun c => by
      have t := w018793 a (Pi.single j 1) hx s
      have e := w256488 hx t
      have e2 : ∀ ζ, ‖w495851 a (Pi.single j 1) x ζ‖ = v376252 D x := fun ζ => by
        rw [← w971189 a (Pi.single j 1), ← hp, ← hp, Polynomial.eq_C_of_degree_le_zero h]; simp
      rw [w115279] at t e
      rw [e2, e2, ← sq, mul_eq_right₀ (pow_pos (w820551 hx) 2).ne', w687699, div_eq_one_iff_eq
        (pow_ne_zero _ (norm_ne_zero_iff.2 (w392489 hx t.1))), mul_comm] at e
      exact ((v990159 D).2.2.2.1 x hx _ t.1 c).ne e
    have h1 := fix 1
    have h2 := fix (-1)
    simp only [w221752, smul_lie, lie_smul] at h1 h2
    linear_combination (norm := module) (2⁻¹ : ℝ) • h2 - (2⁻¹ : ℝ) • h1)
  simp only [← hp]
  exact p.tendsto_norm_atTop d (by
    simp only [norm_mul, norm_I, norm_real, one_mul]
    exact tendsto_norm_atTop_atTop.const_mul_atTop (by simp))

end w581521.w926680.H
