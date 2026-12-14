module
public import P.M41613
public import P.M35996
public import P.M88644
public import P.M83746

@[expose] public section

noncomputable section
namespace w439130.w534333
open MvPolynomial w439130.V w439130.V.w618655 w439130.v875870 w439130.w056610.w637777

namespace w413123

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem w713358 {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : w032380 O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem w987543 {O : ValuationSubring K} {z : Fin n → K} (hz : w032380 O z) {s : K} (hs : s ∈ ring z) :
    s ∈ O := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz.2 j
  | algebraMap q => rw [eq_ratCast]; exact hz.1 q
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem w619227 {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    {p : Polynomial R} (hp : p.Monic) {b : K} (he : p.eval₂ φ b = 0) : b ∈ O := by
  let f : R →+* O := φ.codRestrict O hφ
  have hf : (algebraMap O K).comp f = φ := RingHom.ext fun _ => rfl
  have hint : IsIntegral O b := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact he⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

theorem w916673 {O : ValuationSubring K} {z : Fin n → K} (hz : w032380 O z) {b : K}
    (hb : IsIntegral (ring z) b) : b ∈ O := by
  obtain ⟨p, hp, he⟩ := hb
  exact w619227 (algebraMap (ring z) K) (fun r => w987543 hz r.2) hp he

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem w583184 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem v201910 {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : w513250 D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [pderiv_X_self]
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem w544097 {h : ℕ} {c : MvPolynomial (Fin n) ℤ} (i : Fin n) (hc : v992012 h c) :
    v992012 h (modMonomial c (Finsupp.single i 1)) := by
  have hcoeff : ∀ m ∈ (modMonomial c (Finsupp.single i 1)).support,
      (modMonomial c (Finsupp.single i 1)).coeff m = c.coeff m := by
    intro m hm
    rw [mem_support_iff] at hm
    by_cases hle : Finsupp.single i 1 ≤ m
    · exact absurd (coeff_modMonomial_of_le _ hle) hm
    · exact coeff_modMonomial_of_not_le _ hle
  have hsub : (modMonomial c (Finsupp.single i 1)).support ⊆ c.support := by
    intro m hm
    have := hcoeff m hm
    rw [mem_support_iff] at hm ⊢
    rwa [← this]
  refine ⟨(Finset.sup_mono hsub).trans hc.1, le_trans ?_ hc.2⟩
  rw [Finset.sum_congr rfl fun m hm => congrArg Int.natAbs (hcoeff m hm)]
  exact Finset.sum_le_sum_of_subset hsub

theorem w893516 (c : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    i ∉ (modMonomial c (Finsupp.single i 1)).vars := by
  rw [mem_vars]
  rintro ⟨d, hd, hi⟩
  rw [mem_support_iff] at hd
  apply hd
  apply coeff_modMonomial_of_le
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

def w328027 (z : Fin n → K) (hz : AlgebraicIndependent ℚ z) : w198150 :=
  { K := K, τ := Fin n, y := z, indep := hz }

theorem w254019 (z : Fin n → K) (l : Fin n) : w854558 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, w081924, -⟩ :=
    w951798 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, w081924 (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

variable {G : ℕ → ℕ}

theorem w297648 (hL : v074912.v602443 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {b : ℕ} (hb : 2 ≤ b)
    {c : MvPolynomial (Fin n) ℤ} (hc : v992012 b c) : w854558 (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := w951798 (Fin n) (Fin n) b b 0 0
  have h1 : v992012 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  exact (hL.2.1 (w328027 z hz) b (Fin n)).1 z (aeval z c) (fun l => w968506 hb (w254019 z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩

theorem w364375 (hL : v074912.v602443 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {B : ℕ} (hB : 2 ≤ B) {y x : K}
    (hy : w854558 B z y) (hx : w913216 B (fun o : Option (Fin n) => o.elim y z) x) : w854558 (G B) z x := by
  refine (hL.2.1 (w328027 z hz) B (Option (Fin n))).1 _ x (fun l => ?_) hx
  cases l with
  | none => exact hy
  | some j => exact w968506 hB (w254019 z j)

theorem w624926 (hG : w767388 G) (hL : v074912.v602443 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n)
    {b : ℕ} {x : K} (hx : w854558 b z x) : w854558 (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, w336925, -⟩ := hL.1 (w328027 z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hL.1 (w328027 z hz) (G b) (z i) (z i) (w336925 i) (w336925 i)
  have hb : b ≤ G (G b) := (hG.v269580 b).le.trans (hG.1 (hG.v269580 b).le)
  obtain ⟨-, hmul, -⟩ := hL.1 (w328027 z hz) (G (G b)) x (z i)⁻¹ (w968506 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem w367120 (hG : w767388 G) (hL : v074912.v602443 G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z)
    (i : Fin n) {b : ℕ} {x : K} (hx : w854558 b z x) : w854558 (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, w336925, -⟩ := hL.1 (w328027 z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hL.1 (w328027 z hz) (G b) (z i) x⁻¹ (w336925 i) hinv
  rw [div_eq_mul_inv]
  exact w968506 (hG.1 (hG.v269580 (G b)).le) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem w486626 (hG : w767388 G) (hL : v074912.v602443 G) (hz : AlgebraicIndependent ℚ z) (hD : w513250 D z) {b : ℕ}
    (w254445 : ∀ x ∈ O, w854558 (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : w854558 b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have w538510 : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _ (w583184 hxv (w254445 _ hu (w367120 hG hL hz i hx) i))
      (w583184 hu1 (w254445 x w538510 (w968506 (hG.w016201 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem w844865 (hG : w767388 G) (hL : v074912.v602443 G) (w045178 : w726879) (hz : AlgebraicIndependent ℚ z)
    (hD : w513250 D z) (hc : w032380 O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (w254445 : ∀ x ∈ O, w854558 (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : w424561 h O z i := by
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra w713276
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (w713358 hc (modMonomial c (Finsupp.single i 1)))) w713276
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, w710571, hpd⟩ := w045178 K O n h z _ hc hr0 (w544097 i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact w893516 c j hj
    have hx : w854558 (G (h * h + h + 2)) z (aeval z p) :=
      w297648 hL hz (by omega) (w586498 (by omega) hp)
    have hq := w486626 (i := i) hG hL hz hD w254445 w710571 hx
    have hd := w254445 _ hq (w624926 hG hL hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← v201910 hD j p, heq] at hpd
    exact (w583184 hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by rw [hr1]; exact w583184 hi (w713358 hc _)), hr1]

theorem w241991 (w617340 : v668093) {O' : ValuationSubring K} (hz : AlgebraicIndependent ℚ z) {h : ℕ}
    (w925849 : w424561 h O z i) (hc' : w032380 O' z)
    (w494166 : ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1) {a : K} (ha : a ∈ O)
    (hsize : w854558 h z a) : a ∈ O' := by
  obtain ⟨b, hb, hba, hb1⟩ := w617340 K O n h z i a hz w925849 hsize ha
  have w489760 := w494166 b hb hb1
  have w055743 : b ≠ 0 := by rintro rfl; simp at hb1
  have w804725 : b⁻¹ ∈ O' := by rw [← O'.valuation_le_one_iff, map_inv₀, w489760, inv_one]
  have hab : a = b * a * b⁻¹ := by field_simp
  rw [hab]
  exact mul_mem (w916673 hc' hba) w804725

end w413123

open w413123 in
theorem w666656 : w413123 := by
  intro w991390 w045178 w617340 w230038 w147444 hAD w644306 w375064 G G' w922230 hL w319278 g K _ _ O n z D i w477261 hD hc hi w254445
  have hG : w767388 G := w922230.1
  have hz : AlgebraicIndependent ℚ z := w477261.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have w220534 : ∀ {c m : ℕ}, c ≤ 1000 → 2 ≤ m → c ≤ G^[m] g := fun hc hm =>
    hG.up (hc.trans (hG.w397981 g)) hm
  have w606573 : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.w324033 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, w854558 (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => w254445 x hx (w968506 (w922230.le le_rfl hm) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := w319278 g K n z w477261
  have w374238 := fun k => w375064 K n (G g) k z D i y W hD hgen hW
  have w688451 : 2 ≤ G g := (hG.w188650 g).trans' (by omega)
  have h4 : 4 * G g ≤ G^[5] g := hG.v904578 (w220534 (by norm_num) (by norm_num)) (w606573 (m := 1) (m' := 4) (by norm_num))
  have hN : G (4 * G g) ≤ G^[6] g := hG.v073861 h4
  have hde : w854558 (G (4 * G g)) z (w492717 z y W.derivative) :=
    w364375 hL hz (by omega) (w968506 (by omega) hy) (w374238 0).2
  have w197245 : ∀ k ≤ G (4 * G g) + 1, w854558 (G^[11] g) z ((D i)^[k] y) := by
    intro k hk
    have h2 : G (4 * G g) + 2 ≤ G^[7] g := hG.v707039 hN (w220534 (by norm_num) (by norm_num))
    have ha : G g + (k + 1) ≤ G^[8] g := hG.v707039 (w606573 (m := 1) (m' := 7) (by norm_num)) (by omega)
    have w773225 : (G g + k + 1) ^ 3 ≤ G^[9] g := hG.v049081 (by omega) (w220534 (by norm_num) (by norm_num))
    have hB : 30 * (G g + k + 1) ^ 3 ≤ G^[10] g := hG.v904578 (w220534 (by norm_num) (by norm_num)) w773225
    have hle : G g + k + 1 ≤ (G g + k + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact w968506 (hG.v073861 hB)
      (w364375 hL hz (by omega) (w968506 (by omega) hy) (w374238 k).1)
  have w378092 : G^[3] (G (G^[11] g * G^[11] g + G^[11] g + 2)) ≤ G^[17] g := by
    have h1 : G^[11] g * G^[11] g ≤ G^[12] g := hG.v904578 le_rfl le_rfl
    have h2 : G^[11] g + 2 ≤ G^[12] g := hG.v707039 le_rfl (w220534 (by norm_num) (by norm_num))
    have h3 : G^[11] g * G^[11] g + (G^[11] g + 2) ≤ G^[13] g := hG.v707039 h1 h2
    have h5 : G^[11] g * G^[11] g + G^[11] g + 2 ≤ G^[13] g := by omega
    exact hG.w907279 3 (hG.v073861 h5)
  have w749017 : w424561 (G^[11] g) O z i :=
    w844865 hG hL w045178 hz hD hc hi fun x hx hs => star 17 (by norm_num) x hx (w968506 w378092 hs)
  obtain ⟨O', w665370, hunit⟩ := w147444 K O n z i hz hc hi
  have hc' : w032380 O' z := (w665370 0).1
  have step : ∀ a ∈ O, w854558 (G^[11] g) z a → a ∈ O' := fun a ha hs =>
    w241991 w617340 hz w749017 hc' hunit ha hs
  have w598112 : y ∈ O := w619227 (aeval z).toRingHom (fun r => w713358 hc r) hgen.1
    (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have w092882 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact w598112
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 11 (by norm_num) _ (ih (by omega)) (w197245 k (by omega)) i
  have w790443 : y ∈ O' := step y w598112 (w968506 (w606573 (m := 1) (by norm_num)) hy)
  have w953223 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    w413123.eval₂_mem (aeval z).toRingHom (fun r => w713358 hc' r) W.derivative w790443
  have hquot := (w230038 K O' n (G (4 * G g)) z i _ hz (w665370 _) hde hgen.2.2.1).1 w953223
  refine ⟨O', hAD K O' n z i hzi w665370,
    w644306 K O' n (G (4 * G g)) z D i y W ((w991390 K n z).1 g w477261) hD w665370 hgen hquot
      (fun k hk => step _ (w092882 k hk) (w197245 k hk)),
    fun x hx => ⟨fun w538510 => step x w538510 (w968506 (hG.w016201 11 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := w486626 hG hL hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (w968506 (w606573 (by norm_num)) (w624926 hG hL hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact w583184 (w665370 0).2.1 hq'

end w439130.w534333
