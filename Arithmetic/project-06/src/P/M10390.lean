module
public import P.M89751
public import P.M90049
public import P.M82876

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 MvPolynomial w439130.V w439130.V.w618655 w439130.V.w052580 w439130.v875870 w439130.w534333 w439130.w056610.w637777

namespace w413123

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem w188650 (hG : w733139 a G) (i b : ℕ) : a + G^[i] b + 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.v707039 _

theorem w297648 (hG : w733139 a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {b : ℕ}
    (hb : 2 ≤ b) {c : MvPolynomial (Fin n) ℤ} (hc : v992012 b c) : w854558 (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := w951798 (Fin n) (Fin n) b b 0 0
  have h1 : v992012 b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  refine (hG.field K n z hz hn).quot b (Fin n) z (aeval z c) ?_
    (fun l => w968506 hb (w534333.w413123.w254019 z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩
  rw [Fintype.card_fin]
  exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))

theorem w364375 (hG : w733139 a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {B : ℕ}
    (hB : 2 ≤ B) {y x : K} (hy : w854558 B z y) (hx : w913216 B (fun o : Option (Fin n) => o.elim y z) x) :
    w854558 (G B) z x := by
  refine (hG.field K n z hz hn).quot B (Option (Fin n)) _ x ?_ (fun l => ?_) hx
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.add_le_add_right hn 1).trans ((by omega : a + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _))
  · cases l with
    | none => exact hy
    | some j => exact w968506 hB (w534333.w413123.w254019 z j)

theorem w624926 (hG : w733139 a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : w854558 b z x) : w854558 (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, w336925, -⟩ := hG.w496484 (w534333.w413123.w328027 z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hG.w496484 (w534333.w413123.w328027 z hz) (G b) (z i) (z i) (w336925 i) (w336925 i)
  have hb : b ≤ G (G b) := hG.w016201 2 b
  obtain ⟨-, hmul, -⟩ := hG.w496484 (w534333.w413123.w328027 z hz) (G (G b)) x (z i)⁻¹
    (w968506 hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem w367120 (hG : w733139 a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : w854558 b z x) : w854558 (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, w336925, -⟩ := hG.w496484 (w534333.w413123.w328027 z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hG.w496484 (w534333.w413123.w328027 z hz) (G b) (z i) x⁻¹ (w336925 i) hinv
  rw [div_eq_mul_inv]
  exact w968506 (hG.mono (hG.w016201 1 (G b))) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem w486626 (hG : w733139 a G) (hz : AlgebraicIndependent ℚ z) (hD : w513250 D z) {b : ℕ}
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
    Valuation.map_add_lt _
      (w534333.w413123.w583184 hxv (w254445 _ hu (w367120 hG hz i hx) i))
      (w534333.w413123.w583184 hu1 (w254445 x w538510 (w968506 (hG.w016201 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem w844865 (hG : w733139 a G) (w045178 : w726879) (hT : IsTranscendenceBasis ℚ z) (hn : n ≤ a)
    (hD : w513250 D z) (hc : w032380 O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (w254445 : ∀ x ∈ O, w854558 (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : w424561 h O z i := by
  have hz : AlgebraicIndependent ℚ z := hT.1
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra w713276
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (w534333.w413123.w713358 hc (modMonomial c (Finsupp.single i 1)))) w713276
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, w710571, hpd⟩ :=
      w045178 K O n h z _ hc hr0 (w534333.w413123.w544097 i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact w534333.w413123.w893516 c j hj
    have hx : w854558 (G (h * h + h + 2)) z (aeval z p) :=
      w297648 hG hT hn (by omega) (w586498 (by omega) hp)
    have hq := w486626 (i := i) hG hz hD w254445 w710571 hx
    have hd := w254445 _ hq (w624926 hG hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp [hz.ne_zero i]
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← w534333.w413123.v201910 hD j p, heq] at hpd
    exact (w534333.w413123.w583184 hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by
    rw [hr1]; exact w534333.w413123.w583184 hi (w534333.w413123.w713358 hc _)), hr1]

end w413123

open w439130.w777336.w413123 in
theorem w666656 : w413123 := by
  intro w045178 w617340 w230038 w147444 hAD w644306 w375064 a G G' w878374 w319278 g K _ _ O n z D i w477261 hD hc hi w254445
  have hG : w733139 a G := w878374.1
  have hT : IsTranscendenceBasis ℚ z := w477261.1
  have hn : n ≤ a := w477261.2.1
  have hz : AlgebraicIndependent ℚ z := hT.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have w606573 : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.w496146 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, w854558 (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => w254445 x hx (w968506 ((w606573 hm).trans (w878374.2 g)) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := w319278 g K n z w477261
  have w374238 := fun k => w375064 K n (G g) k z D i y W hD hgen hW
  have w688451 : 2 ≤ G g := (hG.v707039 g).trans' (by omega)
  have hg1 : G g ≤ a + G^[1] g := Nat.le_add_left _ _
  have h4 : 4 * G g ≤ G^[2] g := by
    have h : 4 * (G g * 0 + G g + 0 + 1) ≤ G^[2] g := hG.w522362 hg1 (Nat.zero_le _)
    omega
  have hN : G (4 * G g) ≤ G^[3] g := hG.v073861 h4
  have hde : w854558 (G (4 * G g)) z (w492717 z y W.derivative) :=
    w364375 hG hT hn (by omega) (w968506 (by omega) hy) (w374238 0).2
  have w197245 : ∀ k ≤ G (4 * G g) + 1, w854558 (G^[7] g) z ((D i)^[k] y) := by
    intro k hk
    have w341115 : a + G^[3] g + 2 ≤ G^[4] g := w188650 hG 3 g
    have w911272 : G g ≤ G^[4] g := w606573 (m := 1) (m' := 4) (by norm_num)
    have w504046 : G g ≤ a + G^[4] g := w911272.trans (Nat.le_add_left _ _)
    have w963490 : k + 1 ≤ a + G^[4] g := by omega
    have h5 : 4 * (G g * (k + 1) + G g + (k + 1) + 1) ≤ G^[5] g := hG.w522362 w504046 w963490
    have w911673 : (2 * (G g + k + 1)) ^ 4 ≤ G^[6] g := hG.v049081 (by omega)
    have w687945 : 30 * (G g + k + 1) ^ 3 ≤ (2 * (G g + k + 1)) ^ 4 := by
      have ht : 2 ≤ G g + k + 1 := by omega
      generalize G g + k + 1 = t at ht ⊢
      calc 30 * t ^ 3 ≤ 16 * t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * t) ^ 4 := by ring
    have h7 : G (30 * (G g + k + 1) ^ 3) ≤ G^[7] g := hG.v073861 (w687945.trans w911673)
    have hX : G g + k + 1 ≤ 30 * (G g + k + 1) ^ 3 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact w968506 h7 (w364375 hG hT hn (by omega) (w968506 (by omega) hy) (w374238 k).1)
  have w378092 : G^[3] (G (G^[7] g * G^[7] g + G^[7] g + 2)) ≤ G^[12] g := by
    have h1 : 4 * (G^[7] g * G^[7] g + G^[7] g + G^[7] g + 1) ≤ G^[8] g :=
      hG.w522362 (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have h2 : G (G^[7] g * G^[7] g + G^[7] g + 2) ≤ G^[9] g := hG.v073861 (by omega)
    have e : G^[3] (G^[9] g) = G^[12] g := (Function.iterate_add_apply G 3 9 g).symm
    exact (hG.mono.iterate 3 h2).trans e.le
  have w749017 : w424561 (G^[7] g) O z i :=
    w844865 hG w045178 hT hn hD hc hi fun x hx hs => star 12 (by norm_num) x hx (w968506 w378092 hs)
  obtain ⟨O', w665370, hunit⟩ := w147444 K O n z i hz hc hi
  have hc' : w032380 O' z := (w665370 0).1
  have step : ∀ a ∈ O, w854558 (G^[7] g) z a → a ∈ O' := fun a ha hs =>
    w534333.w413123.w241991 w617340 hz w749017 hc' hunit ha hs
  have w598112 : y ∈ O := w534333.w413123.w619227 (aeval z).toRingHom
    (fun r => w534333.w413123.w713358 hc r) hgen.1 (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have w092882 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact w598112
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 7 (by norm_num) _ (ih (by omega)) (w197245 k (by omega)) i
  have w290157 : G g ≤ G^[7] g := w606573 (m := 1) (by norm_num)
  have w790443 : y ∈ O' := step y w598112 (w968506 w290157 hy)
  have w953223 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    w534333.w413123.eval₂_mem (aeval z).toRingHom
      (fun r => w534333.w413123.w713358 hc' r) W.derivative w790443
  have hquot := (w230038 K O' n (G (4 * G g)) z i _ hz (w665370 _) hde hgen.2.2.1).1 w953223
  refine ⟨O', hAD K O' n z i hzi w665370,
    w644306 K O' n (G (4 * G g)) z D i y W hT hD w665370 hgen hquot (fun k hk => step _ (w092882 k hk) (w197245 k hk)),
    fun x hx => ⟨fun w538510 => step x w538510 (w968506 (hG.w016201 7 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := w486626 hG hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (w968506 (w606573 (by norm_num)) (w624926 hG hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact w534333.w413123.w583184 (w665370 0).2.1 hq'

end w439130.w777336
