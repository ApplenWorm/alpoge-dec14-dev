import P.M70006
set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w456837
open Matrix Complex
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w645496 (w870640 w231743 v489348)

def w971688 (n X : ℕ) : ℕ := (n + 3) * X * X
def w413455 (n c X : ℕ) : ℕ := c * (w971688 n X * (n + 4 + (X ^ c + 1) * w971688 n X) ^ n) + 1
def w387513 (n c X : ℕ) : ℕ := (X + w413455 n c X) ^ c + X ^ c + X
def w864189 (n c X W N : ℕ) : ℕ := (W + N + N * W + N * W * w971688 n X + 2) ^ c
def w461042 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (w864189 n c' X W N + 1) +
  (X * (w864189 n c' X W N + X * ((n + 3) * (N * W))) + X + l) + X ^ c

theorem w145815 (n c2 w915672 w905775 w383179 w550517 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ w387513 n c2 X ^ w550517 → N ≤ (X + l) ^ w905775 →
    w461042 n c2 w383179 X l ((X + l) ^ w915672) N ≤ X ^ c := by
  have hR : w497977 (w971688 n) := ((w497977.const _).mul w497977.v011996).mul w497977.v011996
  have hK : w497977 (w413455 n c2) := ((w497977.const _).mul (hR.mul (((w497977.const (n + 4)).add
    (((w497977.v011996.pow c2).add (w497977.const 1)).mul hR)).pow n))).add (w497977.const 1)
  have hY : w497977 (w387513 n c2) := (((w497977.v011996.add hK).pow c2).add (w497977.v011996.pow c2)).add w497977.v011996
  have hl : w497977 fun X => w387513 n c2 X ^ w550517 := hY.pow w550517
  have hW := (w497977.v011996.add hl).pow w915672
  have hN := (w497977.v011996.add hl).pow w905775
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR)).add (w497977.const 2)).pow w383179
  have hD := (w497977.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, hc⟩ := (((hN.mul hD).add (hN.mul (hE.add (w497977.const 1)))).add
    (((w497977.v011996.mul (hE.add (w497977.v011996.mul hD))).add w497977.v011996).add hl)).add (w497977.v011996.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + w387513 n c2 X ^ w550517) ^ w905775 := h2.trans (by gcongr)
  have h4 : (X + l) ^ w915672 ≤ (X + w387513 n c2 X ^ w550517) ^ w915672 := by gcongr
  generalize (X + l) ^ w915672 = W at h4
  unfold w461042 w864189
  beta_reduce
  gcongr

theorem w514484 {n c C R N W b : ℕ} (hN : 0 < N) (hW : 0 < W)
    (h : b * (c * (R * (n + 4 + (C + 1) * R) ^ n) + 1) ≤ c * N) :
    N * W * R * b * ((n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1) ^ n < N * (N * W) ^ (n + 1) := by
  have w109557 : 0 < N * W := Nat.mul_pos hN hW
  have h1 : (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + 1 ≤ N * W * (n + 4 + (C + 1) * R) := by
    have : N * W * (n + 4 + (C + 1) * R) = (n + 1) * (N * W) + 2 * N * W + (C + 1) * (N * W * R) + N * W := by ring
    omega
  have h2 : R * (n + 4 + (C + 1) * R) ^ n * b < N := by
    generalize R * (n + 4 + (C + 1) * R) ^ n = a at h ⊢
    by_contra hh
    have h3 := Nat.mul_le_mul_left c (not_lt.1 hh)
    have h4 : b * (c * a + 1) = c * (a * b) + b := by ring
    have : b = 0 := by omega
    subst this
    simp at hh
    omega
  calc _ ≤ N * W * R * b * (N * W * (n + 4 + (C + 1) * R)) ^ n := by gcongr
    _ = R * (n + 4 + (C + 1) * R) ^ n * b * (N * W) ^ (n + 1) := by rw [mul_pow (N * W), pow_succ (N * W)]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right h2 (pow_pos w109557 _)

theorem w997000 {a X s b h : ℝ} (ha : 1 ≤ a) (hX : 1 ≤ X) (hb : 0 ≤ b) (e : a * X * s ≤ b + a * h) :
    s ≤ h / X + b := by
  have w214124 : 0 < X := by linarith
  have h1 : 1 ≤ a * X := one_le_mul_of_one_le_of_one_le ha hX
  have h2 : a * X * (h / X + b) = a * h + a * X * b := by field_simp
  refine le_of_mul_le_mul_left ?_ (by linarith : 0 < a * X)
  rw [h2]
  nlinarith

theorem w242273 {K L : Type} [Field K] [Field L] [Algebra K L] (E : IntermediateField K L) [FiniteDimensional K E]
    (x : E) : (minpoly K (x : L)).natDegree ≤ Module.finrank K E := by
  rw [← IntermediateField.minpoly_eq]
  exact minpoly.natDegree_le x

theorem v537254 (w611673 : w250134.w092639) (hST : w250134.w907405) (w833823 : w249175) (hH : w805687) (hD : w969794) (w544482 : w818717) (w199738 : w642110) (w069827 : w026662)
    (w219397 : w895880) (hP : w687109) (g M m n : ℕ) (lv : v080436 g M) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : v167553 g M m) (c₀ : w529675 g M) (t : w568236 g M) (τ τ' : w300491 g) (k : w870640) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : w377109 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : w662671 g ℤ)
    (v' : ℕ → w662671 g ℤ) (𝒬 : Finset ℕ), w704127 I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    w261936 𝔥 τ → v547096 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → w902096 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (v482476 l c₀ τ) (v482476 l c₀ τ') O t) →
    v721114 τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, w833823⟩ := w833823 g M m n lv
  obtain ⟨w915672, hH⟩ := hH g M m n lv.1 (w833992 lv)
  obtain ⟨w905775, hD⟩ := hD g M m n lv
  obtain ⟨w383179, w611673⟩ := w611673 n
  obtain ⟨w550517, hP⟩ := hP
  obtain ⟨c, hc⟩ := w145815 n c2 w915672 w905775 w383179 w550517
  refine ⟨c, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd w512847 hz w437290 hpr hk hN₀ hQ => ?_⟩
  have w468464 := hd.two
  have w009678 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X w468464 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases w833823 L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (w413455 n c2 X) hd (w009678.trans w512847) w437290 hpr hN₀ with
    h | ⟨J, w219439, w513829, w485398, w217272, w285842, hl⟩
  · exact .inl (w920146 h (by exact_mod_cast w009678))
  right
  obtain ⟨l, lp, w545725, w369714, w900349⟩ := hP (w387513 n c2 X) w219439 (w468464.trans (Nat.le_add_left _ _)) w217272
    (w285842.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have w117843 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) w545725
  obtain ⟨G, w521630, O, hd', ok, hto, sep, w628036, hex, hB⟩ := hl l lp w900349
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) w545725)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ w521630 N l G hd'.mod w468464 odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ w521630 N l G hd'.mod w468464 lp.pos ok
  have hF := hc X w468464 l _ w369714 hN
  have w314287 : 0 < Module.finrank (v436134 T) (G.K T ξ) := Module.finrank_pos
  have w492572 : 0 < (X + l) ^ w915672 := pow_pos (by omega) _
  have w548497 : X ^ w915672 ≤ (X + l) ^ w915672 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, w155750, hψ, w240374⟩ := w611673 L T hd'.mod.basis κ x ((X + l) ^ w915672) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono w548497 (pow_le_pow_right₀ one_le_two w548497)) w513829 w485398 sep w628036 sat
    (w514484 w314287 w492572 hBc)
  have w795580 : w250134.v957260 T (ψ : L) ≤ Module.finrank (v436134 T) (G.K T ξ) := w242273 _ ψ
  generalize Module.finrank (v436134 T) (G.K T ξ) = N₁ at hF w314287 hψ w240374 w795580
  generalize (X + l) ^ w915672 = W at hF w492572 hψ w240374
  have w121947 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have w717726 : N₁ * W * w971688 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold w971688; ring
  rw [w121947] at hψ
  change w357067 T (ψ : L) _ (2 ^ w864189 n w383179 X W N₁) at hψ
  rw [w717726] at w240374
  unfold w461042 at hF
  have w109557 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ w240374 w109557
  generalize w864189 n w383179 X W N₁ = E at hF hψ
  have x0 : val w521630 (ψ : L) ≠ 0 := fun e => w155750 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ w521630 ψ D E N₁ Z hd'.mod.indep hψ w795580 (by omega) (by omega) e))
  have w971503 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w069827 m _ L _ X Z T ξ w521630 N ψ D _ hd'.mod w971503 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := w219397 k (Fin m) y (y I.z) (val w521630 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le w971503 (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, w069785⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, w961203, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (w559312 _ O' _).1 wp
      have w797555 : ¬ p ∣ N := fun h => w069785 (h.mul_right _)
      have w753680 := w867645 O' vp pp w797555
      have w986743 : O'.valuation (2 * N : ℂ) = 1 := by
        have := w867645 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) w797555
        simpa using this
      have hM' := hM O' rfl l lp w117843 (by rintro rfl; exact w069785 (Dvd.intro_left _ rfl))
      refine w199738 m n L _ X Z T ξ w521630 N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 w628036 w753680 w961203 fun σ h1 h2 => ?_
      exact w240374 _ (hB σ h1 (w544482 g M m n lv L I c₀ t τ τ' _ X Z T ξ w521630 N l G v (v' l) O' (v132842 O σ) hd' lp odd ok hto
        hz' w986743 w961203 hM' (w475558 w628036 σ) ((w559312 _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w463900 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) w079641
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := w997000 (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) w109557)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := w959417 (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have w624511 := w816603 (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have w886459 : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith

theorem w770283 : w875239 := by
  intro h2 w611673 hST w443249 w833823 hH hD w544482 w199738 w069827 w219397 hP g M m lv
  choose cn w621878 using fun n => v537254 w611673 hST w833823 hH hD w544482 w199738 w069827 w219397 hP g M m n lv
  obtain ⟨c1, hR⟩ := w443249 g M m
  obtain ⟨C, w821773, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz w437290 hpr w260135 hk hN hQ => ?_⟩
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) w260135 with ⟨G, Q, w400965, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, w390683, w763171, mod, w157548⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have w979360 : 0 < G.natAbs := Int.natAbs_pos.2 w400965
    have s1 := w959417 𝒬 w979360 fun p hp => by
      obtain ⟨pp, -, w, wp, w961203, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := w867645 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (w250134.w713358 w w961203 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := w816603 (a := P ^ C') w979360 (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have w624511 : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have w468464 : 2 ≤ X := w260135.trans w390683
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left w763171 _)
    exact_mod_cast this
  rcases w621878 n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨w468464, mod, w157548, hat, hR _ L _ X _ T ξ ev N' I t mod w468464 (up _ w821773) (w584219 (algebraMap k ℂ) his w390683)⟩
    (up _ (hC n nm)) hz w437290 hpr (hk.trans w390683) (hN.trans (Nat.pow_le_pow_right two_pos w390683)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, w961203, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, w961203, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt w390683 hl)⟩) with h | h
  · exact .inl (w920146 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 w390683)) top))
end w810138.w527224.w456837
