import P.M36957
import P.M14735
import P.M18356

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.K
open Matrix Complex w810138 w810138.w527224.w456837 MvPolynomial
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224.I (w791833)
variable {g r M m : ℕ}

theorem w404916 {𝔲 : Sub r} {Y Y' : ℝ} {B B' : ℕ} {T T' : w300491 (g + r)} {t : w642718 g r M} (h : v426013 𝔲 Y B T T' t)
    (hY : Y ≤ Y') (hB : B ≤ B') : v426013 𝔲 Y' B' T T' t := by
  rcases t with a | a
  · obtain ⟨⟨q, N, h1, h2⟩, 𝔫, a1, a2, ⟨γ, w747348, w583709⟩, a3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, 𝔫, a1, a2, ⟨γ, w747348, w583709.trans (Submodule.span_mono fun A ⟨c1, B₀, c2, w915672⟩ =>
      ⟨c1, B₀, fun i j => (c2 i j).trans (by exact_mod_cast hB), w915672⟩)⟩, a3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

theorem w584219 {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {I : w611616 g r M m} {C C' X X' : ℕ}
    {ξ : Fin m → E} {t : w642718 g r M} (h : Is I C X ξ t) (hC : C' ≤ C) (hX : X ≤ X') :
    Is I C' X' (fun i => φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using congrArg φ h2
    · simpa using congrArg φ h3
    · simpa using congrArg φ h4
    · simpa using congrArg φ (h5 c)
  · obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869, w004267, N₀, h0⟩ := h
    refine ⟨h1, h2, fun c => (h3 c).trans hX, congrArg φ h4, fun c => congrArg φ (h5 c), fun c hc => ?_,
      fun c hc => ⟨?_, ?_⟩, w376869, w004267, N₀, fun c hc =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hC) (abs_nonneg _)).trans (h0 c hc)⟩
    · simpa using congrArg φ (w911673 c hc)
    · simpa using congrArg φ (h7 c hc).1
    · simpa using congrArg φ (h7 c hc).2

theorem w803665 (h : w810138.w527224.w243048) (g r M m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : w611616 g r M m) t, v827334 S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, H⟩ := h m
  obtain ⟨c', hc⟩ := ((w497977.v011996.add (w497977.const (Fintype.card (w247873 g r M) + 1))).pow c)
  refine ⟨c', fun σ _ L _ _ _ S C X Z T ξ ev N I t h w838305 w512847 => ?_⟩
  obtain ⟨Y, w223984, w501625⟩ : ∃ Y, Y = X + (Fintype.card (w247873 g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X w838305).trans w512847⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, w418758 f D B → w418758 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) w501625 _ (((p.mono d le_rfl).v121055 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := w418758.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (w791833 T I.u)) w418758.v122109 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (w791833 T I.u')) w418758.v122109 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).v121055 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).v121055 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨w087246, w105579, w358612, h1, h2, h3, h4, q⟩
    refine ⟨w087246, w105579, w358612, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (w418758.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := w358612 c
      have := w358612 (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) w418758.v122109 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

theorem w322135 {k : w870640} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ} (h : w654877 k P s)
    (h1 : ∀ O, Q O → P O) (h2 : s ≤ t) : w654877 k Q t := fun S hS =>
  (h S fun v w573381 => (hS v w573381).imp fun O a => ⟨h1 O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem w359202 (hW : w930260) {k : w870640} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ} (h : w654877 k P s)
    (h' : w654877 k P' s') (h1 : ∀ O, Q O → ¬ P O → P' O) : w654877 k Q (s + s') := by
  simpa using (hW k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b s s') Q
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => by
      by_cases p : P O
      exacts [⟨true, Finset.mem_univ _, p⟩, ⟨false, Finset.mem_univ _, h1 O q p⟩]

theorem w552000 {k : w870640} [NumberField k] {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun i _ => by rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _)
    (Nat.cast_nonneg _)

def w763547 (n c X : ℕ) : ℕ := X ^ c * (w971688 n X * (n + 4 + (X ^ c + 1) * w971688 n X) ^ n) + 1
def w188252 (n c X : ℕ) : ℕ := (X + w763547 n c X) ^ c + X ^ c + X
def w983202 (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (w864189 n c' X W N + 1) +
  (w864189 n c' X W N + X * ((n + 3) * (N * W)) + 2 * X + l) + X ^ c

theorem w513195 (n c2 w915672 w383179 w550517 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ w188252 n c2 X ^ w550517 → N ≤ (X + l) ^ w915672 →
    w983202 n c2 w383179 X l ((X + l) ^ w915672) N ≤ X ^ c := by
  have hR : w497977 (w971688 n) := ((w497977.const _).mul w497977.v011996).mul w497977.v011996
  have hK : w497977 (w763547 n c2) := ((w497977.v011996.pow c2).mul (hR.mul (((w497977.const (n + 4)).add
    (((w497977.v011996.pow c2).add (w497977.const 1)).mul hR)).pow n))).add (w497977.const 1)
  have hY : w497977 (w188252 n c2) := (((w497977.v011996.add hK).pow c2).add (w497977.v011996.pow c2)).add w497977.v011996
  have hl : w497977 fun X => w188252 n c2 X ^ w550517 := hY.pow w550517
  have hW := (w497977.v011996.add hl).pow w915672
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (w497977.const 2)).pow w383179
  have hD := (w497977.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hc⟩ := (((hW.mul hD).add (hW.mul (hE.add (w497977.const 1)))).add
    (((hE.add (w497977.v011996.mul hD)).add ((w497977.const 2).mul w497977.v011996)).add hl)).add (w497977.v011996.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ w915672 ≤ (X + w188252 n c2 X ^ w550517) ^ w915672 := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ w915672 = W at h4
  unfold w983202 w864189
  beta_reduce
  gcongr

theorem v537254 (w611673 : w250134.w092639) (hST : w250134.w907405) (w833823 : w083532) (hH : w867174) (w544482 : w167719) (w199738 : w810138.w527224.w642110) (w069827 : w810138.w527224.w026662)
    (w323232 : w404009) (hW : w930260) (hP : w810138.w527224.w687109) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M) : ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : w611616 g r M m) (c₀ : w529675 g M) (t : w642718 g r M)
    (T₁ T₂ : w300491 (g + r)) (𝔲 : Sub r) (k : w870640) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : w377109 T →+* ℂ) (N : ℕ), w063846 I C t (fun i => y i) X Z T ξ ev N → w588642 I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → w886607 𝔲 → Module.finrank ℚ (w902915 𝔲 T₁) = Module.finrank ℚ (w902915 𝔲 T₂) → v426013 𝔲 (X ^ c) B T₁ T₂ t ∨
    w654877 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → w902096 (l ^ n) (v549765 (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (w204465 (l ^ n) c₀ T₁)
          (w204465 (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, w833823⟩ := w833823 g r M m n lv
  obtain ⟨w915672, hH⟩ := hH g r M m n lv
  obtain ⟨w383179, w611673⟩ := w611673 n
  obtain ⟨w550517, hP⟩ := hP
  obtain ⟨c, hc⟩ := w513195 n c2 w915672 w383179 w550517
  refine ⟨C, c, fun X => ?_⟩
  obtain ⟨B₀, w833823⟩ := w833823 X
  refine ⟨B₀, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat w512847 MX w419095 rk => ?_⟩
  have w468464 := hd.two
  have w009678 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X w468464 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases w833823 L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (w763547 n c2 X) hd hat (w009678.trans w512847) w419095 rk with h | ⟨J, w219439, w513829, w485398, w217272, w285842, hl⟩
  · exact .inl (w404916 h (by exact_mod_cast w009678) le_rfl)
  right
  obtain ⟨l, lp, w545725, w369714, w900349⟩ := hP (w188252 n c2 X) w219439 (w468464.trans (Nat.le_add_left _ _)) w217272
    (w285842.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have w117843 : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) w545725
  obtain ⟨n₀, e, G, w521630, O, B, n0, hd', ok, hto, hU, sep, w628036, hBc, sat, hB⟩ := hl l lp w900349
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) w545725)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ w521630 N G l hd' odd ok
  obtain ⟨-, -, w501930, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ w521630 N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X w468464 l _ w369714 hN
  have w314287 : 0 < Module.finrank (v436134 T) (G.K l T ξ) := Module.finrank_pos
  have w492572 : 0 < (X + l) ^ w915672 := pow_pos (by omega) _
  have w548497 : X ^ w915672 ≤ (X + l) ^ w915672 := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, w155750, hψ, w240374⟩ := w611673 L T hd'.mod.basis κ x ((X + l) ^ w915672) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono w548497 (pow_le_pow_right₀ one_le_two w548497)) w513829 w485398 sep w628036 sat
    (w514484 w314287 w492572 hBc)
  have w795580 : w250134.v957260 T (ψ : L) ≤ Module.finrank (v436134 T) (G.K l T ξ) := w242273 _ ψ
  generalize Module.finrank (v436134 T) (G.K l T ξ) = N₁ at hF w314287 hψ w240374 w795580
  generalize (X + l) ^ w915672 = W at hF w492572 hψ w240374
  have w121947 : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have w717726 : N₁ * W * w971688 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold w971688; ring
  rw [w121947] at hψ
  change w357067 T (ψ : L) _ (2 ^ w864189 n w383179 X W N₁) at hψ
  rw [w717726] at w240374
  unfold w983202 at hF
  have w109557 : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ w240374 w109557
  generalize w864189 n w383179 X W N₁ = E at hF hψ
  have x0 : val w521630 (ψ : L) ≠ 0 := fun e => w155750 (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ w521630 ψ D E N₁ Z hd'.mod.indep hψ w795580 (by omega) (by omega) e))
  have z0 : val w521630 (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((w418758.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have w971503 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := w069827 m _ L _ X Z T ξ w521630 N ψ D _ hd'.mod w971503 hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have w141454 : 0 < X * D := Nat.mul_pos (by omega) w109557
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine w322135 (w359202 hW ((hW k).2.1 _ p0) (w323232 k (Fin m) y (y I.z) (val w521630 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le w971503 (one_le_pow₀ one_le_two)) (Nat.mul_pos w141454 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro w848696 ⟨w961203, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← w559312, e, w559312, map_natCast] at this
    have w641026 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ w961203 i)
    refine w199738 m n L _ X Z T ξ w521630 N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 w628036
      (u N ((Dvd.intro_left _ rfl).mul_right _)) w641026 fun σ h1 h2 => ?_
    exact w240374 _ ((hB σ h1).2 (w544482 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ w521630 N (l ^ n₀) _ G _ O' (w810138.w527224.v132842 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) w641026
      (hM O' e l n₀ lp w117843 n0 (u l (Dvd.intro_left _ rfl))) (w475558 w628036 σ) ((w559312 _ O _).2 h1) h2 (hB σ h1).1))
  have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w463900 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) w079641
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 w141454
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := w997000 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have w624511 := w816603 (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have w886459 : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith

theorem w724059 (pos : ∀ g M, Lw g M → 0 < M) : w252722 := by
  intro h2 w611673 hST w443249 w833823 hH w544482 w199738 w069827 w323232 hW hP g r M m lv
  choose w915899 cn w732326 w621878 using fun n => v537254 w611673 hST w833823 hH w544482 w199738 w069827 w323232 hW hP g r M m n lv (pos g M lv)
  obtain ⟨c1, hR⟩ := w803665 w443249 g r M m
  obtain ⟨C, w821773, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  obtain ⟨c, hc⟩ := (((w497977.v011996.add (w497977.const M)).add (w497977.const (2 * (g + r)))).pow C').pow (C + 1)
  refine ⟨(Finset.range m).sup w915899, c, fun P w260135 => ⟨(Finset.range m ×ˢ Finset.range ((P + M + 2 * (g + r)) ^ C' + 1)).sup
    fun p => w732326 p.1 p.2, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz w419095 rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P w260135
  have h0 := w552000 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, w400965, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, w390683, w763171, mod, w157548⟩
  · have w979360 : 0 < G.natAbs := Int.natAbs_pos.2 w400965
    refine .inr (w322135 ((hW k).2.1 _ w979360) (fun O ⟨w961203, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (w250134.w713358 O w961203 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := w816603 (a := P ^ c) w979360 (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have w468464 : 2 ≤ X := by omega
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left w763171 _)).trans hc
  rcases w621878 n X L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨w468464, mod, w157548, hR _ L _ _ X _ T ξ ev N' I t mod w468464 (up _ w821773)
    (w584219 (algebraMap k ℂ) his (Finset.le_sup (f := w915899) (Finset.mem_range.2 nm)) (by omega)), z0⟩ hat
    (up _ (hC n nm)) (by omega) w419095 rk with h | h
  · exact .inl (w404916 h top (Finset.le_sup (f := fun p : ℕ × ℕ => w732326 p.1 p.2) (b := (n, X))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 nm, Finset.mem_range.2 (Nat.lt_succ_of_le w763171)⟩)))
  · exact .inr (w322135 h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt w390683 hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))

theorem w651982 {g M : ℕ} (h : Lw g M) : 0 < M := by
  obtain ⟨c, 𝒯, G, -⟩ := h.2.1 g (.inl rfl)
  exact G.w441847.1

theorem w066009 : w252722 := w724059 fun _ _ => w651982

end w228282.w642562.K
