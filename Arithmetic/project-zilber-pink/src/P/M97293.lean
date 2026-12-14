import P.M40368
import P.M21137
import P.M92515

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w175273.R.C
open Matrix Complex w581521 w581521.H w581521.H.U w810138.w250134 w810138.w527224.w456837
open MvPolynomial (aeval eval monomial)
open w810138.F (v343061)
open w810138.w527224 (w688599 v132842)
open w228282.w642562 (w022064 ht w654877 w337852 w930260 w404009)
open scoped IntermediateField
attribute [local irreducible] w399838.A w299695.E
variable {D : w063846} (C : D.v410370) {ζ : ℂ}
theorem w003531 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w611673 : w383571) (hST : w907405) (w199738 : w810138.w527224.w642110) (w069827 : w810138.w527224.w026662) (hW : w930260) (w323232 : w404009) (w391106 : w160960) (w606828 : w334258)
    (aut : w810138.F.w781405) (w040329 : w840362) (w133764 : w170503 C) (z : w182391 C ζ) (m₀ m c₁ n : ℕ) (w277002 : m₀ ≤ w608293) (w747348 : m ≤ w608293) (w583709 : c₁ ≤ w608293) (w462446 : n ≤ w608293)
    (w833823 : ∃ c ≤ w399838.A 260 w608293, w837530.R.w228223 C ζ m n c) (w942729 : ∃ c ≤ w608293, w399838.H.w789735 C ζ m₀ c) : ∃ c ≤ w399838.A 261 w608293,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : v167553 C m) x (k : w870640) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : w377109 T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : v921748), w704127 I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z →
    w261936 D U (x false) → D.v547096 U N₀ v → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, w418758 f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    w806987 I ζ m₀ c₁ P x y 𝒬 → v721114 D (x false) (X ^ c) ∨ w654877 k 𝒬 (ht y / X + X ^ c) := by
  classical
  obtain ⟨c2, w105579, w833823⟩ := w833823
  obtain ⟨w915672, w358612, hH⟩ := w838629 w606828 aut D C ζ z m n
  obtain ⟨w383179, w343697, w611673⟩ := w399838.H.w220504 (w611673 n w608293 w774495 w462446)
  obtain ⟨w550517, w330112, w942729⟩ := w942729
  obtain ⟨w548892, w622047, h7⟩ := w299695.w086616.ex <| (((w299695.w086616.v011996.add (w299695.w086616.v011996.pow w550517)).pow c₁).add (w299695.w086616.v011996.pow w550517)).add
    ((w299695.w086616.const m).add ((w299695.w086616.const 2).mul ((w299695.w086616.const m₀).mul (w299695.w086616.v011996.pow w550517))))
  obtain ⟨c, q, hc⟩ := w399838.w693945.v687841 (i := 261) (w399838.H.w220504 (w594801 n c2 (w915672 + 1) 3 w383179 w548892 (w399838.A 260 w608293) (w399838.w693945.w641148 w774495) (w399838.w693945.v381367 w462446) w105579 (w399838.w693945.w220534 w774495 (by omega))
    (w399838.w693945.w220534 w774495 (by decide)) (w399838.w693945.up w343697) (by
      subst w622047
      exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 hd w512847 w437290 hpr w390683 rel hQ => ?_⟩
  clear q w105579 w358612 w343697 w330112 w622047 w277002 w747348 w583709 w462446
  have w468464 := hd.two
  have w009678 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X w468464 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases w833823 L I x _ X Z T ξ ev N U N₀ v (w413455 n c2 X) hd (w009678.trans w512847) w437290 hpr with h | ⟨J, w219439, w513829, w485398, w217272, w285842, hl⟩
  · exact .inl (w259692 h (by exact_mod_cast w009678))
  right
  have w505485 : X ≤ w387513 n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, w545725, w369714, w900349, ⟨Λ⟩⟩ := w942729 (w387513 n c2 X) w219439 (w468464.trans w505485) w217272
    (w285842.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (w468464.trans w505485)
  replace hc := fun N => hc X w468464 _ N le_rfl
  beta_reduce at h7
  generalize w387513 n c2 X ^ w550517 = Y at w369714 Λ h7
  generalize w387513 n c2 X ^ w548892 = b at h7 hc
  obtain ⟨w, hw, G, w521630, O, hd', ok, hto, sep, w628036, hex, hB⟩ := hl m₀ l Y Λ lp w900349 (by omega)
  obtain ⟨M, M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  obtain ⟨v', hM⟩ := hM w (w176262 C w040329 (fun σ u m => w133764 σ _ u U N₀ v m w437290 hpr) hw)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ w387513 n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z w521630 N m₀ l Y Λ G hd'.mod w468464 ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have w314287 : 0 < Module.finrank (v436134 T) (G.K T ξ) := Module.finrank_pos
  have w492572 : 0 < (X + b) ^ (w915672 + 1) := pow_pos (by omega) _
  have w352017 : X + b ≤ (X + b) ^ (w915672 + 1) := Nat.le_self_pow (by omega) _
  have w926680 : (X + Y) ^ w915672 ≤ (X + b) ^ (w915672 + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (v436134 T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have w582664 := IntermediateField.subset_adjoin (v436134 T) (E := L)
  obtain ⟨ψ, w155750, hψ, w240374⟩ := w611673 L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (w915672 + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (w582664 _ ⟨.inl i, rfl⟩), (un _ Y _).1 (w582664 _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (w582664 _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (w582664 _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (w582664 _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (w582664 _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono w926680 (pow_le_pow_right₀ one_le_two w926680)) w513829 w485398 sep w628036 sat (w514484 w314287 w492572 hBc)
  clear hc w352017 w926680
  have w795580 : v957260 T (ψ : L) ≤ Module.finrank (v436134 T) (G.K T ξ) := w242273 _ ψ
  generalize Module.finrank (v436134 T) (G.K T ξ) = N₁ at hF w314287 hψ w240374 w795580
  generalize (X + b) ^ (w915672 + 1) = W at hF w492572 hψ w240374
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
  have w141454 : 0 < X * D := Nat.mul_pos (by omega) w109557
  have p0 : 0 < N * M := Nat.mul_pos hd'.mod.pos M0
  refine w322135 (w359202 hW ((hW k).2.1 _ p0) (w323232 k (Fin m) y (y I.z) (val w521630 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le w971503 (one_le_pow₀ one_le_two)) (Nat.mul_pos w141454 (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · intro w848696 hp q hn
    obtain ⟨w961203, wz⟩ := hQ.1 w848696 q
    have u : ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = w848696.comap (algebraMap k ℂ) →
        ∀ a : ℕ, a ∣ N * M → O'.valuation (a : ℂ) = 1 := by
      rintro O' e a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (N * M : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← w559312, e, w559312, map_natCast] at this
    refine ⟨wz, fun O' e => ?_⟩
    have w641026 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ w961203 i)
    have w753680 := u O' e N (Dvd.intro _ rfl)
    obtain ⟨F, _, le, hE⟩ := w948686 w391106 hd'.mod ok hto w753680 (fun f a => rel f (a.mono w390683 (pow_le_pow_right₀ one_le_two w390683))) _
      (hM w848696 O' q hp (u w848696 rfl M (Dvd.intro_left _ rfl)) e)
    refine w199738 m n L _ X Z T ξ w521630 N I.z Q F O O' ψ _ hd'.mod hT (le (w582664 _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 w628036 w753680 w641026
      fun σ h1 h2 => w240374 _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
    simpa [w059768] using (w475558 w628036 σ (MvPolynomial.X i)).1
  have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w463900 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) w079641
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 w141454
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := w997000 (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    (b := (E + X * D : ℕ)) a1 a2 (Nat.cast_nonneg _) (by
      rw [Nat.cast_mul (X * D) X, mul_div_cancel₀ _ (by positivity)]; linarith)
  have w624511 := w816603 (a := X + b) p0 (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have w886459 : ((E + X * D : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have := Nat.le_mul_of_pos_left (E + X * D) (show 0 < X by omega)
    have : E + X * D + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem w621749 (h2 : w770768) (w611673 : w383571) (hST : w907405) (w443249 : w810138.w527224.w731722) (w199738 : w810138.w527224.w642110) (w069827 : w810138.w527224.w026662) (w391106 : w160960) (w606828 : w334258)
    (aut : w810138.F.w781405) (w924829 : F.w311857) (hW : w930260) (w323232 : w404009) (w040329 : w840362) (w833823 : w837530.R.w788443) : w837530.R.w891636 := by
  intro D K ζ w608293 m₀ m c₁ w684624 w133764 w277002 w747348 w583709 w942729
  have w774495 := w684624.w833574.w641148
  choose! cn hC w621878 using fun n (h : n < m) => w003531 K w774495 w611673 hST w199738 w069827 hW w323232 w391106 w606828 aut w040329 w133764 w684624.w882505 m₀ m c₁ n w277002 w747348 w583709 (h.le.trans w747348)
    (w833823 D K ζ w608293 m n w684624 w747348 (h.le.trans w747348)) w942729
  obtain ⟨c1, w087246, hR⟩ := w983445 K w774495 w443249 m w747348 (le_self_add.trans w684624.w684624.2.1)
  obtain ⟨C, q, w821773, hC⟩ : ∃ C ≤ w399838.A 261 w608293, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, w399838.w693945.up w087246, hC⟩
  obtain ⟨C', q', h2⟩ := w399838.w693945.v687841 (i := 266) (w399838.H.w220504 (h2 m C _ (w399838.w693945.w641148 w774495) (w399838.w693945.v381367 w747348) q))
  refine ⟨C' * (C + 1), by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun I x k _ y P 𝒬 hat his hz w260135 hQ => ?_⟩
  obtain ⟨U, N, v, w437290, hpr⟩ := w109832 w924829 (hat.2 false).1
  have h0 := w552000 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) w260135 with ⟨G, Q, w400965, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, w390683, w763171, mod, w157548⟩
  · right
    have w979360 : 0 < G.natAbs := Int.natAbs_pos.2 w400965
    refine w322135 ((hW k).2.1 _ w979360) (fun O q => ?_) ?_
    · obtain ⟨w961203, wz⟩ := hQ.1 O q
      have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (w713358 O w961203 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;>
        simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using a2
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
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod w468464 (up _ w821773)
  rcases w621878 n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 ⟨w468464, mod, w157548, hat, r2 (w761815 (algebraMap k ℂ) his w390683)⟩
    (up _ (hC n nm)) w437290 hpr w390683 r1 hQ with h | h
  · exact .inl (w259692 h top)
  · exact .inr (w322135 h (fun _ h => h) (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 w390683)) top))
theorem w821311 (hW : w930260) (cls : w837530.R.w891636) (s1 : w837530.R.w422527 true) (s2 : w837530.R.w422527 false) : w837530.R.w289185 := by
  intro S D ζ w608293 m₀ w684624 w133764 w277002 w942729
  have w774495 := w684624.w833574.w641148
  choose m c w693447 qc sp using fun t => (show w837530.R.w422527 t by cases t; exacts [s2, s1]) D _ ζ w684624.w882505 m₀ w608293 w684624.w684624 w277002
  choose e w745872 he using fun t => w399838.w693945.v687841 (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (w684624.up (w399838.w693945.v381367 le_rfl)) w133764 (w399838.w693945.v381367 w277002) (w693447 t) (qc t) (w399838.w693945.w702372 w942729))
  choose d w914363 hd using fun t => w299695.w086616.ex <| ((w299695.w086616.v011996.pow (c t)).add (w299695.w086616.const 1)).add
    (((w299695.w086616.v011996.pow (c t)).pow 2).mul ((((w299695.w086616.v011996.pow (c t)).pow 3).mul w299695.w086616.v011996).pow (e t)))
  replace w914363 : ∀ t, d t ≤ w399838.A 340 w608293 := fun t => by
    rw [w914363]
    have := qc t
    have := w745872 t
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := w914363 true
    have := w914363 false
    exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495,
    fun A hA y y' k _ ξ pt hy' => or_iff_not_imp_left.2 fun w131407 => ?_⟩
  have w512593 := w552000 ξ
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two hA 3
    nlinarith⟩
  have w260135 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key : ∀ t : Bool, w654877 k (fun O => (w839332 (S.C D) y O ↔ ¬ t) ∧ (t → w337852 (w022064 ((S.C D).θ 3 y)) (w022064 ((S.C D).θ 3 y')) O ∧
      y' ∉ w059429 (D.w499190 3) {y})) (2 * (ht ξ / P) + A ^ (4 * (d false + d true))) := fun t => by
    obtain ⟨ℱ, f1, f2, w207706⟩ := sp t y y' k ξ P pt hy' w260135
    have hd := hd t P w260135
    have w413276 : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at f2 w207706
    beta_reduce at hd
    generalize P ^ c t = Q at f1 f2 w207706 hd w413276
    have u1 : P ≤ Q ^ 3 * P := Nat.le_mul_of_pos_left P (pow_pos w413276 3)
    have w780697 : Q ≤ Q ^ 3 * P := (Nat.le_self_pow (by omega) Q).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hd' : (Q : ℝ) + 1 + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have w565278 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 w413276
    have w904834 : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ w565278
    have w579066 : (0 : ℝ) ≤ ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by positivity
    have o := (hW k).1 v921748 ℱ (fun q => q) (fun _ => Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t))
      (fun O => ∃ q ∈ ℱ, q O) (fun q hq => by
        obtain ⟨I, x, k', _, η, le, rfl, w747348, w583709, w462446, w810668, w623347⟩ := w207706 q hq
        refine ((hW k).2.2.2 k' q _ Q le).2 w462446 (w322135 ((he t I x k' η _ q w747348 (w623347 _ w780697).1 w583709 (w260135.trans u1)
          (w623347 _ w780697).2).resolve_left fun h => w131407 (w259692 h ?_)) (fun _ h => h) (by gcongr))
        rw [pow_succ A]; nlinarith [top t, mul_le_mul_of_nonneg_right w904834 w579066]) fun _ _ h => h
    refine w322135 (w359202 hW o f2 fun O _ a b => ⟨a.1, a.2, fun q hq h => b ⟨q, hq, h⟩⟩) (fun _ h => h) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 f1)
      (show 0 ≤ (Q : ℝ) * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t) by positivity)
    have e1 : (Q : ℝ) * (Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t)) =
        ht ξ / P + 1 / P + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by
      generalize ((Q ^ 3 * P : ℕ) : ℝ) ^ e t = w
      push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    linarith [top t]
  have w694113 : 4 * (ht ξ / P) ≤ ht ξ / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  refine w322135 (w359202 hW (key false) (key true) fun O _ a b => ?_) (fun _ h => h) (by rw [pow_succ A]; nlinarith)
  have nb : ¬ w839332 (S.C D) y O := fun h => b ⟨by simpa using h, by simp⟩
  exact ⟨by simpa using nb, fun _ => Or.resolve_left a nb⟩
end w175273.R.C
