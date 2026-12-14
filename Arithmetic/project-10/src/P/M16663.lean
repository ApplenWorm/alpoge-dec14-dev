module
public import P.M93393

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.w738162
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.w966260.Core

namespace w187519

theorem w282860 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ}
    {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω γ) (h : γ ≤ γ') : Q ∈ w271546 p dep K ω γ' :=
  fun _ ha => le_trans (hQ ha) h

theorem v287395 {σ : Type} {κ κ' m : ℕ} {J : ℝ} {t : σ → ℚ} (h : v667774 κ m J t) (hκ : κ ≤ κ') :
    v667774 κ' m J t := by
  obtain ⟨H, hH, ⟨w795580, w734129⟩, w000881⟩ := h
  exact ⟨H, hH, ⟨w795580.trans hκ, w734129⟩, w000881⟩

theorem w844113 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) :
    (w294026 c x).comp (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom =
      w294026 c (fun i => x (e i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [w294026]
  · rintro (g | i) <;> simp [w294026]

theorem w423530 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w634623 c x Θ (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom) =
      w634623 c (fun i => x (e i)) Θ a := by
  rw [w634623, Polynomial.eval₂_map, w844113, w634623]

theorem w828788 {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (e : ι → ι') (x : ι' → S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (a.map (rename (Sum.map id e) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ ι') ℤ).toRingHom).map
      (w294026 c x) = a.map (w294026 c fun i => x (e i)) := by
  rw [Polynomial.map_map, w844113]

theorem w129192 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) : w634623 c x Θ 0 = 0 := by
  simp [w634623]

theorem w836545 {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : w294026 c (fun i => ((t i : ℚ) : L)) P = ((w294026 c t P : ℚ) : L) := by
  have h : (Rat.castHom L).comp (w294026 c t) = w294026 c (fun i => ((t i : ℚ) : L)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [w294026]
    · rintro (g | i) <;> simp [w294026]
  exact (RingHom.congr_fun h P).symm

theorem w376878 {L : Type} [Field L] {u : L} (hu : u ≠ 0) (z : ℤ) :
    u ^ z = u ^ z.toNat / u ^ (-z).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg z]
  rw [zpow_sub₀ hu, zpow_natCast, zpow_natCast]

theorem w931416 {q : ℕ} [Fact q.Prime] {v z : ℤ} {x : ℚ} (w573381 : v ≠ 0)
    (hq : ¬ (q : ℤ) ∣ v) (hz : (z : ℚ) = v * x) : 0 ≤ padicValRat q x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have w333658 : z ≠ 0 := by
    rintro rfl
    simp [w573381, hx] at hz
  have hx' : x = z / v := by
    rw [hz]
    field_simp
  rw [hx', padicValRat.div (by exact_mod_cast w333658) (by exact_mod_cast w573381), padicValRat.of_int,
    padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hq]
  simp

theorem w663966 (hM : w784899) {v : ℤ} (w573381 : v ≠ 0) {Ps : Finset Nat.Primes}
    (hPs : ∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) : ∑ q ∈ Ps, Real.log (q : ℕ) ≤ v023688 v := by
  obtain ⟨Ps', -, w570596, hsum, -, -⟩ := hM Unit v (fun _ => ()) (fun _ => 0) w573381 (fun _ _ => Nat.zero_le _)
  have hP : Ps' = Ps := Finset.ext fun q => (w570596 q).trans (hPs q).symm
  rw [← hP, ← hsum]
  refine Finset.sum_le_sum fun q hq => ?_
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have h1 : 1 ≤ padicValInt q v :=
    one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr w573381) (Int.natCast_dvd.mp ((w570596 q).mp hq))
  have w463900 : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  calc Real.log (q : ℕ) = 1 * Real.log (q : ℕ) := (one_mul _).symm
    _ ≤ (padicValInt q v : ℝ) * Real.log (q : ℕ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h1) w463900

theorem w453248 {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : v827334 γ s Φ B} {𝒜 : w891346 γ Φ B s A}
    (h : w950545 𝓜 l c W D₀ 𝒜) {cp : γ → ℤ} (hH : 𝓜.w165908 cp) : 𝒜.w165908 cp := by
  obtain ⟨-, hW, hnone, hsome, w000881⟩ := h
  intro S _ x Θ hD w547309
  obtain ⟨hD', -⟩ := w000881 cp S x Θ
  have hdl := (hD'.mp hD).1
  rw [hW, w423530] at w547309
  obtain ⟨w197245, hinv, -⟩ := hH S (fun i => x (.inl i)) Θ
    (fun f => ↑hdl.unit⁻¹ * w634623 cp (fun i => x (.inl i)) Θ (𝓜.el f)) hdl w547309
    (fun f => by rw [← mul_assoc, hdl.mul_val_inv, one_mul])
  refine ⟨?_, ?_⟩
  · rw [hW, Polynomial.derivative_map, w423530]
    exact w197245
  · rintro f (_ | i)
    · rw [(hnone f).1, (hnone f).2, w129192]
      simp [w634623]
    · rw [(hsome f i).1, (hsome f i).2, w423530, w423530]
      exact (hinv _).2

theorem w387796 {γ Φ B : Type} {s A l c W D₀ : ℕ} {𝓜 : v827334 γ s Φ B} {𝒜 : w891346 γ Φ B s A}
    (h : w950545 𝓜 l c W D₀ 𝒜) (cp : γ → ℤ) (t : Fin s → ℚ) (a : w241067 B s A × Bool → ℚ)
    {L : Type} [Field L] [NumberField L] (ϑ : L) (hdl : w294026 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0)
    (ha : ∀ n, a n ≠ 0) (f : w241067 B s A) :
    (∀ P : L → Prop, ((∀ y, P ((a (f, true) : L) * 𝓜.val cp t ϑ y)) ∧ P (a (f, true) : L) ∧
        P (a (f, false) : L) ∧ ∀ i, P ((a (f, false) : L) ^ (f.w891010 i + f.v874003) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i))) ∧
          P (𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.w891010 i))) →
      (∀ i, P (𝒜.w491099 cp (Sum.elim t a) ϑ f i)) ∧ ∀ i, P (𝒜.w011396 cp (Sum.elim t a) ϑ f i)) ∧
    𝒜.v996149 cp (Sum.elim t a) ϑ f =
      𝓜.val cp t ϑ (𝓜.w353116 f.1) ^ l / ((a (f, true) : L) ^ D₀ * (a (f, false) : L) ^ f.w168884 l c W) ∧
    𝒜.w139685 cp (Sum.elim t a) ϑ f none = 0 ∧
    ∀ i, 𝒜.w139685 cp (Sum.elim t a) ϑ f (some i) = w294026 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl * 𝓜.val cp t ϑ (𝓜.fr f.1 i) := by
  obtain ⟨-, -, hnone, hsome, w000881⟩ := h
  obtain ⟨hD, hf⟩ := w000881 cp L (w851393.v749107 (Sum.elim t a) L) ϑ
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := hf f
  have hu : ((a (f, false) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hϖ : ((a (f, true) : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.mpr (ha _)
  have hD0 : w294026 cp (w851393.v749107 (Sum.elim t a) L) 𝒜.D ≠ 0 :=
    (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (Rat.cast_ne_zero.mpr (ha n))⟩).ne_zero
  simp only [w851393.v749107, Sum.elim_inl, Sum.elim_inr] at h1 h2 h3 h4 h5 w911673 hD0
  have hxi : ∀ i, 𝒜.w139685 cp (Sum.elim t a) ϑ f (some i) = w634623 cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)) := by
    intro i
    rw [w851393.w139685, (hsome f i).2, w423530]
    rfl
  have hy1 : ∀ y, 𝒜.w491099 cp (Sum.elim t a) ϑ f (.inl y) = (a (f, true) : L) * 𝓜.val cp t ϑ y := by
    intro y
    simp only [w851393.w491099, w851393.v749107, v827334.val]
    rw [div_eq_iff hD0]
    field_simp
    linear_combination h1 y
  have hy2 : 𝒜.w491099 cp (Sum.elim t a) ϑ f (.inr (.inl ())) = (a (f, true) : L) := by
    simp only [w851393.w491099, w851393.v749107]
    rw [div_eq_iff hD0, h2]
    ring
  have w722886 : ∀ i, 𝒜.w491099 cp (Sum.elim t a) ϑ f (.inr (.inr i)) =
      (a (f, false) : L) ^ (f.w891010 i + f.v874003) * 𝓜.val cp t ϑ (𝓜.inv (𝓜.fr f.1 i)) := by
    intro i
    simp only [w851393.w491099, w851393.v749107, v827334.val]
    rw [w376878 hu, div_eq_iff hD0]
    field_simp
    linear_combination h3 i
  have w922698 : 𝒜.w011396 cp (Sum.elim t a) ϑ f none = (a (f, false) : L) := by
    simp only [w851393.w011396, w851393.w139685, (hnone f).2, w129192, w851393.v749107]
    rw [div_eq_iff hD0, h5]
    ring
  have hz2 : ∀ i, 𝒜.w011396 cp (Sum.elim t a) ϑ f (some i) =
      𝓜.val cp t ϑ (𝓜.fr f.1 i) * (a (f, false) : L) ^ (-f.w891010 i) := by
    intro i
    rw [w851393.w011396, hxi]
    simp only [w851393.v749107, v827334.val]
    rw [w376878 hu, neg_neg, div_eq_iff hD0]
    field_simp
    linear_combination w911673 i (w634623 cp (fun i => ((t i : ℚ) : L)) ϑ (𝓜.el (𝓜.fr f.1 i)))
  refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, ?_, fun i => ?_⟩
  · rintro (y | ⟨⟩ | i)
    · rw [hy1]
      exact hP.1 y
    · rw [hy2]
      exact hP.2.1
    · rw [w722886]
      exact (hP.2.2.2 i).1
  · rintro (_ | i)
    · rw [w922698]
      exact hP.2.2.1
    · rw [hz2]
      exact (hP.2.2.2 i).2
  · simp only [w851393.v996149, w851393.v749107, v827334.val]
    rw [div_pow, div_div, eq_div_iff (mul_ne_zero (pow_ne_zero _ hdl) (mul_ne_zero (pow_ne_zero _ hϖ)
      (pow_ne_zero _ hu))), div_mul_eq_mul_div, div_eq_iff hD0]
    linear_combination h4
  · simp only [w851393.w139685, (hnone f).2, w129192]
  · rw [hxi, v827334.val]
    field_simp

theorem w152924 (J X w234309 : ℝ) (k k' l D₀ c s C₁ W A dg : ℕ) (hk : 0 < k)
    (hl : l = k * ((2 * D₀ + c + s + 3) * C₁ + 3)) (hk' : 1 ≤ k') (w632629 : 0 ≤ J)
    (w619423 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J) (hE : (A : ℝ) * w234309 ≤ J) (hX : J / k ≤ X) :
    J / k' ≤ l * X - (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) - D₀ - W - A * (w234309 + (dg : ℝ) ^ 2) := by
  have w532320 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have w492424 : (k : ℝ) * (J / k) = J := by field_simp
  have w764872 : (l : ℝ) * (J / k) ≤ l * X := mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)
  have w308795 : (l : ℝ) * (J / k) = (2 * (D₀ : ℝ) + c + s + 3) * ((C₁ : ℝ) * J) + 3 * J := by
    calc (l : ℝ) * (J / k) = ((2 * (D₀ : ℝ) + c + s + 3) * C₁ + 3) * ((k : ℝ) * (J / k)) := by
          rw [hl]
          push_cast
          ring
      _ = _ := by
          rw [w492424]
          ring
  have w037403 : J / k' ≤ J := div_le_self w632629 (by exact_mod_cast hk')
  have hA : (A : ℝ) * (w234309 + (dg : ℝ) ^ 2) = A * w234309 + A * dg ^ 2 := by ring
  linarith

end w187519

open w187519 in
theorem w667849 : w064311 := by
  intro w120795 hCF w962639 w491196 hM w694394
  intro γ Φ B _ _ _ s 𝓜 k hs hk
  obtain ⟨c, D₀, hc, w092569⟩ := hCF γ Φ B s 𝓜 hs
  obtain ⟨C₁, J₁, w991390⟩ := w962639 γ Φ B s 𝓜 k hk
  set l : ℕ := k * ((2 * D₀ + c + s + 3) * C₁ + 3) with hl
  set W : ℕ := 2 ^ l * s * (l + c) + c with hW
  set dg : ℕ := k + 1 + 𝓜.W.natDegree + ∑ f, (𝓜.mp f).natDegree with w375690
  obtain ⟨C, w227284⟩ := w694394 dg (2 ^ l + 1) (Nat.succ_pos _)
  set A : ℕ := W + C * (4 * W + 1) with hA
  set k' : ℕ := k + 2 * C₁ + 1 + 2 * 2 ^ l + A + D₀ + 4 * W with hk'
  have w547309 : 0 < W := Nat.lt_of_lt_of_le hc (Nat.le_add_left _ _)
  choose 𝒜 w997302 h𝒜 using fun w379032 : w241067 B s A => w120795 γ Φ B s A l c W D₀ 𝓜 w379032
  have w862310 : ∀ w379032, (𝒜 w379032).W.natDegree ≤ dg := by
    intro w379032
    obtain ⟨-, w608196, -, -, -⟩ := h𝒜 w379032
    rw [w608196]
    exact Polynomial.natDegree_map_le.trans (by omega)
  have w222758 : ∀ w379032 f i, ((𝒜 w379032).w646542 f i).natDegree ≤ dg := by
    intro w379032 f i
    obtain ⟨-, -, hnone, hsome, -⟩ := h𝒜 w379032
    rcases i with _ | i
    · rw [(hnone f).1, Polynomial.natDegree_X]
      omega
    · rw [(hsome f i).1]
      refine Polynomial.natDegree_map_le.trans ?_
      have := Finset.single_le_sum (f := fun g => (𝓜.mp g).natDegree) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ (𝓜.fr f.1 i))
      omega
  choose w803485 w393450 using fun w379032 => w227284 γ (Fin s) (w241067 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s))
    (w241067 B s A) (𝒜 w379032) (4 * W) k' (by omega) (w862310 w379032) (w222758 w379032)
  refine ⟨∑ w379032, w803485 w379032, fun m => ?_⟩
  choose w490661 w553413 w417636 using fun w379032 => w393450 w379032 m
  refine ⟨J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ w379032, w490661 w379032, A + 1 + ∑ w379032, w553413 w379032, ?_⟩
  intro J cp t E w513829 hQ w013541 ht hdl hsep hE w089491 L _ _ _ ϑ w β τ βi hcard w406011 w954773 w074644 hw w169087
  have w159769 : ∀ x : ℤ, 0 ≤ v023688 x := fun x => Real.log_nonneg (le_max_left _ _)
  have w815212 : ∀ w379032, w490661 w379032 ≤ J₁ + D₀ + W + A * dg ^ 2 + 1 + ∑ w379032, w490661 w379032 := fun w379032 =>
    (Finset.single_le_sum (f := w490661) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w379032)).trans (Nat.le_add_left _ _)
  have w227398 : ∀ w379032, w553413 w379032 ≤ A + 1 + ∑ w379032, w553413 w379032 := fun w379032 =>
    (Finset.single_le_sum (f := w553413) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w379032)).trans (Nat.le_add_left _ _)
  have hJ' : (D₀ : ℝ) + W + A * dg ^ 2 + J₁ + 1 ≤ J := by
    refine le_trans ?_ w513829
    push_cast
    have : (0 : ℝ) ≤ ∑ w379032, (w490661 w379032 : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  have hpos : (0 : ℝ) ≤ D₀ + W + A * dg ^ 2 := by positivity
  have w024071 : (0 : ℝ) ≤ J₁ := Nat.cast_nonneg _
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have hJ₁ : (J₁ : ℝ) ≤ J := by linarith
  have w619423 : (D₀ : ℝ) + W + A * dg ^ 2 ≤ J := by linarith
  have w146387 : (1 : ℝ) ≤ ((A + 1 + ∑ w379032, w553413 w379032 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 + ∑ w379032, w553413 w379032 by omega)
  have w769255 : (A : ℝ) ≤ ((A + 1 + ∑ w379032, w553413 w379032 : ℕ) : ℝ) := by exact_mod_cast (show A ≤ A + 1 + ∑ w379032, w553413 w379032 by omega)
  have w193632 : ∀ g, v023688 (cp g) ≤ J := fun g =>
    le_trans (by simpa using mul_le_mul_of_nonneg_right w146387 (w159769 (cp g))) (hQ g)
  have w120795 : (A : ℝ) * v023688 E ≤ J := (mul_le_mul_of_nonneg_right w769255 (w159769 E)).trans w089491
  have hkk' : (k : ℝ) ≤ k' := by exact_mod_cast (show k ≤ k' by omega)
  have w804183 : (C₁ : ℝ) ≤ k' := by exact_mod_cast (show C₁ ≤ k' by omega)
  have w392850 : 2 * (C₁ : ℝ) + 1 ≤ k' := by exact_mod_cast (show 2 * C₁ + 1 ≤ k' by omega)
  have w790177 : w294026 cp (fun i => ((t i : ℚ) : L)) 𝓜.dl ≠ 0 := by
    rw [w836545]
    exact_mod_cast hdl
  obtain ⟨-, hinv, w432456, -, -⟩ := w013541 L (fun i => ((t i : ℚ) : L)) ϑ (𝓜.val cp t ϑ)
    (isUnit_iff_ne_zero.mpr w790177) w074644 (fun f => by rw [v827334.val]; field_simp)
  have w067474 : ∀ y, 𝓜.val cp t ϑ y ≠ 0 := fun y => left_ne_zero_of_mul_eq_one (hinv y).1
  obtain ⟨v, w961853, w087302, w684916⟩ := w991390 J cp t L ϑ hJ₁ w193632 w013541 ht hdl w074644
  obtain ⟨a, Ps, cls, w379032, ha, hPs, w394419, hfi, hineq⟩ := w491196 Φ B s A l c W D₀ (C * (4 * W + 1)) dg L
    (𝓜.val cp t ϑ) 𝓜.inv 𝓜.fr 𝓜.w353116 w β τ βi v E ((C₁ : ℝ) * J) hs w547309 le_rfl w961853 hE w087302
    (fun y => ⟨(hinv y).1, (w684916 y).1, (w684916 y).2 τ⟩) hw
  beta_reduce at w394419 hfi hineq
  obtain ⟨w652731, w608196, hnone, hsome, -⟩ := h𝒜 w379032
  have w483853 := fun f => w387796 (h𝒜 w379032) cp t a ϑ w790177 (fun n => (ha n).1) f
  have hif : ∀ f : w241067 B s A, (if (𝒜 w379032).w598983 f then (C : ℝ) * (((4 * W : ℕ) : ℝ) + 1) else 0) =
      if f.2.1 = 0 then 0 else ((C * (4 * W + 1) : ℕ) : ℝ) := by
    intro f
    cases hb : (𝒜 w379032).w598983 f
    · simp [(w652731 f).mp hb]
    · have : f.2.1 ≠ 0 := fun h0 => by simp [(w652731 f).mpr h0] at hb
      simp [this]
  refine v287395 (w417636 w379032 J cp (Sum.elim t a) 1 ?_ ?_ (w453248 (h𝒜 w379032) w013541) ?_ ?_ ?_ one_ne_zero ?_
    L ϑ Ps cls w τ (hcard.trans (by omega)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Finset.single_le_sum (f := w803485) (fun _ _ => Nat.zero_le _) (Finset.mem_univ w379032))
  · exact (by exact_mod_cast w815212 w379032 : (w490661 w379032 : ℝ) ≤ _).trans w513829
  · exact fun g => (mul_le_mul_of_nonneg_right (by exact_mod_cast w227398 w379032) (w159769 _)).trans (hQ g)
  · rintro (i | n)
    · exact (ht i).trans (mul_le_mul_of_nonneg_right hkk' w632629)
    · have h2 := (ha n).2
      have h3 := mul_le_mul_of_nonneg_right w392850 w632629
      simp only [Sum.elim_inr]
      linarith
  · obtain ⟨-, -, -, -, w000881⟩ := h𝒜 w379032
    obtain ⟨hD, -⟩ := w000881 cp ℚ (Sum.elim t a) 0
    exact (hD.mpr ⟨isUnit_iff_ne_zero.mpr hdl, fun n => isUnit_iff_ne_zero.mpr (ha n).1⟩).ne_zero
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.separable_X
    · rw [(hsome f i).1, w828788]
      exact hsep _
  · exact (le_of_eq (by simp [v023688] : v023688 1 = 0)).trans (mul_nonneg (Nat.cast_nonneg _) w632629)
  · rw [w608196, w828788]
    exact w406011
  · rintro f (_ | i)
    · rw [(hnone f).1, Polynomial.map_X]
      exact Polynomial.Splits.X
    · rw [(hsome f i).1, w828788]
      exact w954773 _
  · rw [w608196, w423530]
    exact w074644
  · intro f
    rw [(w483853 f).2.1]
    exact div_ne_zero (pow_ne_zero _ (w067474 _))
      (mul_ne_zero (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)) (pow_ne_zero _ (Rat.cast_ne_zero.mpr (ha _).1)))
  · intro q hq i
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have hint : IsIntegral ℤ ((((v : ℚ) * t i : ℚ)) : L) := by
      have := (w684916 (𝓜.fr 𝓜.root i)).1
      rw [w432456 i] at this
      rw [Rat.cast_mul, Rat.cast_intCast]
      exact this
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      ((isIntegral_algHom_iff (x := (v : ℚ) * t i) ((Algebra.ofId ℚ L).restrictScalars ℤ)
        (algebraMap ℚ L).injective).mp (by simpa using hint))
    exact w931416 w961853 (fun h => hq ((hPs q).mpr h)) (by simpa using hz)
  · exact (w663966 hM w961853 hPs).trans (w087302.trans (mul_le_mul_of_nonneg_right w804183 w632629))
  · intro q hq
    obtain ⟨hβ, w590955, w365556⟩ := w394419 q hq
    have hyz := (w483853 (cls q)).1 (fun y => (w q).valuation L y ≤ 1) w590955
    refine ⟨(hw q).1, hyz.1, hyz.2, fun hc0 => ?_⟩
    obtain ⟨hδ, w745764⟩ := w365556 ((w652731 (cls q)).mp hc0)
    refine ⟨hδ, ?_⟩
    rintro (_ | j) g hg
    · rw [(w483853 (cls q)).2.2.1, map_zero]
    · rw [(w483853 (cls q)).2.2.2 j, hβ, w836545, map_mul, map_ratCast, (hw q).2 w745764 j g hg]
  · rw [w997302 w379032]
    intro i
    have hn := ((w483853 w379032).1 (fun y => ‖τ y‖ ≤ 1) hfi).1 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact w632629
  · rw [w997302 w379032]
    intro i
    have hn := ((w483853 w379032).1 (fun y => ‖τ y‖ ≤ 1) hfi).2 i
    beta_reduce at hn
    rw [max_eq_left hn, Real.log_one, mul_zero]
    exact w632629
  · rw [w997302 w379032]
    simp only [fun f => (w483853 f).2.1, hif]
    refine le_trans ?_ hineq
    exact w152924 J _ (v023688 E) k k' l D₀ c s C₁ W A dg hk hl (by omega) w632629 w619423 w120795 w169087
  · intro p _ hp _
    obtain ⟨Q₀, R, w307765, w382668, hR⟩ := w092569 l A (𝒜 w379032) (h𝒜 w379032) cp w013541 p (by omega) (by omega)
    refine ⟨Q₀, R, w307765, w282860 w382668 (by exact_mod_cast (show 4 * W ≤ k' by omega)), fun f =>
      ⟨w282860 (hR f).1 (by exact_mod_cast (show D₀ + 4 * W ≤ k' by omega)), (hR f).2.1, (hR f).2.2⟩⟩

end w439130.w966260.w738162
