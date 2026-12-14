module
public import P.M83086
public import P.M43165
public import P.M30752
public import P.M33713

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc.v686540
open Polynomial NumberField IsDedekindDomain w439130.w966260.Core w991617

def w730805 {γ ι : Type} (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, v023688 (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      w634623 c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * w634623 c (fun l => (t l : L)) x a) ∧
        house (V * w634623 c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def w084453 (G : ℕ) : ℕ := w273865 G G G G G (2 ^ G) (2 ^ G)

theorem w983367 {γ ι : Type} [Fintype γ] [Fintype ι] {m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]} {k G : ℕ} (hm : m.Monic)
    (h₁ : v534810.w596923 G m) (h₂ : v534810.w596923 G a) (hk : k ≤ G) (hι : Fintype.card ι ≤ G) :
    w730805 m a k (w084453 G) := by
  intro J c t w513829 hc ht
  obtain ⟨V, h0, hl, h⟩ := w804212 γ ι m a k G (2 ^ G) (2 ^ G) hm (fun i => (h₁.2 i).1) (fun i => (h₂.2 i).1)
    (fun i => (h₁.2 i).2) (fun i => (h₂.2 i).2) J c t w513829 hc ht
  have le : (w273865 (Fintype.card ι) k G m.natDegree a.natDegree (2 ^ G) (2 ^ G) : ℝ) * J ≤ w084453 G * J := by
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans w513829)
    have := h₁.1
    have := h₂.1
    unfold w084453 w273865
    gcongr
  exact ⟨V, h0, hl.trans le, fun L _ _ x hx => ⟨(h L x hx).1, (h L x hx).2.trans (Real.exp_le_exp.2 le)⟩⟩

theorem w186126 (hNB : w177309) (w012328 : w910322) {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ]
    (𝒜 : w851393 γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) {w417174 w121947 eB E e : ℕ} {w679729 : η → ℕ} {w316332 eZ : ζ → ℕ}
    (hX : w730805 𝒜.W X k w417174) (hD : w730805 𝒜.W (C 𝒜.D) k w121947) (hB : w730805 𝒜.W (𝒜.be g) k eB)
    (hY : ∀ j, w730805 𝒜.W (𝒜.y g j) k (w679729 j)) (hR : ∀ i, w730805 (𝒜.w646542 g i) X k (w316332 i))
    (w512847 : ∀ i, w730805 (𝒜.w646542 g i) (𝒜.w476996 g i) k (eZ i)) (hE : E = w417174 + w121947 + eB + ∑ j, w679729 j + ∑ i, w316332 i + ∑ i, eZ i)
    (he : E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) ≤ e) : w724314 𝒜 δ k g e := by
  classical
  intro J c t L _ _ _ ϑ w167635
  obtain ⟨w513829, hc, ht⟩ := w167635.size
  obtain ⟨w456859, hWs, w344271, w370961⟩ := w167635.field
  obtain ⟨w013541, hD0, hsep⟩ := w167635.w765667
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact w456859
  have w632629 : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, w990911, w477404, w693917⟩ := hX J c t w513829 hc ht
  obtain ⟨w491573, w313790, w726173, w415589⟩ := hD J c t w513829 hc ht
  obtain ⟨w151294, w055903, w548949, w221249⟩ := hB J c t w513829 hc ht
  choose w496742 w511518 w615175 w106164 using fun j => hY j J c t w513829 hc ht
  choose w504208 w885025 w660986 w741127 using fun i => hR i J c t w513829 hc ht
  choose w589833 w439827 w674079 w677867 using fun i => w512847 i J c t w513829 hc ht
  have w718289 : w294026 c (w851393.v749107 t L) 𝒜.D = ((w294026 c t 𝒜.D : ℚ) : L) := w836545 c t 𝒜.D
  have w039650 : ((w294026 c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, w634623 c (w851393.v749107 t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (w417174 * J) := by
    intro y hy
    have h := w693917 L y hy
    rwa [show w634623 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), w634623 c (w851393.v749107 t L) y (𝒜.w646542 g i) = 0 →
      IsIntegral ℤ ((w504208 i : L) * y) ∧ house ((w504208 i : L) * y) ≤ Real.exp (w316332 i * J) := by
    intro i y hy
    have h := w741127 i L y hy
    rwa [show w634623 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have w951392 : IsIntegral ℤ ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)) ∧
      house ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)) ≤ Real.exp (w121947 * J) := by
    have h := w415589 L ϑ w370961
    rwa [show w634623 c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((w294026 c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (w836545 c t 𝒜.D)] at h
  obtain ⟨w101355, w755951⟩ : ∃ P : L[X], P = 𝒜.W.map (w294026 c (w851393.v749107 t L)) := ⟨_, rfl⟩
  obtain ⟨w508730, w551916⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.w646542 g i).map (w294026 c (w851393.v749107 t L)) := ⟨_, rfl⟩
  have w384754 : w101355.Monic := by rw [w755951]; exact 𝒜.monic.1.map _
  have w109727 : ∀ i, (w508730 i).Monic := fun i => by rw [w551916]; exact (𝒜.monic.2 g i).map _
  have w557369 : w101355.Splits := by rw [w755951]; exact hWs
  have w574829 : ∀ i, (w508730 i).Splits := fun i => by rw [w551916]; exact w344271 g i
  have w547408 : ∀ y, y ∈ w101355.roots ↔ w634623 c (w851393.v749107 t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots w384754.ne_zero, IsRoot.def, w755951, eval_map]; rfl
  have w245028 : ∀ i y, y ∈ (w508730 i).roots ↔ w634623 c (w851393.v749107 t L) y (𝒜.w646542 g i) = 0 := by
    intro i y; rw [mem_roots (w109727 i).ne_zero, IsRoot.def, w551916, eval_map]; rfl
  have w309427 : IsUnit (w294026 c (w851393.v749107 t L) 𝒜.D) := by rw [w718289]; exact isUnit_iff_ne_zero.2 w039650
  have w373469 : w101355.roots.Nodup := by
    refine w537473 w384754.ne_zero fun y hy => ?_
    have hy' : w634623 c (w851393.v749107 t L) y 𝒜.W = 0 := (w547408 y).1 ((mem_roots w384754.ne_zero).2 hy)
    rw [w755951, derivative_map, eval_map]
    exact ((w013541 L (w851393.v749107 t L) y w309427 hy').1).ne_zero
  have w435834 : ∀ i, (w508730 i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [w626982] at h
    rw [w551916]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = w101355.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨w056248, w845739⟩ : ∃ s : ζ → Finset L, s = fun i => (w508730 i).roots.toFinset := ⟨_, rfl⟩
  have w207513 : ∀ y, y ∈ A ↔ w634623 c (w851393.v749107 t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, w547408]
  have w475601 : ∀ i y, y ∈ w056248 i ↔ w634623 c (w851393.v749107 t L) y (𝒜.w646542 g i) = 0 := by
    intro i y; simp only [w845739, Multiset.mem_toFinset, w245028]
  have w301569 : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (w273410 w101355).trans ?_
    rw [w755951]; exact natDegree_map_le.trans w167635.deg.1
  have w889731 : ∀ i, Fintype.card (w056248 i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, w845739]
    refine (w273410 (w508730 i)).trans ?_
    rw [w551916]; exact natDegree_map_le.trans (w167635.deg.2 g i)
  have w739300 : ∀ i (a : A), w634623 c (w851393.v749107 t L) (a : L) (𝒜.w456816 g i) ∈ w056248 i := fun i a =>
    (w475601 i _).2 ((w013541 L (w851393.v749107 t L) a w309427 ((w207513 a).1 a.2)).2 g i)
  obtain ⟨S, w387680, w372011⟩ : ∃ S : (w149447 𝒜 g c t).w565168 (algebraMap ℚ L) A (fun i => w056248 i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, w739300 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => w669041 c t (𝒜.w456816 g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((w626982 c t 𝒜.W).trans w755951.symm).trans (by subst hA; exact v406706 w384754 w557369 w373469)
    · exact ((w626982 c t (𝒜.w646542 g i)).trans (congrFun w551916 i).symm).trans
        (by subst w845739; exact v406706 (w109727 i) (w574829 i) (w435834 i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have w152520 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) w632629
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) w152520
  have w771924 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) w632629
  have w837113 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [w771924 a ha]
    nlinarith [Real.exp_pos (a * J)]
  have w513610 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (w837113 a ha)
  have hYE : ∀ j, w679729 j + w121947 ≤ E := fun j => by
    have h : w679729 j ≤ ∑ j, w679729 j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, w316332 i ≤ E := fun i => by
    have h : w316332 i ≤ ∑ i, w316332 i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have w459613 : ∀ i, eZ i + w121947 ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have w631487 : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((w207513 _).1 p.1.2)
      have h2 := iX p.2 ((w207513 _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have w713276 : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 w990911.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have w094721 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine w174658 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((w114715 _ φ).trans h1.2)
          ((w114715 _ φ).trans h2.2)).trans (w837113 w417174 (by omega)))
      obtain ⟨N, w595136, w238911, w451192, w812059⟩ := hNB L δ _ H hfin hint w713276 w152520 w094721
      exact ⟨N, w595136, w238911, fun _ => ⟨w451192, w812059⟩⟩
  choose w697783 w341416 w289222 w631487 using w631487
  have w751008 : ∀ i (p : w056248 i × w056248 i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((w504208 i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((w504208 i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((w475601 i _).1 p.1.2)
      have h2 := iR i p.2 ((w475601 i _).1 p.2.2)
      have hint : IsIntegral ℤ ((w504208 i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have w713276 : (w504208 i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (w885025 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have w094721 : house ((w504208 i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine w174658 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((w114715 _ φ).trans h1.2)
          ((w114715 _ φ).trans h2.2)).trans (w837113 (w316332 i) (hRE i)))
      obtain ⟨N, w595136, w238911, w451192, w812059⟩ := hNB L δ _ H hfin hint w713276 w152520 w094721
      exact ⟨N, w595136, w238911, fun _ => ⟨w451192, w812059⟩⟩
  choose w105562 w472393 w687726 w751008 using w751008
  obtain ⟨w278384, w418360, w462885, w129935, w422638⟩ := hNB L δ _ H hfin w951392.1
    (mul_ne_zero (Nat.cast_ne_zero.2 w313790.ne') w039650) w152520 (w951392.2.trans (w513610 w121947 (by omega)))
  have w571457 := w221249 L ϑ w370961
  have w900736 : w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) ≠ 0 := fun h => w167635.ne g (by
    show w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) / w294026 c (w851393.v749107 t L) 𝒜.D = 0
    rw [h, zero_div])
  have w031350 : (w491573 : ℝ) ≤ Real.exp (w121947 * J) := w658942 w313790 w726173
  have w467000 : (w151294 : ℝ) ≤ Real.exp (eB * J) := w658942 w055903 w548949
  have w661843 : ∀ φ : L →+* ℂ, ‖φ ((w491573 : L) * ((w151294 : L) * w634623 c (w851393.v749107 t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((w121947 + eB : ℕ) * J) := by
    intro φ
    rw [w995031, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul w031350 ((w114715 _ φ).trans w571457.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨w375998, w601221, w926025, w071104, w526148⟩ := hNB L δ _ H hfin ((isIntegral_natCast w491573 : IsIntegral ℤ (w491573 : L)).mul w571457.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 w313790.ne') (mul_ne_zero (Nat.cast_ne_zero.2 w055903.ne') w900736)) w152520
    (w174658 (Real.exp_pos _).le fun φ => (w661843 φ).trans (w513610 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) *
      (w278384 * w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p) := ⟨_, rfl⟩
  have w864074 : 0 < ∏ j, w496742 j := Finset.prod_pos fun j _ => w511518 j
  have w391192 : 0 < ∏ i, w504208 i := Finset.prod_pos fun i _ => w885025 i
  have w851574 : 0 < ∏ i, w589833 i := Finset.prod_pos fun i _ => w439827 i
  have w191004 : 0 < ∏ p, w697783 p := Finset.prod_pos fun p _ => w341416 p
  have w126517 : ∀ i, 0 < ∏ p, w105562 i p := fun i => Finset.prod_pos fun p _ => w472393 i p
  have w873842 : 0 < ∏ i, ∏ p, w105562 i p := Finset.prod_pos fun i _ => w126517 i
  have p1 : 0 < VX * w491573 := Nat.mul_pos w990911 w313790
  have p2 : 0 < VX * w491573 * w151294 := Nat.mul_pos p1 w055903
  have w042049 : 0 < VX * w491573 * w151294 * (∏ j, w496742 j) := Nat.mul_pos p2 w864074
  have w182631 : 0 < VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) := Nat.mul_pos w042049 w391192
  have w682313 : 0 < VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) := Nat.mul_pos w182631 w851574
  have w087246 : 0 < w278384 * w375998 := Nat.mul_pos w418360 w601221
  have w105579 : 0 < w278384 * w375998 * (∏ p, w697783 p) := Nat.mul_pos w087246 w191004
  have w358612 : 0 < w278384 * w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p := Nat.mul_pos w105579 w873842
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos w682313 w358612
  have dX : VX ∣ V := ⟨w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) *
      (w278384 * w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p), by rw [hV]; ring⟩
  have w187344 : w151294 * w278384 ∣ V := ⟨VX * w491573 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) *
      (w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p), by rw [hV]; ring⟩
  have w735447 : w375998 ∣ V := ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) *
      (w278384 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p), by rw [hV]; ring⟩
  have w492105 : ∀ j, w496742 j * w278384 ∣ V := fun j => by
    obtain ⟨m, hm⟩ : w496742 j ∣ ∏ j, w496742 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * w491573 * w151294 * m * (∏ i, w504208 i) * (∏ i, w589833 i) * (w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p),
      by rw [hV, hm]; ring⟩
  have w214359 : ∀ i, w504208 i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : w504208 i ∣ ∏ i, w504208 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * m * (∏ i, w589833 i) * (w278384 * w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p),
      by rw [hV, hm]; ring⟩
  have w517678 : ∀ i, w589833 i * w278384 ∣ V := fun i => by
    obtain ⟨m, hm⟩ : w589833 i ∣ ∏ i, w589833 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * m * (w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p),
      by rw [hV, hm]; ring⟩
  have w958069 : ∀ p, w697783 p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : w697783 p ∣ ∏ p, w697783 p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) * (w278384 * w375998 * m * ∏ i, ∏ p, w105562 i p),
      by rw [hV, hm]; ring⟩
  have w403967 : ∀ i p, w105562 i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, w105562 i p) ∣ ∏ i, ∏ p, w105562 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : w105562 i p ∣ ∏ p, w105562 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) * (w278384 * w375998 * (∏ p, w697783 p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have w347809 : ∑ i, ∑ _p : w056248 i × w056248 i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : w056248 i × w056248 i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (w056248 i) (w889731 i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w939143 : (E : ℝ) * J = w417174 * J + w121947 * J + eB * J + ∑ j, (w679729 j : ℝ) * J + ∑ i, (w316332 i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have w491809 : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := w297139 w182631 w851574 (w297139 w042049 w391192 (w297139 p2 w864074 (w297139 p1 w055903
      (w297139 w990911 w313790 w477404 w726173) w548949) (w494109 Finset.univ w511518 w615175))
      (w494109 Finset.univ w885025 w660986)) (w494109 Finset.univ w439827 w674079)
    have w079641 := w297139 w105579 w873842 (w297139 w087246 w191004 (w297139 w418360 w601221 w462885 w926025)
      (w494109 Finset.univ w341416 w289222))
      (w494109 Finset.univ w126517 fun i => w494109 Finset.univ (w472393 i) (w687726 i))
    have l := w297139 w682313 w358612 l1 w079641
    rw [← hV] at l
    have hA2 := hsq A w301569
    linarith
  have w039821 : E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) ≤ (e : ℝ) * J := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 he) w632629)
    rw [hH]; push_cast; ring
  have w639332 : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have w137697 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    have := mul_le_mul_of_nonneg_right w639332 hK0
    linarith [w771924 a ha]
  have w396822 : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + w121947 * J)) ≤ ‖τ ((w294026 c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => w959883 w031350 τ (w422638 τ)
  refine ⟨A, fun i => w056248 i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (w207513 ϑ).2 w370961⟩, V, w387680 _, w301569, w889731, hV0, ?_, ?_, ?_⟩
  · linarith [w491809]
  · intro w q hw
    dsimp only [w149447, v992012]
    simp only [w387680, w372011, w868223]
    refine ⟨⟨fun a => ?_, fun a a' w988971 => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact w012328 L w q V _ hw hV0 (w112597 dX (iX a ((w207513 _).1 a.2)).1)
    · exact (w216058 hw (w341416 (a, a')) hV0 (w958069 (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 w990911.ne') (sub_ne_zero.2 fun h => w988971 (Subtype.ext h)))
        (w631487 (a, a') w988971).1).trans (w736268 (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact w012328 L w q V _ hw hV0 (w112597 (w214359 i) (iR i σ' ((w475601 i _).1 σ'.2)).1)
    · exact (w216058 hw (w472393 i (σ', σ'')) hV0 (w403967 i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (w885025 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (w751008 i (σ', σ'') hσ).1).trans
        (w736268 (isIntegral_natCast (w504208 i) : IsIntegral ℤ (w504208 i : L)) _)
    · exact w012328 L w q V _ hw hV0 (w112597 w187344
        (w439304 w313790 w039650 (w221249 L a ((w207513 _).1 a.2)).1 w129935))
    · exact w012328 L w q V _ hw hV0 (w112597 (w492105 j)
        (w439304 w313790 w039650 (w106164 j L a ((w207513 _).1 a.2)).1 w129935))
    · exact w012328 L w q V _ hw hV0 (w112597 (w517678 i)
        (w439304 w313790 w039650 (w677867 i L σ' ((w475601 i _).1 σ'.2)).1 w129935))
    · have h := w216058 hw w601221 hV0 w735447
        (mul_ne_zero (Nat.cast_ne_zero.2 w313790.ne') (mul_ne_zero (Nat.cast_ne_zero.2 w055903.ne') w900736)) w071104
      have e1 : (w491573 : L) * ((w151294 : L) * w634623 c (w851393.v749107 t L) ϑ (𝒜.be g)) =
          ((w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L))) *
            (w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) / ((w294026 c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff w039650]; ring
      rw [e1] at h
      exact h.trans (w736268 ((isIntegral_natCast w151294 : IsIntegral ℤ (w151294 : L)).mul w951392.1) _)
  · intro τ
    dsimp only [w149447]
    simp only [w387680, w372011, w868223]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (w173068 w990911 (iX a ((w207513 _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (w137697 w417174 (by omega))))
    · rw [map_div₀, norm_div]
      refine (w570754 (w173068 w055903 (w221249 L a ((w207513 _).1 a.2)).2 τ) (w396822 τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := w137697 (eB + w121947) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (w570754 (w173068 (w511518 j) (w106164 j L a ((w207513 _).1 a.2)).2 τ)
        (w396822 τ)).trans (Real.exp_le_exp.2 ?_)
      have := w137697 (w679729 j + w121947) (hYE j); push_cast at this; linarith
    · have w713276 : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (w959883 (w658942 w990911 w477404) τ ((w631487 (a, a') w713276).2 τ))
      have := w137697 w417174 (by omega); linarith
    · exact (w173068 (w885025 i) (iR i σ' ((w475601 i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (w137697 (w316332 i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (w570754 (w173068 (w439827 i) (w677867 i L σ' ((w475601 i _).1 σ'.2)).2 τ)
        (w396822 τ)).trans (Real.exp_le_exp.2 ?_)
      have := w137697 (eZ i + w121947) (w459613 i); push_cast at this; linarith
    · have w713276 : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (w959883 (w658942 (w885025 i) (w660986 i)) τ ((w751008 i (σ', σ'') w713276).2 τ))
      have := w137697 (w316332 i) (hRE i); linarith
    · have hden : (w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 w055903.ne') (mul_ne_zero (Nat.cast_ne_zero.2 w313790.ne') w039650)
      have w961853 : 0 < ‖τ ((w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have w573381 : ‖τ ((w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + w121947 : ℕ) * J) := by
        rw [w995031, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul w467000 ((w114715 _ τ).trans w951392.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) / ((w294026 c t 𝒜.D : ℚ) : L) =
          (w491573 : L) * ((w151294 : L) * w634623 c (w851393.v749107 t L) ϑ (𝒜.be g)) /
            ((w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff w039650 hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) / ((w294026 c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (w644516 (w526148 τ) w961853 w573381)
      have := w137697 (eB + w121947) (by omega); push_cast at this ⊢; linarith

def w558588 (G : ℕ) : ℕ :=
  (3 + 3 * G) * w084453 (G + 1) + (3 + G ^ 2 + G * G ^ 2) * G * ((3 + 3 * G) * w084453 (G + 1) + 1)

theorem w892373 (hNB : w177309) (w012328 : w910322) : w768956 w558588 := by
  rintro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k G g ⟨w044916, w188202, w238932, w739879, -, w649308, w580698⟩ hG
  have up : ∀ {q : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, v534810.w596923 G q → v534810.w596923 (G + 1) q := fun h =>
    ⟨h.1.trans G.le_succ, fun i => (w049140 _).mono (h.2 i) G.le_succ⟩
  have w034423 : v534810.w596923 (G + 1) (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :=
    ⟨natDegree_X_le.trans (by omega), fun i => (w049140 _).mono ((w049140 _).w996237.2 i) (by omega)⟩
  have w932599 : v534810.w596923 G (C 𝒜.D) := ⟨by simp, fun i => by
    rw [coeff_C]
    split_ifs
    exacts [w044916, (w049140 _).v665726 G]⟩
  have val : ∀ {m a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, m.Monic → v534810.w596923 G m → v534810.w596923 (G + 1) a →
      w730805 m a k (w084453 (G + 1)) := fun hm h₁ h₂ =>
    w983367 hm (up h₁) h₂ (by omega) (by rw [Fintype.card_sum]; omega)
  refine w186126 hNB w012328 𝒜 δ k g (val 𝒜.monic.1 w188202 w034423) (val 𝒜.monic.1 w188202 (up w932599)) (val 𝒜.monic.1 w188202 (up (w238932 g)))
    (fun j => val 𝒜.monic.1 w188202 (up (w739879 g j))) (fun i => val (𝒜.monic.2 g i) (w649308 g i) w034423)
    (fun i => val (𝒜.monic.2 g i) (w649308 g i) (up (w580698 g i))) rfl ?_
  have h₁ : δ ≤ G := by omega
  have h₂ : Fintype.card ζ ≤ G := by omega
  have h₃ := Nat.mul_le_mul_right (w084453 (G + 1)) h₂
  have h₄ := Nat.mul_le_mul_right (w084453 (G + 1)) (by omega : Fintype.card η ≤ G)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, w558588]
  gcongr <;> linarith

end w439130.w966260.Loc.v686540
