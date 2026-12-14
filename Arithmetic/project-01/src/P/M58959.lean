import P.M04459
import P.M60607
import P.M86570
import P.M37848

namespace w595962.v240081

open w242173.K w123946 Matrix w807688 NumberField Height Module CategoryTheory AlgebraicGeometry w544855 Filter MonObj
open w630365 (w186652 w864268 w194368 w202907)

variable {K : w186652} [NumberField K] {A : w864268 K} {m : ℕ}

private def w961102 (c : A.w874488 m) : w874488 A.w521366.w944370.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def w231031 (P : A.v801307) : w300491 A.w521366.w944370 (RingHom.id K) := Additive.ofMul P

omit [NumberField K] in
private theorem w553342 (P : A.v801307) (j : ℤ) : w231031 (P ^ j) = j • w231031 P := rfl

private theorem w366790 {g D D' : ℕ} {H H' : ℝ} {Ω : w630365.w137641 g} (h : w202907 Ω D H)
    (hD : D ≤ D') (hH : H ≤ H') : w202907 Ω D' H' := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hD, c.trans hH⟩

private theorem w623600.v207317 {g k Γ} {X : w544855 g k Γ} {D H} (h : X.w623600 D H) : 1 ≤ H := by
  obtain ⟨S, -, h⟩ := h.w473136
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans h

private theorem w281528.mono {g k Γ} {X : w544855 g k Γ} {S T} (h : w281528 X S) (le : S ⊆ T) :
    w281528 X T := fun r r₀ hr F hF z => h r r₀ hr F hF fun x hx => z x (le hx)

private theorem w223226 (w395860 : w194368) (free : w221754) (rules : w379968) (w013556 : w656138)
    (principal : w532961) (w691511 : w955403) (lift : w860681) (law : w895648) (w898501 : w166705)
    (point : w044291) {e C} (w771921 : w564828 e C) {c : A.w874488 m} {P : A.v801307} {q : ℝ}
    (hq : c.w938576 P q) {ε : w340002 →+* ℂ} {U} {t : Fin (dim A.w521366.w944370) → _}
    {u : _ →+ w300491 _ (ε.comp (algebraMap K w340002))} (hu : w236420 (X := A.w521366.w944370) (U := U) t u) :
    ∃ (k : ℕ) (Z : w890608 (w961102 c) u k) (X : _) (a : _) (W : w544855 (8 * A.v931964) 1 _) (ψ : Hom X W)
      (χ : Hom W X), Z.w408901 (e := ε) X ∧ (∀ j : ℤ, Z.w992691 (j • w231031 P) (j • a) ∧
        (j • a ∈ X.v610481 ↔ j • w231031 P = 0)) ∧ ψ.v917309 ∧
        (∀ x, χ.real (ψ.real x) = x) ∧ 0 ≤ q ∧ W.v728938 (ψ.real a) (w527032 e C (8 * A.v931964) (finrank ℚ K)) q := by
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (w961102 c) U t u hu
  obtain ⟨X, hX⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨w129731, ne, -⟩ := w898501 K _ ε m _ U t u hu k Z X hX
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z X (w231031 P) hX
  obtain ⟨W, ψ, χ, hψ, hχ⟩ := principal _ _ _ X
  have index := w560821 (K := K) (e := ε)
  have height : X.w914227 a q := by
    refine (rules _ _ _ X a q fixed).1 2 _ Z.v586606 index.1 w129731 ne fun δ δ₀ => ?_
    filter_upwards [hq.eventually_lt_const (show q < q + δ / 4 by linarith), eventually_gt_atTop 0] with j hj j₀
    intro L _ _ i y hy
    obtain ⟨⟨x, hx⟩, e₁, -⟩ := ((w395860.1 K A).2 (P ^ j)).2 m c
    obtain ⟨⟨x', hx'⟩, e₂, -⟩ := ((w395860.1 K A).2 (P ^ j)⁻¹).2 m c
    obtain ⟨w, hw, e₃⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    have e₄ := free _ L K i _ _ y w hy hw
    have L₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
    rw [e₁ x hx, e₂ x' hx', div_lt_iff₀ (by positivity), ← add_div] at hj
    rw [← div_le_iff₀' L₀, e₄, e₃, mul_div_assoc]
    push_cast
    linarith
  have pass := w013556 _ _ _ W _ _ X ψ a hψ
  exact ⟨k, Z, X, a, W, ψ, χ, hX, fun j => ⟨(ha j).1, (ha j).2.1⟩, hψ, hχ, height.1,
    w691511 e C w771921 _ _ W _ _ q index.1 index.2 (pass.1.2 fixed) ((pass.2 index.1 fixed q).2 height)⟩

omit [NumberField K] in
private theorem v883496 (σ : K →+* ℂ) : ∃ ε : w340002 →+* ℂ, ε.comp (algebraMap K w340002) = σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K w340002 := .tower_top (K := ℚ) K
  exact ⟨_, (IsAlgClosed.lift : w340002 →ₐ[K] ℂ).comp_algebraMap⟩

private theorem w774655 (A : w864268 K) : ∃ (ε : w340002 →+* ℂ) (U : _) (t : Fin (dim A.w521366.w944370) → _)
    (u : _ →+ w300491 _ (ε.comp (algebraMap K w340002))), w236420 (X := A.w521366.w944370) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (w340002 →+* ℂ) := ⟨(IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((w630365.w395860.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K w340002))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem w239234 (e C : ℕ → ℕ → ℕ) (g d : ℕ) : 128 * w527032 e C (8 * g) d ≤ w011735 e C g d ∧
    d * w527032 e C (8 * g) d ≤ w011735 e C g d := by
  unfold w011735
  constructor <;> gcongr <;> omega

private theorem v806892 {g k G Γ} {X : w544855 g k Γ} {W : w544855 G 1 Γ} {ψ : Hom X W} {χ : Hom W X}
    (h : ∀ x, χ.real (ψ.real x) = x) {ν : ℕ} {a} (o : ν • ψ.real a ∈ W.v610481) : ν • a ∈ X.v610481 := by
  have := χ.w786240 o
  rwa [map_nsmul, h] at this

private theorem w048309 (dense : w978900) (w124561 : w110572) {c : A.w874488 m}
    {P : A.v801307} {ε : w340002 →+* ℂ} {U} {t : Fin (dim A.w521366.w944370) → _} {u : _ →+ w300491 _ (ε.comp (algebraMap K w340002))}
    (hu : w236420 (X := A.w521366.w944370) (U := U) t u) {k} {Z : w890608 (w961102 c) u k} {X} (hX : Z.w408901 (e := ε) X)
    {a} (ha : Z.w992691 ((1 : ℤ) • w231031 P) ((1 : ℤ) • a)) (h : w864268.IsDense (w864268.w324889 P)) :
    w281528 X (.range fun ρ : Hom X X => ρ.real a) := by
  rw [one_smul, one_smul] at ha
  choose ρ hρ using fun f => w124561 K _ ε m _ U t u hu k Z X f hX
  refine (dense K _ ε m _ U t u hu k Z X _ (fun f : A.toGrp ⟶ A.toGrp => w231031 (P ≫ f.hom.hom)) (fun f => (ρ f).real a)
    hX (fun f => ?_) fun O hO => ?_).mono (Set.range_comp_subset_range ρ fun ρ : Hom X X => ρ.real a)
  · refine (congrArg (·.left) (hρ f a)).trans ?_
    exact (congrArg (· ≫ f.hom.hom.left) ha).trans (Category.assoc _ _ _)
  · obtain ⟨_, ⟨f, rfl⟩, hf⟩ := h O hO
    exact ⟨f, hf⟩

private theorem w119180 {B : ℕ → ℕ → ℕ} (w757149 : w630365.w893907 B) {c'}
    (linear : w630365.v849713 c') : w630365.w636816 fun g d => B g d * (c' (g, d, 1) + 1) := by
  intro K _ A m c P q hq g₀ h σ Λ hΛ
  obtain ⟨S, hS, sum⟩ := w757149 K A m c P q hq g₀ h
  obtain ⟨h₁, h₂⟩ := linear K A S σ Λ 1 hS hΛ one_ne_zero
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  beta_reduce
  generalize B A.v931964 (finrank ℚ K) = B at sum ⊢
  generalize c' (A.v931964, finrank ℚ K, 1) = D at h₁ h₂ ⊢
  have B₁ : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at sum
    linarith)
  have hD : D ≤ B * (D + 1) := by nlinarith
  have hH : D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) ≤
      (B * (D + 1) : ℕ) * (q + Real.log |(discr K : ℝ)|) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hD) D₀
    have := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) D)
    push_cast at *
    nlinarith
  exact ⟨h₁.imp fun _ o => ⟨o.1, w366790 o.2 hD hH⟩, fun Ω o => w366790 (h₂ Ω o) hD hH⟩

omit [NumberField K] in
private theorem w115870 {B : w589644 K} {ε : w340002 →+* ℂ} {g k g' k' : ℕ} {c : w874488 B.X (Fin m)}
    {u : (Fin g → ℂ) →+ w300491 B (ε.comp (algebraMap K w340002))} {Z : w890608 c u k} {X} (hX : Z.w408901 X)
    {Ω : w630365.w137641 g'} {N : Matrix (Fin g') (Fin g) ℂ} {Q : Matrix (Fin g) (Fin g') ℂ} (w808578 : Q * N = k' • 1)
    (hN : ∀ x ∈ X.v610481, ∃ l, N *ᵥ w443008 X.Ω x = w443008 Ω.1 (w502884 l))
    (hQ : ∀ l, ∃ x ∈ X.v610481, Q *ᵥ w443008 Ω.1 (w502884 l) = w443008 X.Ω x) : w630365.w708679 u.ker Ω k' := by
  have unit := Z.det_ne_zero.isUnit
  obtain ⟨R, hR⟩ := Z.w499241.w867373
  rw [hX.period] at hN hQ
  refine ⟨N * Z.linear⁻¹, Z.linear * Q, ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, w808578, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      mul_nonsing_inv _ unit]
  · obtain ⟨x, hx⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    rw [hR] at hx
    obtain ⟨l, hl⟩ := hN x ((hX.periods x).2 (by
      rw [Z.w673644, hx, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
      exact hz))
    exact ⟨Sum.elim l.1 l.2, (w357067.w664428.w996971 Ω.1 _).symm.trans (hl.symm.trans (by rw [hx, mulVec_mulVec]))⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, e₁⟩ := hQ (n ∘ Sum.inl, n ∘ Sum.inr)
    rw [w357067.w664428.w996971] at e₁
    have := (hX.periods x).1 hx
    rw [Z.w673644, ← e₁, mulVec_mulVec] at this
    exact this

section

variable (w395860 : w194368) (free : w221754) (rules : w379968) (w013556 : w656138)
  (principal : w532961) (w691511 : w955403) (lift : w860681) (law : w895648) (w898501 : w166705)
  (point : w044291) {e C : ℕ → ℕ → ℕ} (w771921 : w564828 e C)
include w395860 free rules w013556 principal w691511 lift law w898501 point w771921

private theorem w584204 : w630365.w382763 (w011735 e C) := fun K _ A m c P q hq => by
  obtain ⟨ε, U, t, u, hu⟩ := w774655 A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, w366876, hν, h⟩ :=
    w223226 w395860 free rules w013556 principal w691511 lift law w898501 point w771921 hq hu
  have B := (w239234 e C A.v931964 (finrank ℚ K)).1
  refine h.imp (fun o => ⟨ν, w366876, by omega, ?_⟩) fun ⟨_, _, _, _, Y, _, _, _, _, low⟩ => (w623600.v207317 low).trans ?_
  · have := (ha ν).2.1 (natCast_zsmul a ν ▸ v806892 hχ o)
    rwa [natCast_zsmul] at this
  · gcongr
    omega

variable (w946033 : v234420) (dense : w978900) (w124561 : w110572)
include w946033 dense w124561

private theorem w296683 (w312980 : w965117) (good : w853085) :
    w630365.w893907 (w011735 e C) := fun K _ A m c P q hq g₀ h => by
  obtain ⟨ε, U, t, u, hu⟩ := w774655 A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, w366876, -, hν⟩ :=
    w223226 w395860 free rules w013556 principal w691511 lift law w898501 point w771921 hq hu
  obtain ⟨off, on⟩ := w946033 _ _ _ X a ν g₀ w366876.ne' (w048309 dense w124561 hu hX (ha 1).1 h)
  obtain ⟨g', -, k', -, Y, φ, b, -, hb, low⟩ := hν.resolve_left fun o => off (v806892 hχ o)
  obtain ⟨S, hS, sum⟩ := low.w473136
  obtain ⟨T, hT, out⟩ := (w312980 K).2.2 S
  replace hb := χ.w786240 hb
  rw [map_sub, map_nsmul, hχ] at hb
  refine ⟨T, fun w hw => w630365.w032898.2 (w293838.w032898.2 (good K _ ε m _ U t u hu k Z X S w hX
    (on _ _ Y (χ.comp φ) b hb S hS) (out w hw))), ?_⟩
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (w239234 e C A.v931964 (finrank ℚ K)).2) q₀
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left sum (zero_le_one.trans d₁)]

private theorem w188078 (inside : w333016) (classical : w991502) {c : A.w874488 m} {P : A.v801307} {q : ℝ}
    (hq : c.w938576 P q) (g₀ : dim A.w521366.w944370 ≠ 0)
    (h : w864268.IsDense (w864268.v577469 P)) {ε : w340002 →+* ℂ} {U} {t : Fin (dim A.w521366.w944370) → _}
    {u : _ →+ w300491 _ (ε.comp (algebraMap K w340002))} (hu : w236420 (X := A.w521366.w944370) (U := U) t u) :
    ∃ h ≤ 8 * A.v931964, ∃ (Ω : w630365.w137641 h) (k : ℕ), 0 < k ∧
      k ≤ w011735 e C A.v931964 (finrank ℚ K) ∧ w630365.w708679 u.ker Ω k ∧ w202907 Ω
        (w011735 e C A.v931964 (finrank ℚ K)) (w011735 e C A.v931964 (finrank ℚ K) * q) := by
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, hψ, hχ, q₀, ν, w366876, -, hν⟩ :=
    w223226 w395860 free rules w013556 principal w691511 lift law w898501 point w771921 hq hu
  have off := (w946033 _ _ _ X a ν g₀ w366876.ne' (w048309 dense w124561 hu hX (ha 1).1 fun O hO =>
    (h O hO).imp fun _ o => ⟨((w395860.1 K A).2 P).1 o.1, o.2⟩)).1
  obtain ⟨g', hg', k', hk', Y, φ, b, hφ, hb, low⟩ := hν.resolve_left fun o => off (v806892 hχ o)
  obtain ⟨N, Q, w808578, hN, hQ⟩ := inside _ _ _ X _ W ψ χ g' k' Y φ a b ν hψ hχ hφ w366876.ne'
    (dense K _ ε m _ U t u hu k Z X ℤ (fun j => j • w231031 P) (fun j => j • a) hX (fun j => (ha j).1) fun O hO => by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h O hO
      exact ⟨j, by rw [← w553342]; exact hj⟩) hb
  obtain ⟨L, _, _, i, y, hy, deg, height⟩ := low.w071700
  have B := (w239234 e C A.v931964 (finrank ℚ K)).1
  refine ⟨g', hg', ⟨Y.Ω, Y.w499241⟩, k', Y.ne_zero.bot_lt, by omega, w115870 hX w808578 hN hQ,
    w366790 (classical g' ⟨Y.Ω, Y.w499241⟩ L i y hy) (by omega) ?_⟩
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 B) q₀
  push_cast at this
  linarith

private theorem w437851 (inside : w333016) (classical : w991502) :
    w630365.w577163 (w011735 e C) := fun K _ A m c P q hq g₀ h σ Λ hΛ => by
  obtain ⟨ε, rfl⟩ := v883496 σ
  obtain ⟨u, U, t, rfl, h₁, h₂, h₃, h₄⟩ := hΛ
  exact w188078 w395860 free rules w013556 principal w691511 lift law w898501 point w771921 w946033 dense w124561
    inside classical hq g₀ h (t := t) (u := u) ⟨h₁, h₂, h₃, h₄⟩

end

theorem v940478 : w194368 → w221754 → w379968 → w656138 → w532961 → w965117 → w955403 →
    v234420 → w333016 → w860681 → w895648 → w166705 → w044291 → w978900 → w110572 → w853085 →
    w991502 → w451509 :=
  fun w395860 free rules w013556 principal w312980 w691511 w946033 inside lift law w898501 point dense w124561 good
    classical _ _ w771921 =>
  have w757149 := w296683 w395860 free rules w013556 principal w691511 lift law w898501 point w771921 w946033 dense
    w124561 w312980 good
  ⟨w584204 w395860 free rules w013556 principal w691511 lift law w898501 point w771921, w757149,
    w437851 w395860 free rules w013556 principal w691511 lift law w898501 point w771921 w946033 dense w124561
      inside classical, fun _ => w119180 w757149⟩

end w595962.v240081
