import P.M29731
import P.M66314

set_option autoImplicit false
noncomputable section
namespace w581521.w725849
open Matrix w581521.L w581521.w476069
open w692049 (w555103)
open Lie (v298013)
open v011509 (w112899 w931262)
open w380013 (w590302 Lift w237790)
open w556393 (w584435 w686899 v885827 w619142 w225860)
variable {n l p N : ℕ} {H : w555103 n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem w898268 (f : O →+* R) (a : O) (M : w427199 n O) : f.mapMatrix (a • M) = f a • f.mapMatrix M := by ext; simp
theorem w448436 (f : O →+* R) : f.mapMatrix (w237790 p H μ O) = w237790 p H μ R := by simp [w237790]
theorem w806072 (f : O →+* R) (ν) : f.mapMatrix (w225860 p H μ N ν O) = w225860 p H μ N ν R := by simp [w225860]
theorem w538806 {k : ℕ} {a b : w427199 n R} : w686899 p k a b ↔ ∃ E, a = b + (p : R) ^ k • E :=
  ⟨fun h => by
    choose E hE using fun i j => Ideal.mem_span_singleton.1 (h i j)
    exact ⟨of E, eq_add_of_sub_eq' (Matrix.ext hE)⟩,
  by rintro ⟨E, rfl⟩ i j; rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
theorem w179422 {ν} (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) (i) :
    0 ≤ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ 2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ≤ 4 * N := by
  have := abs_le.1 (hμ i); have := abs_le.1 (hν i)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> nlinarith [Int.natCast_nonneg N]
variable (p H μ σ) in
def Core : Prop := ∀ (O : Type) [CommRing O] (j : W →+* O) (φ : O →+* O) N (Γ w : w427199 n O), w590302 p O → (w584435 p O).IsMaximal → Lift p φ →
  w380013.w938593 p H (w095070 ⊤ μ) N Γ → w686899 p (2 * N) (Γ.map φ) (w * Γ) → ∃ x ∈ v885827 p H μ σ N, ∃ g, v298013 H.L g ∧ Γ * w237790 p H μ O ^ N = g * x.map j
variable (H) in
def w509195 (c : ℕ) : Prop := ∃ 𝒟 : Finset (w427199 n ℤ), ∀ (R : Type) [CommRing R] [IsLocalRing R], v364617 c (⊤ : Subring R) → ∀ g : w427199 _ R,
  v298013 H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k

theorem v537254 {V₀ : ValuationSubring ℚ} {ϖ : ℚˣ} (hϖ : ϖ.1 = p) (U : w931262 V₀ ϖ) (ι : V₀.toSubring →+* W) (hι : ∀ a, σ (ι a) = ι a)
    (γ : w112899 H V₀.toSubring) {c₀ : ℕ} (hc : IsUnit (c₀.factorial : V₀.toSubring)) (w109143 : w509195 H c₀) (hμ : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hp : p.Prime) : Core p H μ σ := by
  rintro O _ j φ N Γ w P M L ⟨h1, ⟨Γ', h2⟩, h3⟩ e
  obtain ⟨F, _, _, f, ψ, V, w778160, w379032, hψ, hV, w010919, w249014, as⟩ := w348245 P M hp L
  let c := Rat.castHom F
  obtain rfl : Units.map c ϖ = w778160 := Units.ext (by rw [w010919, ← map_natCast c, ← hϖ]; rfl)
  have w747542 := γ.map (j.comp ι)
  have δ := (w747542.map f).tow161820
  have γ₀ := (γ.map V₀.toSubring.subtype).tow161820
  have p0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have w069785 := pow_ne_zero N p0
  obtain ⟨g, eg⟩ : ∃ g, f.mapMatrix Γ = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ w069785 _).symm⟩
  obtain ⟨g', w022793⟩ : ∃ g, f.mapMatrix Γ' = (p : F) ^ N • g := ⟨_, (smul_inv_smul₀ w069785 _).symm⟩
  have cn : ∀ {a b : w427199 n F}, (p : F) ^ N • a = (p : F) ^ N • b → a = b := fun h => smul_right_injective _ w069785 h
  have gg : g * g' = 1 := cn (cn (by
    have := congrArg f.mapMatrix h2
    rwa [map_mul, eg, w022793, w898268, map_one, map_pow, map_natCast, smul_mul_assoc, mul_smul_comm, two_mul, pow_add, mul_smul] at this))
  have hg : v298013 H.L g := ⟨.of_mul_eq_one g' gg, w033987 fun i => cn (cn (by
    have := congrArg f.mapMatrix (h1 (Pi.single i 1))
    rwa [w898268, map_mul, map_mul, w895498, w895498, show f ∘ (Γ *ᵥ Pi.single i 1) = f.mapMatrix Γ *ᵥ Pi.single i 1 by ext; simp,
      show f ∘ Pi.single i 1 = Pi.single i 1 by ext; simp [Pi.single_apply], eg, map_pow, map_natCast, smul_mul_assoc, smul_mulVec,
      w758509, smul_mul_assoc, mul_smul_comm] at this))⟩
  have hs : g ∈ w681938 H F (w095070 ⊤ μ) := by
    rw [← inv_smul_smul₀ w069785 g, ← eg]
    exact Submodule.smul_mem _ _ (w401351 f fun a b h => not_not.1 (mt (h3 a b) h))
  obtain ⟨E, hE⟩ := w538806.1 e
  have w784294 : ψ.mapMatrix g = f.mapMatrix (w + E * Γ') * g := cn (by
    have := congrArg f.mapMatrix hE
    rw [show f.mapMatrix (Γ.map φ) = ψ.mapMatrix (f.mapMatrix Γ) from Matrix.ext fun _ _ => (hψ _).symm, map_add, map_mul, eg, w898268,
      w898268, map_pow, map_pow, map_natCast, map_natCast] at this
    rw [this, map_add, map_mul, w022793, add_mul, mul_assoc, smul_mul_assoc, mul_eq_one_comm.1 gg, smul_add, mul_smul_comm, mul_smul_comm,
      mul_one, two_mul, pow_add, mul_smul])
  have hw : f.mapMatrix (w + E * Γ') ∈ w939974 H f := w516623 w747542.tow161820 w379032 (by
    rw [← mul_one (f.mapMatrix _), ← gg, ← mul_assoc, ← w784294]
    exact w165106 (w468587 ψ hg) ⟨.of_mul_eq_one g (mul_eq_one_comm.1 gg), w954675.v308409 hg.2 gg⟩) fun _ _ => ⟨_, rfl⟩
  obtain ⟨r, hr⟩ := (hc.map (j.comp ι)).exists_left_inv
  have hr' := congrArg f hr
  rw [map_natCast, map_mul, map_natCast, map_one] at hr'
  obtain ⟨𝒟, w109143⟩ := w109143
  obtain ⟨d, -, k, hk, e1⟩ := ((w109143 F (v011509.w035940 (.of_mul_eq_one_right _ hr')) g).1 hg).exists
  obtain ⟨m, hm, w674330⟩ := v467982 (M := v081207 r d) (c := c) hψ w747542 γ₀ w379032 as hV w249014 hg (w749008 δ.two ▸ hk) (by
    rw [w440529, v081207, smul_mul_assoc, ← e1, smul_smul, hr', one_smul]) hs hw w784294
  obtain ⟨ν, -, k₁, hk₁, k₂, hk₂, e2⟩ := γ.w686410 U hm
  obtain ⟨K, hK, rfl⟩ := v011509.w036939 γ.two hk₁
  obtain ⟨K', hK', rfl⟩ := v011509.w036939 γ.two hk₂
  have tr : ∀ K : w427199 n V₀.toSubring, c.mapMatrix (V₀.toSubring.subtype.mapMatrix K) = f.mapMatrix ((j.comp ι).mapMatrix K) :=
    fun K => Matrix.ext fun _ _ => (w652169 _ (f.comp (j.comp ι)) _).symm
  have ia : ∀ K ∈ G H (w095070 ⊤ μ) ⊤, f.mapMatrix ((j.comp ι).mapMatrix K) ∈ w939974 H f := fun K a => ⟨_, w468587 _ (γ.tow161820.w667625 a), rfl⟩
  obtain ⟨A, hA, eA⟩ := mul_mem w674330 (ia _ hK')
  have w694113 := v011509.w082909 (H := H) (R := F) ν (Units.map (c : ℚ →* F) ϖ)
  nth_rw 1 [← w956639] at w694113
  rw [e2, map_mul, map_mul, tr, tr, mul_assoc, mul_assoc, mul_eq_one_comm] at w694113
  have w033666 : g = f.mapMatrix A * (H.w857491 (-ν) (Units.map c ϖ) * f.mapMatrix ((j.comp ι).mapMatrix K)) := by
    rw [eA]; simp only [mul_assoc] at w694113 ⊢; rw [w694113, mul_one]
  have w747348 : ∀ i, H.wt i ⬝ᵥ ν ≤ N := fun i => by
    obtain ⟨_, ⟨A', -, rfl⟩, -, a1⟩ := w694524 (f := f) ⟨A, hA, rfl⟩
    obtain ⟨_, ⟨B, -, rfl⟩, a2, -⟩ := w694524 (ia _ hK)
    have : f.mapMatrix (A' * Γ * B) = (p : F) ^ N • H.w857491 (-ν) (Units.map c ϖ) := by
      rw [map_mul, map_mul, eg, w033666, mul_smul_comm, ← mul_assoc, a1, one_mul, smul_mul_assoc, mul_assoc, a2, mul_one]
    have := (v011509.w904076 (A := V.toSubring) (ϖ := Units.map c ϖ) (r := N + H.wt i ⬝ᵥ -ν) (w010919 ▸ natCast_mem _ p) fun h => by
      obtain ⟨b, hb⟩ := (hV _).1 h
      exact v885041 M (.of_mul_eq_one b (w379032 (by rw [map_mul, hb, map_natCast, ← w010919, map_one, Units.mul_inv])))).1
        ((hV _).2 ⟨_, (congrFun (congrFun this i) i).trans (by
          rw [Matrix.smul_apply, w555103.w857491, diagonal_apply_eq, _root_.zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val, w010919,
            smul_eq_mul])⟩)
    rw [dotProduct_neg] at this; omega
  have w583709 : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N := fun i => abs_le.2 ⟨by
    obtain ⟨j, hj⟩ := v011509.w224517 γ.w739279 i
    have := w747348 j
    rw [v011509.w964868 hj] at this; omega, w747348 i⟩
  refine ⟨_, ⟨ν, ι.mapMatrix K, ⟨w558780 ι γ.two hK, Matrix.ext fun _ _ => hι _⟩, w583709, rfl⟩, A, hA, m768693 w379032 ?_⟩
  have w396367 : (p : F) ^ N • (H.w857491 (-ν) (Units.map c ϖ) * diagonal fun i => ((p : F) ^ (1 - H.wt i ⬝ᵥ μ).toNat) ^ N) = w225860 p H μ N ν F := by
    rw [w555103.w857491, diagonal_mul_diagonal, ← diagonal_smul]
    refine congrArg diagonal (funext fun i => ?_)
    have := abs_le.1 (hμ i)
    rw [Pi.smul_apply, smul_eq_mul, Units.val_zpow_eq_zpow_val, w010919, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      ← zpow_add₀ p0, ← zpow_add₀ p0, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (w179422 hμ w583709 i).1,
      dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul]
    congr 1; ring
  rw [← RingHom.mapMatrix_apply, map_mul, map_mul, map_mul, map_mul, w806072, w806072, map_pow, w448436, ← w396367, eg, w033666, w237790, diagonal_pow,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]
  exact congrArg (fun x => _ • (_ * (_ * x))) (w241062 (w401351 f (w401351 _ (v011509.w433694 hK))) fun z => ((p : F) ^ (1 - z).toNat) ^ N)

theorem w370779 (w644784 : w380013.w460388) (s : w380013.w681938) (c₁ : ℕ) : ∃ c, 0 < c ∧ ∀ p (e : w380013.Loc p), e.tow681938 = s → c < p → c₁ < p ∧ p.Prime ∧ w590302 p e.W ∧
    (w584435 p e.W).IsMaximal ∧ Lift p e.w836620 ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.w836620 ∧ ∃ c₀, w509195 e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → w753623 e.H R ∧ w112899 e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.w858857
  obtain ⟨b, -, hb⟩ := w337615 _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := w644784.2 p e
  have w109143 : w509195 e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → w753623 e.H R ∧ w112899 e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (w858303 hp u (by omega)), w858303 hp u (by omega)⟩
  have M : (w584435 p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [w584435, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := v011509.w145921 d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have w087246 := q (e.W.comap c).toSubring fun u => v885041 M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, v537254 (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) w087246.2.1 w087246.2.2 w109143 hμ hp, b, w109143, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end w581521.w725849
