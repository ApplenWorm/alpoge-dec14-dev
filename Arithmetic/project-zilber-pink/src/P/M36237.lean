import P.M82148

set_option autoImplicit false
noncomputable section
namespace w810138.w250134
open Polynomial

def w497977 (f : ℕ → ℕ) : Prop := ∃ c : ℕ, ∀ W, 2 ≤ W → f W ≤ W ^ c
theorem w497977.const (k : ℕ) : w497977 fun _ => k := ⟨k, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)⟩
theorem w497977.v011996 : w497977 fun W => W := ⟨1, fun _ _ => by simp⟩
theorem w497977.mul {f g : ℕ → ℕ} : w497977 f → w497977 g → w497977 fun W => f W * g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b, fun W h => by rw [pow_add]; exact Nat.mul_le_mul (ha W h) (hb W h)⟩
theorem w497977.pow {f : ℕ → ℕ} (k : ℕ) : w497977 f → w497977 fun W => f W ^ k
  | ⟨a, ha⟩ => ⟨a * k, fun W h => by rw [pow_mul]; exact Nat.pow_le_pow_left (ha W h) k⟩
theorem w497977.add {f g : ℕ → ℕ} : w497977 f → w497977 g → w497977 fun W => f W + g W
  | ⟨a, ha⟩, ⟨b, hb⟩ => ⟨a + b + 1, fun W h => by
    have h1 := (ha W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have h2 := (hb W h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    have h3 := Nat.mul_le_mul_left (W ^ (a + b)) h
    rw [pow_succ]; show f W + g W ≤ _; omega⟩

def w488775 (x : ℝ) (Y : ℕ) : Prop := 0 ≤ x ∧ x ≤ 2 ^ Y
theorem w488775.mul {x y : ℝ} {a b : ℕ} (h : w488775 x a) (h' : w488775 y b) : w488775 (x * y) (a + b) :=
  ⟨mul_nonneg h.1 h'.1, by rw [pow_add]; exact mul_le_mul h.2 h'.2 h'.1 (by positivity)⟩
theorem w488775.pow {x : ℝ} {a k m : ℕ} (h : w488775 x a) (hk : k ≤ m) : w488775 (x ^ k) (a * m) :=
  ⟨pow_nonneg h.1 k, (pow_le_pow_left₀ h.1 h.2 k).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left a hk))⟩
theorem w488775.v284890 {m Y : ℕ} (h : m ≤ Y) : w488775 m Y :=
  ⟨by positivity, by exact_mod_cast h.trans Nat.lt_two_pow_self.le⟩
theorem w488775.w504903 (Y : ℕ) : w488775 (2 ^ Y) Y := ⟨by positivity, le_rfl⟩
theorem w488775.v224196 (Y : ℕ) : w488775 (2 * 2 ^ Y) (Y + 1) := ⟨by positivity, by rw [pow_succ']⟩
theorem w488775.le {x : ℝ} {a b : ℕ} (h : w488775 x a) (l : a ≤ b) : x ≤ 2 ^ b := h.2.trans (pow_le_pow_right₀ one_le_two l)

variable {L : Type} [Field L] [CharZero L] {n : ℕ}

theorem v957874 (sg : w046919) {μ τ : Type} [Fintype μ] [Fintype τ] {y : Fin n → L} (hy : AlgebraicIndependent ℚ y)
    (c : μ → τ → L) (G : μ → τ → MvPolynomial (Fin n) ℚ) (F : μ → τ → MvPolynomial (Fin n) ℤ) (α β : τ → L)
    (hα : ∀ t, α t ≠ 0) (hβ : ∀ t, β t ≠ 0) (hG : ∀ m t, w482091 y (G m t) = α t * c m t)
    (hF : ∀ m t, w059768 y (F m t) = β t * c m t) {D B : ℕ} (hD : ∀ m t i, (G m t).degreeOf i ≤ D) (w747348 : 1 ≤ B)
    (hB : ∀ m t s, |(F m t).coeff s| ≤ B) (hc : Fintype.card τ * (D + 1) ^ n < Fintype.card μ) :
    ∃ x : μ → ℤ, x ≠ 0 ∧ (∀ t, ∑ m, x m * c m t = 0) ∧
      ∀ m, |x m| ≤ ((Fintype.card μ * B) ^ Fintype.card μ : ℕ) := by
  classical
  let A : Matrix (τ × (Fin n → Fin (D + 1))) μ ℚ := fun r m =>
    (G m r.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (r.2 i : ℕ))
  obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := A.mulVecLin) (by simpa using hc))
  have h1 : ∀ t, ∑ m, MvPolynomial.C (x m) * G m t = 0 := fun t => by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_zero]
    by_cases hs : ∀ i, s i ≤ D
    · have := congrFun (LinearMap.mem_ker.1 hx) (t, fun i => ⟨s i, Nat.lt_succ_of_le (hs i)⟩)
      change ∑ m, (G m t).coeff (Finsupp.equivFunOnFinite.symm ⇑s) * x m = 0 at this
      simpa [mul_comm] using this
    · refine Finset.sum_eq_zero fun m _ => ?_
      rw [MvPolynomial.notMem_support_iff.1 fun h => hs fun i =>
        (MvPolynomial.monomial_le_degreeOf i h).trans (hD m t i), mul_zero]
  have h2 : ∀ t, ∑ m, (x m : L) * c m t = 0 := fun t => by
    have := congrArg (w482091 y) (h1 t)
    simp only [map_sum, map_mul, hG, map_zero, mul_left_comm _ (α t), ← Finset.mul_sum] at this
    simpa using (mul_eq_zero.1 this).resolve_left (hα t)
  have h3 : ∀ t, ∑ m, MvPolynomial.C (x m) * MvPolynomial.map (algebraMap ℤ ℚ) (F m t) = 0 := fun t =>
    algebraicIndependent_iff_injective_aeval.1 hy (by
      simp only [map_sum, map_mul, MvPolynomial.aeval_map_algebraMap, ← w576856, hF, map_zero,
        mul_left_comm _ (β t), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ (by simpa using h2 t))
  obtain ⟨z, z0, hz, hb⟩ := sg (τ × (Fin n →₀ ℕ)) μ (fun r m => (F m r.1).coeff r.2) B w747348 (fun r m => hB m r.1 r.2)
    ⟨x, x0, fun r => by
      have := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff r.2) (h3 r.1)
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] at this
      simpa [mul_comm] using this⟩
  refine ⟨z, z0, fun t => ?_, hb⟩
  have h4 : ∑ m, MvPolynomial.C (z m) * F m t = 0 := by
    ext s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simpa [mul_comm] using hz (t, s)
  have := congrArg (w059768 y) h4
  simp only [map_sum, map_mul, hF, map_zero, mul_left_comm _ (β t), ← Finset.mul_sum] at this
  simpa using (mul_eq_zero.1 this).resolve_left (hβ t)

theorem w008651 {ι Γ : Type} [DecidableEq ι] [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} (B : Finset ι)
    (a r : ι → L) (hr : ∀ i, v (r i) ≤ 1) {γ : Γ} (h : ∀ k < B.card, v (∑ i ∈ B, a i * r i ^ k) ≤ γ) {i₀ : ι}
    (hi : i₀ ∈ B) : v (a i₀ * ∏ σ ∈ B.erase i₀, (r i₀ - r σ)) ≤ γ := by
  have key : ∀ (S : Finset ι) (k : ℕ), S.card + k < B.card →
      v (∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k) ≤ γ := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro k hk; simpa using h k (by simpa using hk)
    | insert s S hs ih =>
      intro k hk
      rw [Finset.card_insert_of_notMem hs] at hk
      have e : ∑ i ∈ B, a i * (∏ σ ∈ insert s S, (r i - r σ)) * r i ^ k =
          ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ (k + 1) -
            r s * ∑ i ∈ B, a i * (∏ σ ∈ S, (r i - r σ)) * r i ^ k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_insert hs]; ring
      rw [e]
      refine v.map_sub_le (ih _ (by omega)) ?_
      rw [v.map_mul]; exact (mul_le_of_le_one_left' (hr s)).trans (ih _ (by omega))
  have := key (B.erase i₀) 0 (Finset.card_erase_lt_of_mem hi)
  rwa [Finset.sum_eq_single_of_mem i₀ hi fun i h1 h2 => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨h2, h1⟩) (sub_self _)]; simp, pow_zero, mul_one] at this

theorem w291537 {ι : Type} {f g : ι → L} (h : LinearIndependent ℚ f) (e : ∀ i, f i = g i) :
    LinearIndependent ℚ g := funext e ▸ h

theorem w012131 {K : Type} [Field K] [Algebra K L] (u : L) (c : Fin (minpoly K u).natDegree → K)
    (h : ∑ k, algebraMap K L (c k) * u ^ (k : ℕ) = 0) (k : Fin (minpoly K u).natDegree) : c k = 0 :=
  Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := K) u) c (by simpa only [Algebra.smul_def] using h) k

theorem w329364 {σ : Type} [Fintype σ] [DecidableEq σ] {T : σ → L} (hT : AlgebraicIndependent ℚ T) (u : L) (D : ℕ)
    (z : (σ → Fin D) × Fin (v957260 T u) → ℤ) (h : ∑ m, (z m : L) * ((∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)) = 0) :
    z = 0 := by
  have h1 : LinearIndependent ℚ fun m : σ → Fin D => ∏ i, T i ^ (m i : ℕ) :=
    w291537 (((MvPolynomial.basisMonomials σ ℚ).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraicIndependent_iff_injective_aeval.1 hT))).comp
      (fun m : σ → Fin D => Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)) fun m m' e =>
        funext fun i => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective e) i)) fun m => by
      simp [MvPolynomial.aeval_monomial, Finsupp.prod_fintype]
  funext m
  rw [Fintype.sum_prod_type_right] at h
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  have h2 : ∑ a : σ → Fin D, (z (a, m.2) : L) * ∏ i, T i ^ (a i : ℕ) = 0 := congrArg Subtype.val
    (w012131 (K := v436134 T) u (fun k => ⟨∑ a : σ → Fin D, (z (a, k) : L) * ∏ i, T i ^ (a i : ℕ), sum_mem fun a _ =>
      mul_mem (intCast_mem _ _) (prod_mem fun i _ => pow_mem (w176578 T i) _)⟩) h m.2)
  have := Fintype.linearIndependent_iff.1 h1 (fun a => (z (a, m.2) : ℚ)) (by simpa [Algebra.smul_def] using h2) m.1
  exact_mod_cast this

theorem w471771 (p1 : w047994) (w042049 : w645496) (sg : w046919) (refl : w929370) (ext : w745613) (h4 : w836303) (w911673 : w009958) (prim : w053640)
    (w739387 : w771909) (w066388 : w192061) (w436514 : w431109) : w092639 := by
  intro n
  obtain ⟨c₀, w436514⟩ := w436514
  let w539497 : ℕ → ℕ := fun W => (n + 4) * W ^ 3
  let f1 : ℕ → ℕ := fun W => (w539497 W + 1) * w539497 W * (2 * w539497 W) + w539497 W ^ c₀
  let f2 : ℕ → ℕ := fun W => w539497 W + (w539497 W + (f1 W + 1) * w539497 W)
  let w946490 : ℕ → ℕ := fun W => W ^ (n + 1) * W
  let w207706 : ℕ → ℕ := fun W => w946490 W + ((w946490 W + f2 W) * w946490 W + w539497 W * w539497 W) + (w539497 W + 1) * w539497 W
  have w034423 : w497977 w539497 := (w497977.const _).mul (w497977.v011996.pow 3)
  have w747348 : w497977 f1 := (((w034423.add (w497977.const 1)).mul w034423).mul ((w497977.const 2).mul w034423)).add (w034423.pow c₀)
  have w583709 : w497977 f2 := w034423.add (w034423.add ((w747348.add (w497977.const 1)).mul w034423))
  have w469344 : w497977 w946490 := (w497977.v011996.pow _).mul w497977.v011996
  obtain ⟨c, hc⟩ : w497977 w207706 := (w469344.add (((w469344.add w583709).mul w469344).add (w034423.mul w034423))).add ((w034423.add (w497977.const 1)).mul w034423)
  refine ⟨c, ?_⟩
  intro L _ _ _ T hT κ _ x X₂ C D₀ M N J O w216463 B w854993 hN hκ hx w513829 hC hS hO hB w361913
  classical
  have := hT.isAlgebraic_field
  obtain ⟨e, he, hu⟩ := prim (v436134 T) L κ x
  rw [← w854993] at he hu
  set u := ∑ i, (e i : L) * x i with w219420
  have hi : IsIntegral (v436134 T) u := Algebra.IsIntegral.isIntegral u
  have : FiniteDimensional (v436134 T) w216463 := hu ▸ IntermediateField.adjoin.finiteDimensional hi
  have hN' : v957260 T u = N := by rw [← hN, ← hu, IntermediateField.adjoin.finrank hi]; rfl
  have w198964 : u ∈ w216463 := hu ▸ IntermediateField.mem_adjoin_simple_self _ u
  have w740717 : ∀ i, T i ∈ w216463 := fun i => w216463.algebraMap_mem ⟨T i, w176578 T i⟩
  set W := X₂ + N + D₀ + M + 2 with hW
  have hc := hc W (by omega)
  obtain ⟨X, hX⟩ : ∃ X, X = w539497 W := ⟨_, rfl⟩
  have w247127 : (n + 4) * W ≤ X := hX ▸ Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) W)
  have w850106 : ∀ a b d, a ≤ W → b ≤ W → d ≤ W → a * (b * d) ≤ X := fun a b d ha hb hd => by
    calc _ ≤ W * (W * W) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hd)
      _ = 1 * W ^ 3 := by ring
      _ ≤ X := hX ▸ Nat.mul_le_mul_right _ (by omega)
  have w392929 : 4 * W ≤ X := (Nat.mul_le_mul_right W (by omega)).trans w247127
  have w705478 : (n + 1) * D₀ + 2 * N ≤ X := by
    have := Nat.mul_le_mul_left (n + 1) (show D₀ ≤ W by omega)
    have e : (n + 4) * W = (n + 1) * W + 3 * W := by ring
    omega
  have w538570 : ∀ Y : ℕ, (1 : ℝ) ≤ 2 ^ Y := fun Y => one_le_pow₀ one_le_two
  have w592866 : w357067 T u X₂ (2 ^ X) := (w357067.v078602 Finset.univ fun i _ => (((w357067.natCast (e i)).mono le_rfl (B' := (N : ℝ) ^ 2)
    (by exact_mod_cast hN ▸ he i)).mul (hx i))).mono (by omega)
    ((w488775.mul (a := X₂) ⟨by positivity, by exact_mod_cast hκ⟩ (((w488775.v284890 le_rfl).pow le_rfl).mul (w488775.w504903 X₂))).le (by omega))
  obtain ⟨sd, Δ, w024994, -, ⟨b, w582664, hb⟩, -⟩ := w739387 _ L T hT u X₂ _ (w538570 X) w592866
  rw [hN'] at sd w582664
  obtain ⟨a, Δ', rfl, w870431⟩ := (w042049 _ Δ 0 0 0).2.2 w024994
  obtain ⟨δ, hδ⟩ := w066388 _ L T hT (Pi.single 0 (T 0))
  have d0 : δ (T 0) = T 0 := by rw [hδ, Pi.single_eq_same]
  have d1 : ∀ i, i ≠ 0 → δ (T i) = 0 := fun i hi => by rw [hδ, Pi.single_eq_of_ne hi]
  choose g hg using w386903 w216463
  have w010438 : B.card ≤ N := (Finset.card_le_univ B).trans_eq ((AlgHom.card (v436134 T) w216463 L).trans hN)
  let μ := (Fin (n + 1) → Fin D₀) × Fin (v957260 T u)
  let mon : μ → L := fun m => (∏ i, T i ^ (m.1 i : ℕ)) * u ^ (m.2 : ℕ)
  have w217705 : ∀ m, mon m ∈ w216463 := fun m => mul_mem (prod_mem fun i _ => pow_mem (w740717 i) _) (pow_mem w198964 _)
  have sp : ∀ k ≤ N, w357067 T (u ^ k) (N * X₂) (2 ^ (X * X)) := fun k hk =>
    (w592866.pow k).mono (Nat.mul_le_mul_right _ hk) ((w488775.w504903 X).pow (by omega)).2
  have w942729 : ∀ m, w357067 T (mon m) ((n + 1) * D₀ + N * X₂) (2 ^ (X * X)) := fun m => by
    simpa using (w357067.v227210 Finset.univ fun i _ => ((w357067.v910903 (T := T) i).pow (m.1 i)).mono (D' := D₀) (B' := 1)
      (by simp) (by simp)).mul (sp m.2 (hN' ▸ m.2.2.le))
  have main := fun (m : μ) (t : Fin M × Fin B.card) => w526082 δ ext refl h4 w911673 hT d0 d1 hN w513829 hC hS hO hB g hg
    (Δ' ^ (2 * (w156585 N t.1).card)) (mul_mem (w217705 m) (pow_mem w198964 t.2)) (D := (n + 1) * D₀ + 2 * N * X₂)
    (D₁ := 2 * (w156585 N t.1).card * (N ^ 2 * X₂) + X ^ c₀) (e := a * (2 * (w156585 N t.1).card)) (k := t.1)
    (one_le_mul_of_one_le_of_one_le (w538570 _) (w538570 _)) (w538570 (f1 W))
    (((w942729 m).mul (sp t.2 (t.2.2.le.trans w010438))).mono (le_of_eq (by ring)) le_rfl) (by
      have cl : (w156585 N t.1).card ≤ X := (w971530 N t.1).trans (w850106 _ _ _ (by omega) (by omega) (by omega))
      have hq : w418758 ((∏ i, MvPolynomial.X (some i) ^ (m.1 i : ℕ)) * MvPolynomial.X none ^ (m.2 + t.2 : ℕ)) X (2 ^ X) :=
        fun s ρ r1 r2 => by
          simp only [map_mul, map_prod, map_pow, MvPolynomial.aeval_X, norm_mul, norm_prod, norm_pow]
          have w456038 : ∏ i, ‖s (some i)‖ ^ (m.1 i : ℕ) ≤ ρ ^ ((n + 1) * D₀) :=
            calc _ ≤ ∏ _i : Fin (n + 1), ρ ^ D₀ := by
                  gcongr ∏ _, ?_ with i
                  exact (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans (pow_le_pow_right₀ r1 (m.1 i).2.le)
              _ = _ := by simp [← pow_mul, mul_comm]
          have w475049 : ‖s none‖ ^ (m.2 + t.2 : ℕ) ≤ ρ ^ (2 * N) := (pow_le_pow_left₀ (norm_nonneg _) (r2 _) _).trans
            (pow_le_pow_right₀ r1 (by have := m.2.2; have := t.2.2; omega))
          refine w006661 (B := 1) (by positivity) ?_ r1 w705478 (w538570 X)
          rw [one_mul, pow_add ρ]; exact mul_le_mul w456038 w475049 (by positivity) (by positivity)
      have s1 := w436514 _ L T hT δ 0 d0 d1 u X _ (w156585 N t.1) (by omega) (w592866.mono (by omega) le_rfl) (by omega) hq cl
        fun p hp => by
          obtain ⟨-, w087246, w105579⟩ := (w864356 (e := p.1) (m := p.2)).1 hp
          have := w850106 1 p.1 t.1 (by omega) (by omega) (by omega)
          omega
      have s2 := ((w582664.pow (2 * (w156585 N t.1).card)).mul s1).mono le_rfl (B' := 2 ^ f1 W)
        (((((w488775.v224196 X).pow (m := X) (by have := w850106 1 N N (by omega) (by omega) (by omega); rw [sq]; omega)).pow
          (m := 2 * X) (by omega)).mul (w488775.w504903 _)).le (le_of_eq (by rw [hX])))
      rw [← mul_assoc, ← mul_pow, mul_comm b, hb] at s2
      simpa [mon, pow_add, mul_pow, pow_mul, mul_assoc] using s2)
  choose cc G F l w417284 w688451 w203289 w392273 using main
  have hκ' := w042532 (w920400 hT.1)
  have w125023 : Fintype.card μ = N * D₀ ^ (n + 1) := by simp [μ, hN', mul_comm]
  have w351312 : Fintype.card μ ≤ w946490 W := by
    rw [w125023, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
  obtain ⟨z, z0, hz, w965372⟩ := v957874 sg (w920400 hT.1) cc G F _ _ (fun t => pow_ne_zero _ (hκ'.v164908 (w642267 w513829)))
    (fun t => hκ'.v164908 (by rw [map_pow]; exact pow_ne_zero _ (w642267 w870431))) w688451 w392273
    (D := (n + 1) * D₀ + 2 * N * X₂ + (C + 1) * M) (B := 2 ^ f2 W)
    (fun m t i => (w417284 m t i).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ t.1.2.le) _)) Nat.one_le_two_pow
    (fun m t s => by
      have := ((p1 _ _ _ _ (w203289 m t)).2 s).trans (((w488775.v284890 (Y := X) (by omega)).mul ((w488775.v284890 (Y := X) (by omega)).mul
        ((w488775.v224196 _).pow (m := X) (by omega)))).le (b := f2 W) (le_of_eq (by rw [hX])))
      exact_mod_cast this) (by rw [w125023]; simpa using w361913)
  set Ψ := ∑ m, (z m : L) * mon m with hΨ
  have w193289 : Ψ ∈ w216463 := sum_mem fun m _ => mul_mem (intCast_mem _ _) (w217705 m)
  have w635076 : w301269 T u ∈ w216463 := by
    rw [w301269, v765269]; exact sum_mem fun i _ => mul_mem (w216463.algebraMap_mem _) (pow_mem w198964 i)
  have w321399 : Ψ ≠ 0 := fun e => z0 (w329364 hT.1 u D₀ z e)
  have w631462 := w357067.v078602 Finset.univ fun m _ => ((w357067.v456241 (T := T) (z m)).mono le_rfl
    (B' := (Fintype.card μ * 2 ^ f2 W) ^ Fintype.card μ) (by exact_mod_cast w965372 m)).mul (w942729 m)
  refine ⟨⟨Ψ * w301269 T u, mul_mem w193289 w635076⟩, fun e => mul_ne_zero w321399 (w472616 u) (congrArg Subtype.val e),
    (w631462.mul sd).mono (le_of_eq (by ring)) ((((w488775.v284890 w351312).mul ((((w488775.v284890 w351312).mul (w488775.w504903 _)).pow w351312).mul (w488775.w504903 _))).mul
      ((w488775.v224196 X).pow (m := X) (by omega))).le (le_trans (le_of_eq (by rw [hX])) hc)), fun ι hι => ?_⟩
  have d := w065117 hT.1 hO
  obtain ⟨hK, hL, hL'⟩ := hO.v341924 δ hT.1 d0 d1
  have w370381 : ∀ (g : L ≃ₐ[v436134 T] L), ∀ a ∈ w455416 T, O.valuation (g a) ≤ 1 := fun g a ha =>
    (O.valuation_le_one_iff _).2 (hO.w455416 (w961592 (g : L →+* L) (w521144 g) ha))
  have w684590 := w008651 (v := O.valuation) B (fun σ => g σ Ψ) (fun σ => g σ u) (fun σ => w370381 _ _ w592866.1)
    (γ := O.valuation (T 0) ^ M) (fun i hi => by
      have m1 : Ψ * u ^ i ∈ w455416 T := mul_mem w631462.1 (pow_mem w592866.1 i)
      obtain ⟨b, hb⟩ := d.v343061 hB M ⟨_, mul_mem w193289 (pow_mem w198964 i)⟩ fun σ => hO.w455416 (w033388 σ m1)
      simp only [← hg] at hb
      simp only [← map_pow (g _), ← map_mul (g _)]
      refine d.w018069 δ d0 hL hL' N M (O.valuation.map_sum_le fun σ _ => w370381 _ _ m1) hb fun k hk => ?_
      have e1 : w026565 δ (w156585 N k) (Ψ * u ^ i) = ∑ m, (z m : L) * w026565 δ (w156585 N k) (mon m * u ^ i) := by
        rw [hΨ, Finset.sum_mul, map_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [mul_assoc, w648725 δ (δ.map_intCast _)]
      have e2 : w026565 δ (w156585 N k) (∑ σ ∈ B, g σ (Ψ * u ^ i)) / T 0 ^ k = ∑ m, (z m : L) *
          (∑ σ ∈ B, g σ (w026565 δ (w156585 N k) (mon m * u ^ i)) / T 0 ^ k - cc m (⟨k, hk⟩, ⟨i, hi⟩)) := by
        simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, Finset.mul_sum]
        rw [Finset.sum_comm, map_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [w862795 δ _ (w778900 δ hK _), e1, map_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun m _ => by rw [map_mul, map_intCast, mul_div_assoc]
      refine (div_lt_one₀ (pow_pos d.v585129 k)).1 ?_
      change _ / O.valuation (T 0) ^ k < 1
      rw [← map_pow, ← map_div₀, e2]
      refine O.valuation.map_sum_lt one_ne_zero fun m _ => ?_
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (w557157 _ _)) (l m (⟨k, hk⟩, ⟨i, hi⟩))) hι
  have inj : Function.Injective fun σ => g σ u := fun σ σ' e =>
    IntermediateField.algHom_ext_of_eq_adjoin _ hu.symm fun y hy => by
      obtain rfl : y = u := hy
      rw [← hg, ← hg]; exact e
  obtain ⟨s, w410163, hs⟩ := w032248 (K := v436134 T) (g ι u)
  obtain ⟨s', rfl⟩ := Multiset.le_iff_exists_add.1 ((Multiset.le_iff_subset (((B.erase ι).nodup).map inj)).2
    (show (B.erase ι).val.map (fun σ => g σ u) ⊆ s from fun y hy => by
      obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 hy
      exact (hs _).2 ⟨fun e => Finset.ne_of_mem_erase hσ (inj e), g σ * (g ι)⁻¹, by simp⟩))
  rw [minpoly.algEquiv_eq, aeval_algHom_apply, Multiset.map_add, Multiset.prod_add, Multiset.map_map] at w410163
  rw [← hg]
  change O.valuation (g ι (Ψ * aeval u _)) ≤ _
  rw [map_mul (g ι), w410163, ← mul_assoc, map_mul]
  refine (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (multiset_prod_mem _ fun y hy => ?_))).trans w684590
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  obtain ⟨-, g', rfl⟩ := (hs r).1 (Multiset.mem_add.2 (.inr hr))
  exact sub_mem ((O.valuation_le_one_iff _).1 (w370381 _ _ w592866.1)) ((O.valuation_le_one_iff _).1 (w370381 (g' * g ι) _ w592866.1))

end w810138.w250134
