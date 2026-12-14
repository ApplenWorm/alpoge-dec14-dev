module
public import P.M18985

@[expose] public section

noncomputable section
namespace w439130.V.v756704
open w357961 MvPolynomial w357961.w560388.w846893 w439130.w966260.w738162
open w439130.w966260.Core (v827334)

namespace w768123
variable {Φ : Type} {s m : ℕ}

def w520191 : Φ ⊕ w650207 s m → v973332 (fun _ : v298554 Φ s => m + 1)
  | .inl g => ⟨(.inl (some g), 0), Nat.succ_pos m⟩
  | .inr (.inl (o, j)) => ⟨(.inr (.inl o), j), j.2⟩
  | .inr (.inr i) => ⟨(.inr (.inr i), 0), Nat.succ_pos m⟩

def w385426 : v973332 (fun _ : v298554 Φ s => m + 1) := ⟨(.inl none, 0), Nat.succ_pos m⟩

def w724118 (p : ℕ) (v : v973332 (fun _ : v298554 Φ s => m + 1)) : ℕ := p ^ v.1.2

def w650267 {K : Type} [CommRing K] (N : ℕ) (R : MvPolynomial (Φ ⊕ w650207 s m) K) :
    v129527 K (fun _ : v298554 Φ s => m + 1) :=
  ∑ b ∈ R.support, monomial (Finsupp.mapDomain w520191 b +
    Finsupp.single w385426 (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b)) (R.coeff b)

theorem w846341 (p : ℕ) [Fact p.Prime] (a : v174850 (fun _ : v298554 Φ s => m + 1)) :
    v957260 p (1 : v298554 Φ s → ℝ) a = (Finsupp.weight (w724118 p) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div, w724118, w269440, Pi.one_apply,
    one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

theorem w206755 (p : ℕ) (x : Φ ⊕ w650207 s m) :
    w724118 p (w520191 x) = (Sum.elim 1 (w112940 p) : Φ ⊕ w650207 s m → ℕ) x := by
  rcases x with g | ⟨o, j⟩ | i <;> simp [w724118, w520191, w112940]

theorem w969272 (p : ℕ) (b : Φ ⊕ w650207 s m →₀ ℕ) :
    Finsupp.weight (Sum.elim 1 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b =
      Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b +
        Finsupp.weight (Sum.elim 0 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b := by
  simp only [Finsupp.weight_apply]
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun x _ => ?_
  rcases x with g | x <;> simp

theorem w878470 (p : ℕ) (b : Φ ⊕ w650207 s m →₀ ℕ) (n : ℕ) :
    Finsupp.weight (w724118 p) (Finsupp.mapDomain w520191 b + Finsupp.single w385426 n) =
      Finsupp.weight (Sum.elim 1 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b + n := by
  rw [map_add, Finsupp.weight_single, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun i c => c • w724118 p i) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _)]
  simp only [w206755]
  simp [w724118, w385426]

theorem w552097 (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] (D k : ℕ)
    (R : MvPolynomial (Φ ⊕ w650207 s m) K) (hD : w548559.w821299 (Sum.elim 1 0) (D * p ^ m) R)
    (hk : w548559.w821299 (Sum.elim 0 (w112940 p)) (k * p ^ m) R) :
    w650267 (D * p ^ m) R ∈ w271546 p (fun _ : v298554 Φ s => m + 1) K 1 (D + k : ℕ) := by
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [w271546, mem_restrictSupport_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 ha)), Set.mem_setOf_eq, w846341,
    w878470, w969272]
  have h1 := hD b hb
  have h2 := hk b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [div_le_iff₀ hp]
  have : Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b +
      Finsupp.weight (Sum.elim 0 (w112940 p) : Φ ⊕ w650207 s m → ℕ) b +
      (D * p ^ m - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b) ≤ (D + k) * p ^ m := by
    rw [add_mul]; omega
  exact_mod_cast this

theorem w197166 {K S : Type} [CommRing K] [CommRing S] [Algebra K S] (N : ℕ)
    (R : MvPolynomial (Φ ⊕ w650207 s m) K) (hN : w548559.w821299 (Sum.elim 1 0) N R)
    (Z : v973332 (fun _ : v298554 Φ s => m + 1) → S) (y : Φ ⊕ w650207 s m → S) (a : S) (ha : a * Z w385426 = 1)
    (hg : ∀ g, y (.inl g) = a * Z (w520191 (.inl g))) (hl : ∀ x, y (.inr x) = Z (w520191 (.inr x))) :
    a ^ N * aeval Z (w650267 N R) = aeval y R := by
  conv_rhs => rw [R.as_sum]
  rw [w650267, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hle := hN b hb
  have hy : ∀ x, y x = a ^ ((Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) x) * Z (w520191 x) := by
    rintro (g | x) <;> simp [hg, hl]
  have w728137 : (b.prod fun x k => y x ^ k) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b * b.prod fun x k => Z (w520191 x) ^ k := by
    simp only [hy, mul_pow, Finsupp.prod_mul, ← pow_mul, Finsupp.weight_apply, smul_eq_mul]
    congr 1
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, Finsupp.prod]
    exact Finset.prod_congr rfl fun x _ => by rw [mul_comm]
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (h := fun i k => Z i ^ k) (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => Z i ^ k) (pow_zero _), w728137]
  have hsplit : a ^ N * Z w385426 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b) =
      a ^ Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b := by
    calc _ = a ^ (Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b +
          (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b)) *
          Z w385426 ^ (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b) := by
          rw [Nat.add_sub_cancel' hle]
      _ = _ := by rw [pow_add, mul_assoc, ← mul_pow, ha, one_pow, mul_one]
  calc _ = algebraMap K S (R.coeff b) * (a ^ N * Z w385426 ^
        (N - Finsupp.weight (Sum.elim 1 0 : Φ ⊕ w650207 s m → ℕ) b)) *
        b.prod fun x k => Z (w520191 x) ^ k := by ring
    _ = _ := by rw [hsplit]; ring

end w768123

open w768123 in
theorem w664557 : w664717 := by
  unfold w664717
  intro γ Φ B _ s 𝓜 I hM p _ c hc 𝒜 _ _ g ρ M hU l m D k Q κ w908336
  obtain ⟨R₀, hD, hk, hR₀⟩ := w908336
  refine ⟨w650267 (D * p ^ m) R₀, w552097 p D k R₀ hD hk, ?_⟩
  unfold v943885.w042895
  intro S _ _ T Θ v u c' hdl hW w298783
  obtain ⟨hfr, w432456, w402477, huniv⟩ := hU
  let τ : WittVector p (w080701.w702044 p) →+* WittVector p S := WittVector.map (algebraMap (w080701.w702044 p) S)
  have w577065 : w094771 I (τ ∘ c) := fun q hq => by
    have h := MvPolynomial.comp_aeval_apply (f := c) τ.toIntAlgHom q
    rw [hc q hq, map_zero] at h
    exact h.symm
  obtain ⟨χ₀, w859501, w325335⟩ := huniv (WittVector p S) τ T Θ v hdl hW w298783
  obtain ⟨-, hinv, hT, -, -⟩ := hM (WittVector p S) (τ ∘ c) T Θ v w577065 hdl hW w298783
  let χ : 𝒜 →+* TruncatedWittVector p (m + 1) S := (WittVector.truncate (m + 1)).comp χ₀
  have hχ : ∀ f, χ (M.gen f) = WittVector.truncate (m + 1) (v f) := fun f => by
    simp only [χ, RingHom.comp_apply, w325335]
  have hR := hR₀ S χ (u κ.side : WittVector p S) (fun i => κ.w719260 𝓜 v u (.inr (.inl (some i))))
    (fun i => (κ.w719260 𝓜 v u (.inr (.inr i))).coeff 0)
    (fun a => by simp only [χ, RingHom.comp_apply, w859501, RingHom.id_apply]; rfl)
    ((u κ.side).isUnit.map WittVector.constantCoeff)
    (fun i => by
      simp only [v943885.w719260, Sum.elim_inr, Sum.elim_inl, Option.elim]
      rw [← WittVector.mul_coeff_zero]
      have h : v (𝓜.inv (𝓜.fr κ.frame i)) *
          ((u κ.side ^ (κ.e i + κ.ε) : (WittVector p S)ˣ) : WittVector p S) *
          (v (𝓜.fr κ.frame i) * ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S)) =
          ((u κ.side : WittVector p S) ^ κ.ε) := by
        calc _ = (v (𝓜.fr κ.frame i) * v (𝓜.inv (𝓜.fr κ.frame i))) *
              ((u κ.side ^ (κ.e i + κ.ε) * u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) := by
              rw [Units.val_mul]; ring
          _ = _ := by
              rw [hinv, one_mul, ← zpow_add, show κ.e i + κ.ε + -κ.e i = (κ.ε : ℤ) by ring, zpow_natCast,
                Units.val_pow_eq_pow_val]
      rw [h, ← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply])
    (fun i => by
      rw [hfr, hχ, ← map_pow, ← map_mul]
      congr 1
      simp only [v943885.w719260, Sum.elim_inr, Sum.elim_inl, Option.elim]
      have h : (u κ.side : WittVector p S) ^ (κ.e i).toNat *
          ((u κ.side ^ (-κ.e i) : (WittVector p S)ˣ) : WittVector p S) =
          (u κ.side : WittVector p S) ^ (-κ.e i).toNat := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
          ← zpow_natCast (n := (-κ.e i).toNat), ← zpow_add]
        congr 2
        omega
      rw [← h]; ring)
  have w000881 : ev (w080701.w702044 p) _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q = ev (w080701.w702044 p) _ T Q := by
    simp only [ev]
    refine congrArg (fun F => aeval F Q) (funext fun w => ?_)
    rw [hfr, w432456, hχ, hT]
    have h := TruncatedWittVector.coeff_out (WittVector.truncate (m + 1) (T w.1.1)) ⟨w.1.2, w.2⟩
    rw [WittVector.coeff_truncate] at h
    exact h
  have hph : (χ (M.v054334 κ.frame)).coeff 0 = (v (𝓜.w353116 κ.frame)).coeff 0 := by
    rw [w402477, hχ, WittVector.coeff_truncate, Fin.val_zero]
  rw [w000881, hph] at hR
  have htop : (v κ.top).coeff 0 * (v (𝓜.inv κ.top)).coeff 0 = 1 := by
    rw [← WittVector.mul_coeff_zero, hinv, WittVector.one_coeff_zero]
  have heval := w197166 (D * p ^ m) R₀ hD (fun w => (κ.w719260 𝓜 v u w.1.1).coeff w.1.2)
    (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (w617962 p (u κ.side : WittVector p S)
      (fun i => κ.w719260 𝓜 v u (.inr (.inl (some i)))) fun i => (κ.w719260 𝓜 v u (.inr (.inr i))).coeff 0))
    ((v κ.top).coeff 0)
    (by simp only [w385426, v943885.w719260, Sum.elim_inl, Option.elim, one_mul]; exact htop)
    (fun f => by
      simp only [Sum.elim_inl, hχ, w520191, v943885.w719260, Option.elim]
      rw [WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero, mul_left_comm, htop, mul_one])
    (by rintro (⟨_ | i, j⟩ | i) <;> rfl)
  have w492985 : (u κ.side : WittVector p S).coeff 0 * (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 =
      1 := by
    rw [← WittVector.mul_coeff_zero, Units.mul_inv, WittVector.one_coeff_zero]
  have hg0 : (κ.w464261 𝓜 l D v u).coeff 0 = (v (𝓜.w353116 κ.frame)).coeff 0 ^ l * (v κ.top).coeff 0 ^ D *
      (((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N := by
    simp only [v943885.w464261, Units.val_pow_eq_pow_val, ← WittVector.constantCoeff_apply, map_mul, map_pow]
  change _ = _ * aeval (fun w => (κ.w719260 𝓜 v u w.1.1).coeff w.1.2) (w650267 (D * p ^ m) R₀)
  rw [Nat.add_sub_cancel, hg0]
  have h1 : ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
      ((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m = 1 := by
    rw [← mul_pow, ← mul_pow, mul_comm, w492985, one_pow, one_pow]
  calc _ = ((((u κ.side)⁻¹ : (WittVector p S)ˣ) : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m *
        (((u κ.side : WittVector p S).coeff 0 ^ κ.N) ^ p ^ m * ev (w080701.w702044 p) _ T Q) := by
        rw [← mul_assoc, h1, one_mul]
    _ = _ := by
        rw [← pow_mul ((u κ.side : WittVector p S).coeff 0), hR, ← heval]
        simp only [pow_mul]
        ring

end w439130.V.v756704
