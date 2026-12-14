module
public import P.M60749

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial w607049

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
  {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} {ω : w352902 ρ} {Z : v963597 k r}

theorem w311637
    (w751357 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.v489398 ω a δ') - δ' (Z.v489398 ω a δ) = Z.v489398 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  rw [v963597.w897006 δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← w751357]
  simp only [hδ]
  split_ifs <;> simp

theorem w477677
    (w751357 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.v489398 ω a δ') - δ' (Z.v489398 ω a δ) = Z.v489398 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.v489398 ω a (δ q)) = δ q (Z.v489398 ω a (δ p)) := by
  have h := w751357 a (δ p) (δ q)
  have h0 : Z.v489398 ω a 0 = 0 := by simp [v963597.v489398]
  rw [w311637 w751357 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

private theorem w705692 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.v489398 ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (v963597.w897006 δ hδ X)

private theorem w322277 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.v489398 ω a X = ∑ p, Z.v489398 ω (I₀ p) X * Z.v489398 ω a (δ p) := by
  have h := congrArg (Z.w099395 ω a) (v963597.w897006 δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, v963597.w874749] using h

theorem w774952
    (w751357 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.v489398 ω a δ') - δ' (Z.v489398 ω a δ) = Z.v489398 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (w477261 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (w225853 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.v489398 ω a (δ q)) = 0)
    (w161318 : ∀ i j, Z.v489398 ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.v489398 ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.v489398 ω (I₀ p) (V j) * δ p (Z.v489398 ω a (δ q)) = 0 := fun j a q => by
    rw [← w705692 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.v489398 ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.v489398 ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.v489398 ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.v489398 ω (P i) (δ p), fun _ _ => rfl⟩
  have w096801 : ∀ j p, Z.v489398 ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (w477261 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have w487339 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← w161318 i j, w322277 δ hδ (P i) (V j)]
    simp only [hH, w096801, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have w790689 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [w705692 δ hδ]
    exact w225853 _ (hu c) s p
  have w674590 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, w790689, hV]
  have w411342 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => w046384 (V c) (mul_eq_one_comm.mp w487339) (w674590 c) s j
  have w622191 : ∀ i j a, V i (Z.v489398 ω a (V j)) = 0 := fun i j a => by
    rw [w322277 δ hδ a (V j)]
    simp [w096801, Finset.sum_mul, Derivation.leibniz, w411342, w790689, hV]
  refine ⟨fun i j => ?_, w622191⟩
  rw [v963597.w897006 δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← w751357 (I₀ p) (V i) (V j), w622191, w622191, sub_zero, zero_smul]

theorem w958446 (w927910 : w300647)
    (w751357 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.v489398 ω a δ') - δ' (Z.v489398 ω a δ) = Z.v489398 ω a ⁅δ, δ'⁆)
    (I₀ : Fin Z.n → Fin ω.g) (hI₀ : Z.v015178 (fun a i => Z.v489398 ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.v455516 ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.v455516 ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.v455516 ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.v455516 ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.v455516 ω I₀ I) = 0) →
        (∀ i j, Z.v489398 ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.v489398 ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, w575374, w135205⟩ := w996701 Z.D (Z.w099395 ω) I₀ hI₀
  have w472162 : ∀ i p, Z.v489398 ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have w775088 : ∀ I, Z.v455516 ω I₀ I = (Matrix.of fun i p => Z.v489398 ω (I i) (δ p)).det := w575374
  have w107972 : ∀ a p, Z.v489398 ω a (δ p) = Z.v455516 ω I₀ (Function.update I₀ p a) :=
    fun a p => (w135205 a p).trans (w775088 _).symm
  set N := w536540 (fun p => δ p) fun w564880 : Fin ω.g × Fin Z.n => Z.v489398 ω w564880.1 (δ w564880.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h w564880 => h w564880.1 w564880.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (w311637 w751357 δ w472162 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v w573381 u hu
    rw [hmem] at w573381 hu ⊢
    exact w927910 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.v489398 ω t (δ q)) hcomm
      (fun t p q => w477677 w751357 δ w472162 t p q) v u w573381 hu
  obtain ⟨m, e, σ, heN, w755944, w477261, w225853⟩ := w930660 (fun p => δ p) N hN
  have w487726 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.v489398 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => w477261 u ((hmem u).2 hu)
  have hfin := v963597.w199185 δ w775088 w107972 e σ (fun s => (hmem _).1 (heN s)) w755944 w487726
  obtain ⟨c, R, w609503, w819706⟩ :=
    w101522 fun I => w288557 (Z.v455516 ω I₀ I)
  have w441061 : (⨅ i, LinearMap.ker (w288557 (Z.v455516 ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (w288557 (Z.v455516 ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, w356308] at hX ⊢
    · exact w819706 X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := w333515 Z.D
    (fun i => w288557 (Z.v455516 ω I₀ (R i))) w609503 (by rw [w441061, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => w819706 X hX I, fun P V hV w161318 => ?_⟩
  · refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine w505944 _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (w288557 (Z.v455516 ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (v963597.w365680 I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact w774952 w751357 δ w472162 e σ w487726
      (fun u hu => w225853 u ((hmem u).2 hu)) P V
      (fun j => (v963597.w035462 δ w775088 w107972 (V j)).1 (hV j)) w161318

end w387988.w430892
