import P.M82765
import P.M82162
import P.M97101
import P.M52148

section

noncomputable section

namespace w403962.w693281

open w357961 w357961.w560388.w846893 MvPolynomial NumberField

private theorem w539898 {p : ℕ} [Fact p.Prime] {K ν : Type} [Field K] {n : ℕ} {ω : ν → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : w271546 p (fun _ : ν => n) K ω γ ≤ w271546 p (fun _ : ν => n) K ω γ' :=
  restrictSupport_mono K fun _ ha => (show _ ≤ γ from ha).trans h

private theorem w304678 (p : ℕ) [Fact p.Prime] {K ν κ : Type} [Field K] (n : ℕ) {k k' : ℕ}
    (hk : k ≤ k') (r : w300491 p κ (v129527 K
        fun _ : ν => n)) : w439130.w783971 p K n k r ≤ w439130.w783971 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w539898 (by exact_mod_cast hk)))

private theorem w064079 (k : ℕ) : k ≤ w713114 k :=
  (Nat.le_self_pow two_ne_zero k).trans (w103461 k)

private theorem w989494 (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K] {d n : ℕ}
    (c : Fin d → Fin d → WittVector p K) (ω : ι → ℝ) (γ : ℝ) :
    (w271546 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ).map
      (w921185 p K ι d n c).toLinearMap ≤
        w271546 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) γ := by
  conv_lhs => rw [w271546, restrictSupport_eq_span]
  rw [Submodule.map_span_le]
  rintro _ ⟨a, ha, rfl⟩
  exact restrictSupport_mono K (fun b hb => (show v957260 p _ b = _ from hb).trans_le ha)
    (w363799 p K ι d n c ω a)

private theorem w946512 (p : ℕ) [Fact p.Prime] {K ι : Type} [Field K]
    [CharP K p] {d n : ℕ} (δ : WittVector p K) (w : Fin d → Fin d → WittVector p K)
    (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf)
    (l : ι) (ε : ℤ) (hε : ε * ε = 1) :
    ∃ t : K, w921185 p K ι d n (fun q a => δ * w q a)
        (∏ i, w199037 p (fun _ : ι × Fin d => n) K (X (l, i))) =
      t • w199037 p (fun _ : ι × Fin d => n) K
        (map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf)) := by
  set φ : WittVector p K →+* K := (iterateFrobenius K p (n - 1)).comp WittVector.constantCoeff
  have hφ : ∀ x : WittVector p K, x.coeff 0 ^ p ^ (n - 1) = φ x := fun _ => rfl
  have key : (∏ i : Fin d, ∑ a : Fin d, C (φ (w i a)) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
    rw [← RingHom.ext_int (φ.comp (Int.castRingHom _)) (Int.castRingHom K), ← map_map, ← hN]
    simp [map_prod, map_sum]
  have w724196 : (∏ i : Fin d, ∑ a : Fin d, C (φ (δ * w i a)) * X (l, a) :
      MvPolynomial (ι × Fin d) K) =
      (φ δ ^ d * ε : K) • map (Int.castRingHom K) (C ε * rename (fun a => (l, a)) Nf) := by
    simp only [map_mul φ, C_mul, mul_assoc, ← Finset.mul_sum]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, key,
      map_mul, map_C, map_rename, smul_eq_C_mul, eq_intCast, ← mul_assoc, ← C_pow, ← C_mul,
      mul_assoc, ← Int.cast_mul, hε, Int.cast_one, mul_one]
  refine ⟨φ δ ^ d * ε, ?_⟩
  rw [map_prod]
  simp only [w591712, hφ]
  rw [← map_prod, w724196, map_smul]

private theorem w210997 {F : Type} [Field F] [NumberField F] {d : ℕ} {θ : 𝓞 F}
    {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {p : ℕ} [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ Δ)
    (w734129 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ))
    (σ : 𝓞 F →+* WittVector p (w080701.w702044 p)) (x : 𝓞 F) :
    ∑ a : Fin d, Ring.inverse (Δ : WittVector p (w080701.w702044 p)) * σ (θ ^ (a : ℕ)) *
      (co x a : WittVector p (w080701.w702044 p)) = σ x := by
  have hu := w403962.v608917.w473124 p (w080701.w702044 p) Δ hp
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (σ _), ← zsmul_eq_mul, ← map_zsmul, ← map_sum,
    ← w734129, map_mul, map_intCast]
  exact Ring.inverse_mul_cancel_left _ _ hu

theorem w911264 {F : Type} [Field F] [NumberField F] {d : ℕ}
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {n s k : ℕ} {θ : 𝓞 F}
    {f : Polynomial ℤ} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)} {Nf : MvPolynomial (Fin d) ℤ}
    {ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ} {z : ι → 𝓞 F} {ρ : κ → MvPolynomial ι (𝓞 F)}
    {u : ℕ → ι} {g : ℕ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} {p : ℕ} [Fact p.Prime]
    {σ : Fin d → (𝓞 F →+* WittVector p (w080701.w702044 p))} (hT : w200268 F d θ f Δ co)
    (w945698 : ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ)))
    (w795580 : ∀ i, (ρ i).totalDegree ≤ k)
    (hrel : ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
      aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))
        (v089293 (Δ : 𝓞 F) (k + 1) (ρ i)))
    (hp : ¬ (p : ℤ) ∣ Δ)
    (hσ : ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (w080701.w702044 p)))
    (w307406 : w903762 p n s (w713114 k) ρ'
      (fun q => τ q.1 + w281334 k) (fun j => γ j + w281334 k * k)
      (w516089 co Nf z u) g (fun q => co (z q.1) q.2)) :
    w210520 p n s k σ z ρ u g τ γ := by
  intro G hG
  set c : Fin d → Fin d → WittVector p (w080701.w702044 p) := fun q a =>
    Ring.inverse (Δ : WittVector p (w080701.w702044 p)) * σ q (θ ^ (a : ℕ))
  have hk : (k : ℝ) ≤ w713114 k := by exact_mod_cast w064079 k
  have hδ : 0 ≤ w281334 k := by unfold w281334; positivity
  have w428092 := w989494 p (K := w080701.w702044 p) (ι := ι) (n := n) c
  have hD : (w271546 p (fun _ : ι × Fin d => n) (w080701.w702044 p) 1 k).map
      (w921185 p _ ι d n c).toLinearMap ≤
      w271546 p (fun _ : ι × Fin d => n) (w080701.w702044 p) 1 (w713114 k) :=
    (w428092 (fun _ => 1) k).trans (w539898 hk)
  have hB : ∀ j < s, (w271546 p (fun _ : ι × Fin d => n) (w080701.w702044 p) 1 k ⊓
      w271546 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (fun q => τ q.1) (γ j)).map
        (w921185 p _ ι d n c).toLinearMap ≤
      w271546 p (fun _ : ι × Fin d => n) (w080701.w702044 p) 1 (w713114 k) ⊓
        w271546 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (fun q => τ q.1 + w281334 k)
          (γ j + w281334 k * k) := by
    intro j _
    have e := w061900 p (w080701.w702044 p) (ι × Fin d) n k (fun q => τ q.1) (γ j) hδ
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hD) ?_)
    exact (inf_le_inf (w428092 (fun _ => 1) k) (w428092 τ (γ j))).trans e
  have h0 := (w553779 p k (w921185 p _ ι d n c)
    (fun q b => Ring.inverse (Δ : WittVector p (w080701.w702044 p)) ^ (k + 1) * σ q (θ ^ (b : ℕ)))
    (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
      (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (ρ q.1))
    (fun i => aeval (w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p)) (ρ' i))
    (w299867 n k θ Δ ρ' ρ p σ hp w795580 hrel)).trans
      (w304678 p n (w064079 k) _)
  have hN := w883769 θ Nf p σ w945698 hσ
  have hU : ∀ j < s, ∀ _ : Unit, w921185 p _ ι d n c
      ((∏ i, w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (X (u j, i))) ^ g j) ∈
      Submodule.span (w080701.w702044 p) {w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p)
        (map (Int.castRingHom _) (w516089 co Nf z u j)) ^ g j} := by
    intro j _ _
    obtain ⟨t, ht⟩ := w946512 p (n := n) _ (fun q a => σ q (θ ^ (a : ℕ)))
      Nf hN (u j) (if 0 ≤ eval (co (z (u j))) Nf then 1 else -1) (by split_ifs <;> norm_num)
    rw [map_pow, ht, smul_pow]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have w573381 := w307406 _ (w076173 p hD hB h0 hU (Submodule.mem_map_of_mem hG))
  have w167635 : (fun q : ι × Fin d => ∑ a : Fin d,
      WittVector.map (algebraMap (w080701.w702044 p) (w080701.w702044 p)) (c q.2 a) *
        w664217 p (w080701.w702044 p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) =
      fun q => σ q.2 (z q.1) := by
    funext q
    simp only [Algebra.algebraMap_self, WittVector.map_id, w664217]
    exact w210997 hp hT.w026292 (σ q.2) (z q.1)
  rw [← w167635, ← w649550]
  exact w573381

end w403962.w693281
