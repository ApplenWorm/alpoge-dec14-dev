module

public import P.M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
namespace w232966
open w357961 w357961.w560388.w846893 MvPolynomial NumberField

section Gen
variable {K : Type} [Field K]

theorem w390927 {σ₀ : Type} (ψ : MvPolynomial σ₀ K →ₐ[K] MvPolynomial σ₀ K)
    (M N : Submodule K (MvPolynomial σ₀ K))
    (h : ∀ P ∈ M, ∀ a ∈ P.support, ψ (monomial a 1) ∈ N) : M.map ψ.toLinearMap ≤ N := by
  rintro _ ⟨P, hP, rfl⟩
  rw [AlgHom.toLinearMap_apply, P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have e : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul]
  exact N.smul_mem _ (h P hP a ha)

theorem w246764 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep}
    (h : Q ∈ w548977 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun b hb => (w423200.1 h b hb).le.trans hγ

theorem w497118 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : v129527 K dep}
    (h : Q ∈ w271546 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ w271546 p dep K ω γ' :=
  w606670.2 fun b hb => (w606670.1 h b hb).trans hγ

theorem w304678 (p : ℕ) [Fact p.Prime] {ν κ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    (r : w300491 p κ (v129527 K fun _ : ν => n)) : w783971 p K n k r ≤ w783971 p K n k' r := by
  unfold w783971
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => w497118 hQ ?_)
  exact_mod_cast hk

end Gen

theorem w111649 (k : ℕ) : k ≤ w949398 k := (Nat.le_self_pow two_ne_zero k).trans (w161663 k)

section w205629
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p]

theorem w913947 {d : ℕ} {ι : Type} (l : ι) (m : ℕ) (δ : WittVector p K)
    (w : Fin d → Fin d → WittVector p K) (Nf : MvPolynomial (Fin d) ℤ)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a = map (Int.castRingHom _) Nf) :
    (∏ i : Fin d, ∑ a : Fin d, C (((δ * w i a).coeff 0) ^ p ^ m) * X (l, a) : MvPolynomial (ι × Fin d) K) =
      C ((δ.coeff 0 ^ p ^ m) ^ d) * rename (fun a => (l, a)) (map (Int.castRingHom K) Nf) := by
  have hφ : ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K))).comp
      (Int.castRingHom (WittVector p K)) = Int.castRingHom K := RingHom.ext_int _ _
  have h2 : map (Int.castRingHom K) Nf =
      map ((iterateFrobenius K p m).comp (WittVector.constantCoeff (p := p) (R := K)))
        (∏ i : Fin d, ∑ a : Fin d, C (w i a) * X a) := by
    rw [hN, map_map, hφ]
  have hcc : ∀ x : WittVector p K, WittVector.constantCoeff (p := p) (R := K) x = x.coeff 0 := fun _ => rfl
  rw [h2]
  simp only [map_prod, map_sum, map_mul, map_C, map_X, rename_C, rename_X, RingHom.coe_comp,
    Function.comp_apply, iterateFrobenius_def, hcc, WittVector.mul_coeff_zero, mul_pow]
  simp only [mul_assoc, ← Finset.mul_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, map_pow]

end w205629

theorem w507954 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (n : ℕ) (θ : 𝓞 F) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (z : ι → 𝓞 F) (u : ℕ → ι) (σ : Fin d → (𝓞 F →+* (WittVector p (w080701.w702044 p)))) (w395051 : w926291)
    (hN : ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf) (j e : ℕ) :
    (w921185 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ)))) ((∏ i, w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (X (u j, i))) ^ e) ∈
      Submodule.span (w080701.w702044 p) {w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom _) (w955465 co Nf z u j)) ^ e} := by
  have hB' : ∀ i : Fin d, (w921185 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ)))) (w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (X (u j, i))) =
      w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (∑ a : Fin d, C (((Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ i (θ ^ (a : ℕ))).coeff 0) ^ p ^ (n - 1)) *
        X (u j, a)) := fun i => w395051 p (w080701.w702044 p) ι d n _ (u j, i)
  have hA : (w921185 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ)))) (∏ i, w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (X (u j, i))) =
      (((Ring.inverse (Δ : (WittVector p (w080701.w702044 p)))).coeff 0 ^ p ^ (n - 1)) ^ d) •
        w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (rename (fun a => (u j, a)) (map (Int.castRingHom (w080701.w702044 p)) Nf)) := by
    rw [map_prod, Finset.prod_congr rfl fun i _ => hB' i, ← map_prod (w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p)),
      w913947 p (u j) (n - 1) _ (fun i a => σ i (θ ^ (a : ℕ))) Nf hN, ← smul_eq_C_mul, map_smul]
  obtain ⟨E, hE, w238992⟩ : ∃ E : ℤ, w955465 co Nf z u j = C E * rename (fun a => (u j, a)) Nf ∧ E * E = 1 :=
    ⟨_, rfl, by split_ifs <;> norm_num⟩
  have hU : w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom _) (w955465 co Nf z u j)) =
      (E : (w080701.w702044 p)) • w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (rename (fun a => (u j, a)) (map (Int.castRingHom (w080701.w702044 p)) Nf)) := by
    rw [hE, map_mul, map_C, map_rename, Int.coe_castRingHom, ← smul_eq_C_mul, map_smul]
  have w303042 : (E : (w080701.w702044 p)) * (E : (w080701.w702044 p)) = 1 := by rw [← Int.cast_mul, w238992, Int.cast_one]
  rw [map_pow, hA, hU, smul_pow, smul_pow]
  refine Submodule.mem_span_singleton.2 ⟨(((Ring.inverse (Δ : (WittVector p (w080701.w702044 p)))).coeff 0 ^ p ^ (n - 1)) ^ d) ^ e * (E : (w080701.w702044 p)) ^ e, ?_⟩
  rw [smul_smul, mul_assoc, ← mul_pow, w303042, one_pow, mul_one]

theorem w971033 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F] {d : ℕ} (θ : 𝓞 F) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (σ : 𝓞 F →+* (WittVector p (w080701.w702044 p))) (w057951 : ¬ (p : ℤ) ∣ Δ)
    (w734129 : ∀ x : 𝓞 F, (Δ : 𝓞 F) * x = ∑ a : Fin d, co x a • θ ^ (a : ℕ)) (x : 𝓞 F) :
    ∑ a : Fin d, WittVector.map (algebraMap (w080701.w702044 p) (w080701.w702044 p)) (Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ (θ ^ (a : ℕ))) *
      ((co x a : ℤ) : (WittVector p (w080701.w702044 p))) = σ x := by
  have w428092 : ∀ w : (WittVector p (w080701.w702044 p)), WittVector.map (algebraMap (w080701.w702044 p) (w080701.w702044 p)) w = w := fun w =>
    WittVector.ext fun i => by rw [WittVector.map_coeff]; rfl
  have hu : IsUnit (Δ : (WittVector p (w080701.w702044 p))) := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    have h0 : (Δ : (WittVector p (w080701.w702044 p))).coeff 0 = (Δ : (w080701.w702044 p)) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := (w080701.w702044 p))) Δ
    rw [h0]
    intro h
    exact w057951 ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p Δ).1 h)
  simp only [w428092]
  calc ∑ a : Fin d, Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ (θ ^ (a : ℕ)) * ((co x a : ℤ) : (WittVector p (w080701.w702044 p))) =
        Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ ((Δ : 𝓞 F) * x) := by
        rw [w734129 x, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_zsmul, zsmul_eq_mul]
        ring
    _ = σ x := by rw [map_mul, map_intCast, ← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]

end w232966

open w357961 w357961.w560388.w846893 MvPolynomial NumberField

theorem w111283 : w287446 := by
  intro w498103 w960514 w395051 w025539 w138207 w595136 w575771 w957120 F _ _ d ι κ _ _ _ n s k θ f Δ co Nf ρ' z ρ u g τ γ p _ σ hθ w827023 _hn w945698 hρ hrel w057951 hσ w307406 G hG
  have hN := w957120 F d θ f Δ co Nf p σ hθ w945698 hσ
  have w573381 : ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (w664217 p (w080701.w702044 p) (fun q : ι × Fin d => co (z q.1) q.2)) ((w921185 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ)))) G) = 0 := by
    refine w307406 _ (w025539 p (w080701.w702044 p) (ι × Fin d) (κ × Fin d) (κ × Fin d) Unit n k (w949398 k) s (w921185 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ)))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p)) (ρ' i))
      (fun q => τ q.1) (fun q => τ q.1 + w281334 k) γ (fun j => γ j + w281334 k * k)
      (fun j _ => (∏ i, w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (X (u j, i))) ^ g j)
      (fun j _ => w199037 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (MvPolynomial.map (Int.castRingHom _) (w955465 co Nf z u j)) ^ g j)
      ?_ ?_ ?_ ?_ (Submodule.mem_map_of_mem hG))
    · refine w232966.w390927 _ _ _ fun P hP a ha => ?_
      have hd := w498103 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a
      refine w232966.w246764 hd ?_
      have h1 : v957260 p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k := w606670.1 hP a ha
      exact h1.trans (by exact_mod_cast w232966.w111649 k)
    · intro j _
      refine w232966.w390927 _ _ _ fun P hP a ha => ?_
      have hP1 : v957260 p (fun q : ι × Fin d => (fun _ : ι => (1 : ℝ)) q.1) a ≤ k :=
        w606670.1 (Submodule.mem_inf.1 hP).1 a ha
      have hP2 : v957260 p (fun q : ι × Fin d => τ q.1) a ≤ γ j := w606670.1 (Submodule.mem_inf.1 hP).2 a ha
      have w110546 := w232966.w246764 (w498103 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ))) (fun _ => 1) a) hP1
      have w469865 := w232966.w246764 (w498103 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ))) τ a) hP2
      have hδ : (0 : ℝ) ≤ w281334 k := by unfold w281334; positivity
      have h3 := w138207 p (w080701.w702044 p) (ι × Fin d) n k (fun q => τ q.1) (w281334 k) (γ j) hδ (Submodule.mem_inf.2 ⟨w110546, w469865⟩)
      exact Submodule.mem_inf.2 ⟨w232966.w497118 w110546 (by exact_mod_cast w232966.w111649 k), h3⟩
    · exact (w595136 p (w080701.w702044 p) (ι × Fin d) κ d n k (w921185 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ)))) (fun q b => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) ^ (k + 1) * σ q (θ ^ (b : ℕ))) (fun q : κ × Fin d => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p) (l, q.2)) (ρ q.1)) (fun i : κ × Fin d => aeval (w317477 p (fun _ : ι × Fin d => n) (w080701.w702044 p)) (ρ' i))
        (w575771 F d ι κ n k θ f Δ co ρ' ρ p σ hθ w057951 hρ hrel)).trans
        (w232966.w304678 p n (w232966.w111649 k) _)
    · intro j _ _
      exact w232966.w507954 p n θ Δ co Nf z u σ w395051 hN j (g j)
  have hE := w960514 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ))) (w080701.w702044 p) (w664217 p (w080701.w702044 p) (fun q : ι × Fin d => co (z q.1) q.2))
  have w167635 : (fun q : ι × Fin d => ∑ a : Fin d, WittVector.map (algebraMap (w080701.w702044 p) (w080701.w702044 p)) ((fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ))) q.2 a) *
      w664217 p (w080701.w702044 p) (fun q : ι × Fin d => co (z q.1) q.2) (q.1, a)) = fun q => σ q.2 (z q.1) :=
    funext fun q => w232966.w971033 p θ Δ co (σ q.2) w057951 hθ.coord (z q.1)
  have key : ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (fun q : ι × Fin d => σ q.2 (z q.1)) =
      (ev (w080701.w702044 p) (fun _ : ι × Fin d => n) (w664217 p (w080701.w702044 p) (fun q : ι × Fin d => co (z q.1) q.2))).comp (w921185 p (w080701.w702044 p) ι d n (fun q a => Ring.inverse (Δ : (WittVector p (w080701.w702044 p))) * σ q (θ ^ (a : ℕ)))) :=
    (congrArg (ev (w080701.w702044 p) (fun _ : ι × Fin d => n)) w167635.symm).trans hE.symm
  exact (DFunLike.congr_fun key G).trans (by rw [AlgHom.comp_apply]; exact w573381)

end w439130
