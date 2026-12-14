module

public import P.M04412
public import P.M19180
public import P.M67324
public import P.M00111
public import P.M61282

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 Polynomial w439130.V.v748001

private theorem w786799 {G G' : ℕ → ℕ} (hG : Lift G G') {s E k k₁ : ℕ} (hk : k ≤ s)
    (h : E + k₁ ≤ G (s + 1)) : E + max k (k₁ + 1) ≤ G' s := by
  obtain ⟨⟨mono, w641148⟩, hlift⟩ := hG
  have w065700 : ∀ b, b + b + 2 ≤ G b := fun b => by
    have : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith [w641148 b]
  have w759487 : id ≤ G := fun b => show b ≤ G b by linarith [w065700 b]
  have h1 : G (s + 1) ≤ G (G s) := mono (by linarith [w065700 s])
  have hm : max k (k₁ + 1) ≤ k + k₁ + 1 := max_le (by omega) (by omega)
  calc E + max k (k₁ + 1) ≤ G (s + 1) + G (s + 1) := by linarith [w065700 (s + 1)]
    _ ≤ G^[3] s := show _ ≤ G (G (G s)) by linarith [w065700 (G (s + 1)), mono h1]
    _ ≤ G^[96] (G^[3] s) := Function.id_le_iterate_of_id_le w759487 96 _
    _ = G^[99] s := (Function.iterate_add_apply G 96 3 s).symm
    _ ≤ G' s := hlift s

theorem w286412 : w122168 := by
  intro w630204 G G' hG trace N M n k hn
  obtain ⟨E, k₁, hb, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), w786799 hG (by omega) (by rwa [← add_assoc] at hb), hE,
    le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM w368920 hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine w630204 γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ)
    hn hℬ.trivial ?_
  intro Ω _ _ _ x β w048350 c' hinj hD w051239 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) Ω).injective p
  have hunit : IsUnit (w021680 c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, w575570, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  obtain ⟨w522971, w047762, w398161⟩ := hf f
  obtain ⟨w996509, w800151, w822346, w486499⟩ := w398161 w048350 w051239
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : w300491 p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := w021680 c' x' with hχ
  set ϑ := x (.inr none) with w370961
  have w378092 : cc.comp χ = w021680 (cc ∘ c') (cc ∘ x') := w629416 cc c' x'
  have hc0 : w094771 I (cc ∘ c') :=
    w807605 (cc.comp (WittVector.map (algebraMap (w080701.w702044 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (w575570.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, w378092, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have w289050 : w021680 (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← w378092]; exact hD0
    exact w368920 Ω (cc ∘ c') (cc ∘ x') a hc0 w289050 h.1 h.2
  obtain ⟨w743383, w981598, w344578⟩ := w759709 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have w795580 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => w743383 (finCongr w795580.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    w981598.trans (Fintype.prod_equiv (finCongr w795580) _ _ fun i => rfl)
  have w843437 : Function.Injective fun i => cc (Θ i) := w344578.comp (finCongr w795580.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have w074644 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, w378092]
    have e1 : cc ∘ c' = algebraMap (w080701.w702044 p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact w990404 p (w080701.w702044 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have w458178 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero w074644 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, w639332, w354342⟩ := v523684 (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => w458178 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with w262948
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => w458178 (by rw [← hε i, map_mul, h0, zero_mul])
  have w637905 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact w843437 (sub_right_inj.1 this)
  have hwt : ∀ i, (v668546 ε i).coeff 0 ≠ 0 := w422277 p ε hε0 w637905
  rw [hW] at w996509 w800151 w822346
  have w450255 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = w048350 (.inl j) := fun j =>
    (w639332 j j.2).trans (w996509 j).symm
  have w252782 : (w021680 c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  obtain ⟨R, w937202, hR⟩ := fibre Ω x' w252782
  set w385141 := w575570.unit with w675665
  set w652948 := w522971.unit with w932615
  have w297402 : (w385141 : WittVector p Ω) = χ 𝒜.D := w575570.unit_spec
  have w632727 : (w652948 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := w522971.unit_spec
  set w914793 : Fin 𝒜.W.natDegree → w300491 p ζ Ω :=
    fun i w => ↑w385141⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with w020373
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑w652948⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (w914793 i) with w548958
  have w432456 : ∀ i, w930919 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [w930919, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have w222497 : ∀ i w, χ 𝒜.D * w914793 i w = w930919 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← w297402, w020373]
    simp only [Units.mul_inv_cancel_left]
    rw [Polynomial.eval_map]
    rfl
  have w211779 : ∀ i, χ 𝒜.D * (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = w930919 c' x' (Θ i) (𝒜.β f) :=
    fun i => by
      rw [← w297402, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑w385141⁻¹ * ↑w652948 := by
    have := w047762 β hβ
    rw [← w297402, ← w632727] at this
    rw [← this, Units.inv_mul_cancel_left]
  have w814361 : cc β ≠ 0 := by rw [hβ']; exact ((w385141⁻¹ * w652948).isUnit.map cc).ne_zero
  have w761969 : ∀ i, cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    have e : (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) = Z' i none * β := by
      simp only [hβ', w548958, Option.elim]
      calc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω)
          = ↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i) * (↑w652948⁻¹ * ↑w652948) := by rw [Units.inv_mul, mul_one]
        _ = _ := by ring
    rw [e, map_mul]
  set R' : v129527 (w080701.w702044 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (w665753 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1) with hR'
  have w079306 : R' ∈ w271546 p _ (w080701.w702044 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact w294710 (w859594 p _ w937202) (w400562 p _ hn none)
  have w000881 : ∀ i, ev (w080701.w702044 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (w080701.w702044 p) _ (w914793 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [hR', map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have w384496 : ∀ i, ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ =
      cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (w080701.w702044 p) _ (w914793 i) R :=
      fun i => by
    have h3 := w211779 i
    have h2 := w222497 i
    have h1 := w432456 i
    exact hR (Θ i) _ (w914793 i) h1 h2 h3
  have hy : ∀ i, ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (w080701.w702044 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    rw [w000881, w384496 i, w761969 i, mul_pow]
    calc cc (Z' i none) ^ p ^ (n - 1) * cc β ^ p ^ (n - 1) * ev (w080701.w702044 p) _ (w914793 i) R *
          (cc β ^ p ^ (n - 1))⁻¹
        = ev (w080701.w702044 p) _ (w914793 i) R * cc (Z' i none) ^ p ^ (n - 1) *
          (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ w814361), mul_one]
  have w611795 : ∀ i w, ε i ^ M * Z' i w = ∑ j, w048350 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    intro i w
    cases w with
    | none =>
      exact w058872 w652948 (ε i) _ _ _
        (w354342 M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) w822346
    | some w =>
      exact w058872 w385141 (ε i) _ _ _
        (w354342 M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (w800151 w)
  have key := tr p (w080701.w702044 p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω w048350 ε Z'
    (fun w j => .inr (.inl (w, j))) R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, w450255 ⟨j, hj⟩⟩) w611795
    w079306 hy
  have hTU : cc (∑ i, v668546 ε i ^ E) * cc (w048350 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have w990265 :
        (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => w048350 (.inl j) :=
      funext w450255
    rw [w990265, w486499, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := w953084 p (w080701.w702044 p) n (Base 𝒜.W.natDegree M ζ) Ω w048350
  have hU : cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ w714333 p (w080701.w702044 p) n w048350 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := w296520 w953084 p (w080701.w702044 p) n w048350 h0 (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, w267614 p hn] at this
  refine ⟨cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) * ((∑ i, v668546 ε i ^ E).coeff 0 ^ p ^ (n - 1) *
    (ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)), ?_, ?_⟩
  · refine mono ?_ (hmul _ _ _ _ hU key)
    rw [Nat.cast_max]
    push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, v668546 ε i ^ E) ^ p ^ (n - 1) * _))
    symm
    calc cc β ^ p ^ (n - 1) * (cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) *
          (cc (∑ i, v668546 ε i ^ E) ^ p ^ (n - 1) *
            (ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹)))
        = (cc (∑ i, v668546 ε i ^ E) * cc (w048350 (.inr (.inr ())))) ^ p ^ (n - 1) *
          ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ *
            (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ w814361), mul_one]

end w439130.V.w618655.v477383
