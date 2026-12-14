import P.M62871
import P.M07462
import P.M79437
import P.M03584
import P.M86079
import P.M27402
import P.M67784
import P.M56668
import P.M91036
import P.M10468
import P.M91338

section

noncomputable section

namespace w403962.w494645

open w357961 w357961.w560388.w846893 Polynomial

variable {γ ι : Type}

theorem w629416 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S)
    (x : ι → S) : f.comp (w002467 c x) = w002467 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext
      (fun _ => by simp [w002467]) fun i => by cases i <;> simp [w002467]

theorem w807605 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → S} (h : w215010 I c) : w215010 I
        (f ∘ c) :=
  fun g hg => by
    simpa [MvPolynomial.comp_aeval_apply, Function.comp_def] using congrArg f.toIntAlgHom (h g hg)

theorem w990404 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type}
    [Field Ω] [Algebra K Ω] {n : ℕ} (hn : 0 < n) (x : w300491 p ι Ω)
    (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type} (e : κ → ι) (θ : ι)
    (he : ∀ l, e l ≠ θ) (c : γ → K) (W : (MvPolynomial (γ ⊕ κ) ℤ)[X]) (hW : W.Monic) :
    W.eval₂ (w002467 (algebraMap K Ω ∘ c)
        fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → v129527 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* v129527 K
      fun _ : ι => n := w002467 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : v129527 K (fun _ : ι => n) →ₐ[K] (v129527 K fun _ : ι => n)[X] :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : v129527 K (fun _ : ι => n) →+* (v129527 K fun _ : ι => n)[X]).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, w002467]) fun i => ?_
    rcases i with g | l
    · simp [h, w002467, φ]
    · have w713276 : (⟨(e l, 0), hn⟩ : v973332 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : v973332 fun _ : ι => n => w.1.1) h')
      simp only [h, w002467, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (ite_eq_right_iff.2 fun h' => (w713276 h').elim)
  have hQ : (φ : v129527 K (fun _ : ι => n) →+* (v129527 K fun _ : ι => n)[X]) (W.eval₂ h (v θ)) =
      W.map h := by
    have hX : (φ : v129527 K (fun _ : ι => n) →+* (v129527 K fun _ : ι => n)[X]) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (ite_eq_left_iff.2 fun h' => (h' rfl).elim)
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map, hX, Polynomial.eval₂_C_X]
  have w713276 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have w000881 : (ev K (fun _ : ι => n) x : v129527 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (w002467 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, w002467]) fun i => ?_
      rcases i with g | l
      · simp [h, w002467, ev]
      · simp only [h, w002467, RingHom.coe_comp, Function.comp_apply,
          MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← w000881]
  exact (map_ne_zero_iff _ hx).2 w713276

def w665753 {ζ : Type} (n : ℕ) (v : v973332 fun _ : ζ => n) : v973332 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

private theorem w758244 {ζ : Type} (n : ℕ) : Function.Injective (w665753 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  cases h
  rfl

theorem w859594 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    {k : ℝ} {R : v129527 K fun _ : ζ => n} (hR : R ∈ w271546 p _ K 1 k) :
    MvPolynomial.rename (w665753 n) R ∈ w271546 p _ K 1 k := by
  classical
  refine w606670.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (w758244 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (w606670.1 hR a ha)
  rw [v957260, v957260, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (w758244 n)]
  rfl

private theorem w267614 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem w400562 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ}
    (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : v129527 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ w271546 p _ K 1 1 := by
  have h := w539713 (w825008 p K (⟨(w, 0), hn⟩ : v973332 fun _ : ζ => n)) (p ^ (n - 1))
  simp only [w269440, zero_add, pow_one] at h
  rwa [w267614 p hn] at h

theorem w829311 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ}
    (ε : Fin N → WittVector p Ω) (h0 : ∀ i, (ε i).coeff 0 ≠ 0)
    (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (w152110 ε i).coeff 0 ≠ 0 := by
  have e : (w152110 ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (w152110 ε i) = _
    rw [w152110, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map,
      ← Polynomial.derivative_map]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  rw [e]
  refine mul_ne_zero ((Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero
    (RingHom.id Ω) ?_) (h0 i)
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem w551614 (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧ ∀ (γ σ ν ζ φ : Type) (𝒜 : w413887 γ (σ ⊕ ν) ζ φ)
      (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
      (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.w940079 I → w754724 E τ →
      w608149 𝒜 M τ ℬ → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (w080701.w702044 p)) f Q₀,
      w215010 I c → w022963 𝒜 p n k c f Q₀ →
      ∃ R' ∈ w271546 p _ (w080701.w702044 p) 1 k', ℬ.w215566 p n c f Q₀ R' := by
  obtain ⟨E, k₁, hE, trace⟩ := w919438 N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM w368920 hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine v452367 γ σ (Option ν) _ φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn hℬ.trivial ?_
  intro Ω _ _ _ x β w048350 c' hinj hD w051239 hβ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) Ω).injective p
  obtain ⟨u, hu, w575570, hf⟩ :=
    hℬ.values (WittVector p Ω) c' x (WittVector.isUnit_of_coeff_zero_ne_zero _ hD)
  obtain ⟨w522971, w047762, w398161⟩ := hf f
  obtain ⟨w996509, w800151, w822346, w486499⟩ := w398161 w048350 w051239
  let cc : WittVector p Ω →+* Ω := WittVector.constantCoeff
  let x' : w300491 p (σ ⊕ ν) Ω := x ∘ Sum.map id some
  let χ := w002467 c' x'
  let ϑ := x (.inr none)
  have w378092 : cc.comp χ = w002467 (cc ∘ c') (cc ∘ x') := w629416 cc c' x'
  have hc0 : w215010 I (cc ∘ c') :=
    w807605 (cc.comp (WittVector.map (algebraMap (w080701.w702044 p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (w575570.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, w378092, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    exact w368920 Ω (cc ∘ c') (cc ∘ x') a hc0 (by rwa [← w378092]) h.1 h.2
  obtain ⟨w743383, w981598, w344578⟩ := w759709 p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have w795580 : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => w743383 (finCongr w795580.symm i)
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    w981598.trans (Fintype.prod_equiv (finCongr w795580) _ _ fun i => rfl)
  have w843437 : Function.Injective fun i => cc (Θ i) := w344578.comp (finCongr w795580.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by simpa [h0] using congrArg cc hu
  have w074644 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, w378092,
      show cc ∘ c' = algebraMap (w080701.w702044 p) Ω ∘ fun g => (c g).coeff 0 from
        funext fun g => WittVector.map_coeff _ _ _]
    exact w990404 p (w080701.w702044 p) hn x hinj (Sum.map id some) (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have w458178 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero w074644 hu0
  obtain ⟨hε, w639332, w354342⟩ := w403962.w862444.w091820 Θ ϑ u (by rwa [← hW])
    fun h0 => w458178 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => w458178 (by rw [← hε i, map_mul, h0, zero_mul])
  have w637905 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    exact w843437 (sub_right_inj.1 (mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])))
  rw [hW] at w996509 w800151 w822346
  have w450255 : ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = w048350 (.inl j) :=
    fun j => (w639332 j j.2).trans (w996509 j).symm
  obtain ⟨R, w937202, hR⟩ := fibre Ω x' hD0
  set w385141 := w575570.unit
  set w652948 := w522971.unit
  have w675665 : (w385141 : WittVector p Ω) = χ 𝒜.D := w575570.unit_spec
  have w932615 : (w652948 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := w522971.unit_spec
  set w914793 : Fin 𝒜.W.natDegree → w300491 p ζ Ω := fun i w => ↑w385141⁻¹ * ((𝒜.z f w).map χ).eval (Θ i)
  set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω :=
    fun i o => o.elim (↑w652948⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) (w914793 i)
  have w432456 : ∀ i, w678977 c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [w678977, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have w222497 : ∀ i w, χ 𝒜.D * w914793 i w = w678977 c' x' (Θ i) (𝒜.z f w) := fun i w => by
    rw [← w675665, Units.mul_inv_cancel_left, Polynomial.eval_map]
    rfl
  have w211779 : ∀ i, χ 𝒜.D * (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = w678977 c' x' (Θ i) (𝒜.β
      f) :=
    fun i => by
      rw [← w675665, Units.mul_inv_cancel_left, Polynomial.eval_map]
      rfl
  have hβ' : β = ↑w385141⁻¹ * ↑w652948 := by
    have := w047762 β hβ
    rw [← w675665, ← w932615] at this
    rw [← this, Units.inv_mul_cancel_left]
  have w814361 : cc β ≠ 0 := by rw [hβ']; exact ((w385141⁻¹ * w652948).isUnit.map cc).ne_zero
  have w761969 : ∀ i, cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) = cc (Z' i none) * cc β := fun i => by
    rw [← map_mul, hβ']
    refine congrArg cc ?_
    change _ = (↑w652948⁻¹ * ((𝒜.β f).map χ).eval (Θ i) : WittVector p Ω) * _
    rw [eq_comm, mul_comm, mul_assoc, Units.mul_inv_cancel_left]
  set R' : v129527 (w080701.w702044 p) (fun _ : Option ζ => n) :=
    MvPolynomial.rename (w665753 n) R * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n - 1)
  have w079306 : R' ∈ w271546 p _ (w080701.w702044 p) 1 ((k + 1 : ℕ) : ℝ) := by
    push_cast
    exact w294710 (w859594 p _ w937202) (w400562 p _ hn none)
  have w000881 : ∀ i, ev (w080701.w702044 p) (fun _ : Option ζ => n) (Z' i) R' =
      ev (w080701.w702044 p) _ (w914793 i) R * cc (Z' i none) ^ p ^ (n - 1) := fun i => by
    rw [map_mul, map_pow]
    congr 1
    · exact MvPolynomial.aeval_rename _ _ _
    · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
  have hy : ∀ i, ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1))⁻¹ =
      ev (w080701.w702044 p) (fun _ : Option ζ => n) (Z' i) R' := fun i => by
    have w384496 : ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ =
        cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (w080701.w702044 p) _ (w914793 i) R :=
      hR (Θ i) _ (w914793 i) (w432456 i) (w222497 i) (w211779 i)
    rw [w000881, w384496, w761969 i, mul_pow, mul_right_comm (_ ^ _) (cc β ^ _),
      mul_inv_cancel_right₀ (pow_ne_zero _ w814361), mul_comm]
  have w611795 : ∀ i w, ε i ^ M * Z' i w = ∑ j, w048350 (.inr (.inl (w, j))) * ε i ^ (M - j) := by
    rintro i (_ | w)
    · exact w403962.w862444.w190169 w652948 (ε i) _ _ _
        (w354342 M ((𝒜.β f).map χ) i (Polynomial.natDegree_map_le.trans (hM f).1)) w822346
    · exact w403962.w862444.w190169 w385141 (ε i) _ _ _
        (w354342 M ((𝒜.z f w).map χ) i (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (w800151 w)
  have key := trace p (w080701.w702044 p) _ (Option ζ) Ω w048350 ε Z' (fun w j => .inr (.inl (w, j))) R' _
    (w829311 p ε hε0 w637905) (fun j hj => ⟨.inl ⟨j, hj⟩, w450255 ⟨j, hj⟩⟩)
    w611795 w079306 hy
  have hTU : cc (∑ i, w152110 ε i ^ E) * cc (w048350 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext w450255, w486499, map_one]
  have hU : cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ w714333 p (w080701.w702044 p) n w048350 1 := by
    have := w115614
      (w396502 (p := p) (w080701.w702044 p) n w048350 (.inr (.inr ())) 0 hn) (p ^ (n - 1))
    rwa [one_mul, zero_add, pow_one, w267614 p hn] at this
  refine ⟨_, w251555 p (w080701.w702044 p) n w048350 ?_ (w346921 hU key), ?_⟩
  · push_cast
    linarith [le_max_right (k : ℝ) (k₁ + 1)]
  · change _ = cc β ^ p ^ (n - 1) * (cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) *
      (cc (∑ i, w152110 ε i ^ E) ^ p ^ (n - 1) * _))
    rw [← mul_assoc (cc (w048350 _) ^ _), ← mul_pow, mul_comm (cc (w048350 _)), hTU, one_pow, one_mul,
      mul_comm _ (cc β ^ p ^ (n - 1))⁻¹, mul_inv_cancel_left₀ (pow_ne_zero _ w814361)]

end w403962.w494645
