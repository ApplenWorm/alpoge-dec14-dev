module
public import P.M44174
public import P.M67784

@[expose] public section

noncomputable section
namespace w439130.V.v748001
open w357961 w357961.w560388.w846893 Polynomial

variable {γ ι : Type}

theorem w629416 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : γ → S) (x : ι → S) :
    f.comp (w021680 c x) = w021680 (f ∘ c) (f ∘ x) :=
  MvPolynomial.ringHom_ext (fun _ => by simp [w021680]) fun i => by cases i <;> simp [w021680]

theorem w807605 {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → S} (h : w094771 I c) : w094771 I (f ∘ c) := by
  have e : ∀ g : MvPolynomial γ ℤ, MvPolynomial.aeval (f ∘ c) g = f (MvPolynomial.aeval c g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  exact fun g hg => by rw [e, h g hg, map_zero]

theorem w990404 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω]
    {n : ℕ} (hn : 0 < n) (x : w300491 p ι Ω) (hx : Function.Injective (ev K (fun _ : ι => n) x)) {κ : Type}
    (e : κ → ι) (θ : ι) (he : ∀ l, e l ≠ θ) (c : γ → K) (W : Polynomial (MvPolynomial (γ ⊕ κ) ℤ))
    (hW : W.Monic) :
    W.eval₂ (w021680 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) ≠ 0 := by
  classical
  let v : ι → v129527 K fun _ : ι => n := fun l => MvPolynomial.X ⟨(l, 0), hn⟩
  let h : MvPolynomial (γ ⊕ κ) ℤ →+* v129527 K fun _ : ι => n := w021680 (MvPolynomial.C ∘ c) (v ∘ e)
  let φ : v129527 K (fun _ : ι => n) →ₐ[K] Polynomial (v129527 K fun _ : ι => n) :=
    MvPolynomial.aeval fun w => if w = ⟨(θ, 0), hn⟩ then X else C (MvPolynomial.X w)
  have hφ : (φ : v129527 K (fun _ : ι => n) →+* Polynomial (v129527 K fun _ : ι => n)).comp h = C.comp h := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp [h, w021680]) fun i => ?_
    rcases i with g | l
    · simp [h, w021680, φ]
    · have w713276 : (⟨(e l, 0), hn⟩ : v973332 fun _ : ι => n) ≠ ⟨(θ, 0), hn⟩ := fun h' =>
        he l (congrArg (fun w : v973332 fun _ : ι => n => w.1.1) h')
      simp only [h, w021680, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Sum.elim_inr, v]
      exact (MvPolynomial.aeval_X _ _).trans (if_neg w713276)
  have hQ : (φ : v129527 K (fun _ : ι => n) →+* Polynomial (v129527 K fun _ : ι => n)) (W.eval₂ h (v θ)) = W.map h := by
    rw [Polynomial.hom_eval₂, hφ, ← Polynomial.eval₂_map]
    have hX : (φ : v129527 K (fun _ : ι => n) →+* Polynomial (v129527 K fun _ : ι => n)) (v θ) = X :=
      (MvPolynomial.aeval_X _ _).trans (if_pos rfl)
    rw [hX, Polynomial.eval₂_C_X]
  have w713276 : W.eval₂ h (v θ) ≠ 0 := fun h0 => (hW.map h).ne_zero (by rw [← hQ, h0, map_zero])
  have w000881 : (ev K (fun _ : ι => n) x : v129527 K (fun _ : ι => n) →+* Ω) (W.eval₂ h (v θ)) =
      W.eval₂ (w021680 (algebraMap K Ω ∘ c) fun l => (x (e l)).coeff 0) ((x θ).coeff 0) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    · refine MvPolynomial.ringHom_ext (fun _ => by simp [h, w021680]) fun i => ?_
      rcases i with g | l
      · simp [h, w021680, ev]
      · simp only [h, w021680, RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X, Sum.elim_inr, v]
        exact MvPolynomial.aeval_X _ _
    · exact MvPolynomial.aeval_X _ _
  rw [← w000881]
  exact (map_ne_zero_iff _ hx).2 w713276

def w665753 {ζ : Type} (n : ℕ) (v : v973332 fun _ : ζ => n) : v973332 fun _ : Option ζ => n :=
  ⟨(some v.1.1, v.1.2), v.2⟩

theorem w758244 {ζ : Type} (n : ℕ) : Function.Injective (w665753 (ζ := ζ) n) := by
  rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ h
  simp only [w665753, Subtype.mk.injEq, Prod.mk.injEq, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem w859594 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} {k : ℝ}
    {R : v129527 K fun _ : ζ => n} (hR : R ∈ w271546 p _ K 1 k) : MvPolynomial.rename (w665753 n) R ∈ w271546 p _ K 1 k := by
  classical
  refine w606670.2 fun b hb => ?_
  rw [MvPolynomial.support_rename_of_injective (w758244 n), Finset.mem_image] at hb
  obtain ⟨a, ha, rfl⟩ := hb
  refine le_of_eq_of_le ?_ (w606670.1 hR a ha)
  rw [v957260, v957260, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index_inj (w758244 n)]
  rfl

theorem w267614 (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_pow, ← mul_div_assoc, ← pow_succ, Nat.sub_add_cancel hn, div_self (pow_ne_zero _ hp)]

theorem w400562 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ζ : Type} {n : ℕ} (hn : 0 < n) (w : ζ) :
    (MvPolynomial.X ⟨(w, 0), hn⟩ : v129527 K fun _ : ζ => n) ^ p ^ (n - 1) ∈ w271546 p _ K 1 1 := by
  have h1 : (MvPolynomial.X ⟨(w, 0), hn⟩ : v129527 K fun _ : ζ => n) ∈ w271546 p _ K 1 ((p : ℝ) / (p : ℝ) ^ n) := by
    refine w606670.2 fun a ha => le_of_eq ?_
    rw [w423200.1 (w360855.w143506 (p := p) (K := K) 1 ⟨(w, 0), hn⟩) a ha]
    simp [w269440]
  have := w539713 h1 (p ^ (n - 1))
  rwa [w267614 p hn] at this

theorem w296520 (w727006 : w800262) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) {a : ℝ} {s : S}
    (hs : s ∈ w714333 p K n x a) (m : ℕ) : s ^ m ∈ w714333 p K n x (m * a) := by
  obtain ⟨-, h1, hmul, -⟩ := w727006 p K n η S x
  induction m with
  | zero => simpa using h1
  | succ m ih =>
    have := hmul _ _ _ _ ih hs
    rwa [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]

theorem w058872 {S : Type} [CommRing S] {M : ℕ} (v : Sˣ) (ε A : S) (B Z : Fin (M + 1) → S)
    (hA : ε ^ M * A = ∑ j, B j * ε ^ (M - j)) (w512847 : ∀ j, (v : S) * Z j = B j) :
    ε ^ M * (↑v⁻¹ * A) = ∑ j, Z j * ε ^ (M - j) := by
  have e : ∀ j, Z j = ↑v⁻¹ * B j := fun j => by rw [← w512847 j, Units.inv_mul_cancel_left]
  simp_rw [e, mul_assoc, ← Finset.mul_sum, ← hA]
  ring

theorem w422277 (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] {N : ℕ} (ε : Fin N → WittVector p Ω)
    (h0 : ∀ i, (ε i).coeff 0 ≠ 0) (hinj : Function.Injective fun i => (ε i).coeff 0) (i : Fin N) :
    (v668546 ε i).coeff 0 ≠ 0 := by
  have hm : (∏ j, (X - C (ε j))).map (WittVector.constantCoeff : WittVector p Ω →+* Ω) =
      ∏ j, (X - C ((ε j).coeff 0)) := by
    simp [Polynomial.map_prod]
  have e : (v668546 ε i).coeff 0 =
      (derivative (∏ j, (X - C ((ε j).coeff 0)))).eval ((ε i).coeff 0) * (ε i).coeff 0 := by
    change WittVector.constantCoeff (v668546 ε i) = _
    rw [v668546, map_mul, ← Polynomial.eval₂_hom, ← Polynomial.eval_map, ← Polynomial.derivative_map, hm]
    rfl
  rw [e]
  refine mul_ne_zero ?_ (h0 i)
  refine (Polynomial.separable_prod_X_sub_C_iff.2 hinj).eval₂_derivative_ne_zero (RingHom.id Ω) ?_
  change (∏ j, (X - C ((ε j).coeff 0))).eval ((ε i).coeff 0) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem w082404 : w969188 := by
  intro w727006 trace expansion w759709 w630204 N M n k hn
  obtain ⟨E, k₁, hE, tr⟩ := trace N M n (k + 1) hn
  refine ⟨E, max k (k₁ + 1), hE, le_max_left _ _, ?_⟩
  intro γ σ ν ζ φ 𝒜 I τ ℬ hN hM w368920 hτ hℬ p _ c f Q₀ hc fibre
  subst hN
  refine w630204 γ σ (Option ν) (Base 𝒜.W.natDegree M ζ) φ ℬ p n c f Q₀ ((max k (k₁ + 1) : ℕ) : ℝ) hn
    hℬ.trivial ?_
  intro Ω _ _ _ x β w048350 c' hinj hD w051239 hβ
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) Ω).injective p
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
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval_map]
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
  obtain ⟨hε, w639332, w354342⟩ := expansion (WittVector p Ω) 𝒜.W.natDegree Θ ϑ u hu'
    fun h0 => w458178 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with w262948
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
  set w914793 : Fin 𝒜.W.natDegree → w300491 p ζ Ω := fun i w => ↑w385141⁻¹ * ((𝒜.z f w).map χ).eval (Θ i) with w020373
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
      cc (↑w385141⁻¹ * ((𝒜.β f).map χ).eval (Θ i)) ^ p ^ (n - 1) * ev (w080701.w702044 p) _ (w914793 i) R := fun i => by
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
  have key := tr p (w080701.w702044 p) (Base 𝒜.W.natDegree M ζ) (Option ζ) Ω w048350 ε Z' (fun w j => .inr (.inl (w, j)))
    R' _ hwt (fun j hj => ⟨.inl ⟨j, hj⟩, w450255 ⟨j, hj⟩⟩) w611795 w079306 hy
  have hTU : cc (∑ i, v668546 ε i ^ E) * cc (w048350 (.inr (.inr ()))) = 1 := by
    rw [← map_mul, ← hτ (WittVector p Ω) ε]
    have w990265 : (fun j : Fin 𝒜.W.natDegree => (∏ i, (X - C (ε i))).coeff j) = fun j => w048350 (.inl j) :=
      funext w450255
    rw [w990265, w486499, map_one]
  obtain ⟨mono, -, hmul, hgen, -⟩ := w727006 p (w080701.w702044 p) n (Base 𝒜.W.natDegree M ζ) Ω w048350
  have hU : cc (w048350 (.inr (.inr ()))) ^ p ^ (n - 1) ∈ w714333 p (w080701.w702044 p) n w048350 1 := by
    have h0 := hgen (.inr (.inr ())) 0 hn
    have := w296520 w727006 p (w080701.w702044 p) n w048350 h0 (p ^ (n - 1))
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
          ev (w080701.w702044 p) _ (fun l => x (.inl l)) Q₀ * (cc β ^ p ^ (n - 1) * (cc β ^ p ^ (n - 1))⁻¹) := by
          ring
      _ = _ := by rw [hTU, one_pow, one_mul, mul_inv_cancel₀ (pow_ne_zero _ w814361), mul_one]

end w439130.V.v748001
