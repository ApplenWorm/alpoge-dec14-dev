import P.M13270
import P.M03782
set_option autoImplicit false
noncomputable section
namespace w581521.w964983.G
open Matrix Complex Filter Topology Metric
open w581521.L NormedSpace
theorem w379299.mul {D : w063846} {g g' : w427199 D.n ℝ} (h : w379299 D g) (h' : w379299 D g') : w379299 D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, w954675.mul h.1.2 h'.1.2⟩, fun y hy => mulVec_mulVec y g g' ▸ h.2 _ (h'.2 y hy)⟩
theorem w379299.c {D : w063846} {g : w427199 D.n ℝ} (h : w379299 D g) : N.v298013 D (g.map ofRealHom) :=
  ⟨(ofRealHom.map_det g) ▸ h.1.1.map ofRealHom, w302944 h.1.2⟩
theorem w665366 {n : ℕ} {g g' : w427199 n ℝ} (e : g * g' = 1) : g.map ofRealHom * g'.map ofRealHom = 1 := by
  rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
theorem w592388 {n : ℕ} {L : w148367 n} {G : w427199 n ℂ} (h : w954675 L G) (s : ℂ) (v : w295602 n ℂ) :
    G * v424999 s (ad L ℂ v) = v424999 s (ad L ℂ (G *ᵥ v)) * G := by
  simp only [v424999, sq, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← mul_assoc, h v]
  rw [mul_assoc _ G, h v, mul_assoc]
theorem w379299.w225675 (cone : w731612) {D : w063846} {p : w427199 D.n ℝ} (h : w379299 D p) : v376252 D (p *ᵥ D.y₀) * ‖D.w825404 (p.map ofRealHom) D.y₀‖ ^ 2 =
    v376252 D D.y₀ ∧ ∀ g, D.w825404 (g * p.map ofRealHom) D.y₀ = D.w825404 g (p *ᵥ D.y₀) * D.w825404 (p.map ofRealHom) D.y₀ := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨-, h1, h2⟩ := (cone D).1 _ (w379299.c h) _ ho _ (((cone D).2.1 p h).2 _ ho)
  rw [show (p.map ofRealHom).map star = p.map ofRealHom from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (w379299.c h).1] at h2
  exact ⟨h2, h1⟩

theorem v233583 (hc : Lie.w725101) (coe : Lie.w264051) (aut : N.w781405) (cone : w731612) (D : w063846) (b : D.w498032) (x h : w295602 D.n ℝ)
    (hP : w653137 b x h) : ∃ (g : w427199 D.n ℂ) (N d : ℕ) (W : Matrix (Fin d) (Fin N → Fin D.n) ℤ) (g₁ : w427199 D.n ℝ), d ≠ 0 ∧
      Function.Injective (W.map (Int.castRingHom ℂ)).vecMul ∧ (∀ z, D.v132842 D.y₀ * g * D.e2 (b.w366591 z) = D.v132842 D.y₀ * g) ∧
      (∀ γ γ' : w473129 D.n, W * w687699 (Fin N) γ.1 = W * w687699 (Fin N) γ'.1 → D.w825404 (g * v930430 D γ) = D.w825404 (g * v930430 D γ')) ∧
      ∀ y ∈ D.X, ∀ γ, w323984 D.L D.y₀ γ → ∃ (σ : ℝ) (p k q : w427199 D.n ℝ) (R : Matrix (Fin d) (Fin d) ℂ), 0 < σ ∧ w379299 D p ∧
        w379299 D k ∧ w379299 D q ∧ k *ᵥ D.y₀ = D.y₀ ∧ q *ᵥ D.y₀ = y ∧ R.det ^ 2 = 1 ∧
        (W * w687699 (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (W.map (Int.castRingHom ℝ) * w687699 (Fin N) (g₁ * p * q⁻¹)) ∧
        (W * w687699 (Fin N) γ.1).map (Int.castRingHom ℂ) =
          (σ : ℂ) • (R * (W.map (Int.castRingHom ℝ) * w687699 (Fin N) (g₁ * k * q⁻¹)).map ofRealHom) ∧
        ‖D.w825404 (g * v930430 D γ) y‖ ^ 2 * v376252 D (p *ᵥ D.y₀) = σ ^ 2 * v376252 D y := by
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hx : x ∈ w715738 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : w279396 D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, w606677 hx.1, neg_mulVec], hP.w881442, hP.w692204⟩
  have hX := (coe D x hP.mem.1).1
  have w354342 : ∀ x ∈ w715738 D.L, ∀ y ∈ v202846 D.L x, ∃ Y, w178655 D.L x *ᵥ Y = -Y ∧ y = exp (ad D.L ℝ Y) *ᵥ x := fun x hx y hy => by
    obtain ⟨Y, h1, -, h2⟩ := (hc _ D.L x hx).2.2.2.2.2.1 y hy
    have h3 : (1 + ad D.L ℝ x ^ 2) *ᵥ Y = 0 := h1
    rw [add_mulVec, one_mulVec] at h3
    refine ⟨Y, ?_, h2⟩
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec]
    linear_combination (norm := module) (2 : ℝ) • h3
  obtain ⟨g₀, g₁, w575353, r1, w704676, e0⟩ : ∃ g₀ g₁, w379299 D g₀ ∧ w379299 D g₁ ∧ g₀ * g₁ = 1 ∧ g₀ *ᵥ x = D.y₀ := by
    obtain ⟨Y, -, h1⟩ := w354342 x hx _ (hX ▸ ho)
    exact ⟨_, _, w445618 D Y, w445618 D (-Y), by rw [w846479, w755093], h1.symm⟩
  have w931234 := mul_eq_one_comm.1 w704676
  have e1 : g₁ *ᵥ D.y₀ = x := by rw [← e0, mulVec_mulVec, w931234, one_mulVec]
  obtain ⟨η, w074350, n1, w987726, w905124⟩ := w030417 aut D t
  have w221971 := w116488 D w074350
  have ee' := mul_eq_one_comm.1 w221971
  have hp : w954675 D.L (D.e2 η) := ((aut D).1 η w074350).2
  obtain ⟨T, hT⟩ : ∃ T, T = D.e2 η *ᵥ v337716 x := ⟨_, rfl⟩
  rw [← hT] at w905124
  have w908345 : ad D.L ℂ T ^ 3 = -ad D.L ℂ T := by
    rw [hT, hp.w819044 w221971, ← neg_mul, ← mul_neg, ← w178239 hx]
    simp only [pow_three, mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
  have hE : D.v132842 D.y₀ * D.v132842 D.y₀ = D.v132842 D.y₀ := w252737 I_sq (w530062 (w178239 D.mem) I_sq).2
  obtain ⟨N, A, B, hBA, hAB, w557112⟩ := w433583 _ hE
  obtain ⟨G, hG⟩ : ∃ G : w427199 D.n ℂ, G = g₀.map ofRealHom * D.e2 (-η) := ⟨_, rfl⟩
  have w659517 : D.e2 η * g₁.map ofRealHom * G = 1 := by rw [hG, mul_assoc, ← mul_assoc _ _ (D.e2 _), w665366 w931234, one_mul, w221971]
  have w282145 : G * v424999 I (ad D.L ℂ T) = D.v132842 D.y₀ * G := by
    rw [hG, w592388 ((w302944 w575353.1.2).mul (hp.v308409 w221971)), ← mulVec_mulVec, hT, mulVec_mulVec (v337716 x), ee', one_mulVec,
      show g₀.map ofRealHom *ᵥ v337716 x = _ from (w801708 _ _).symm, e0]
    rfl
  have a1 : D.e2 η * g₁.map ofRealHom * B * (A * G) = v424999 I (ad D.L ℂ T) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBA, ← w282145, ← mul_assoc, w659517, one_mul]
  have a2 : A * G * v424999 I (ad D.L ℂ T) = A * G := by
    rw [Matrix.mul_assoc, w282145, ← hBA, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have w766246 : ∀ m y, D.w825404 (G * m) y = (w399324 (A * G) ᵥ* w687699 (Fin N) m ᵥ* w687699 (Fin N) (D.e2 (D.co D.y₀ y) * B)) id := fun m y => by
    rw [w844873, w844873, w063846.w825404, mul_assoc (D.v132842 _), w557112]
    simp only [w399324, submatrix_id_id, Matrix.mul_assoc]
  have hN : ∀ j, Int.castRingHom ℝ ∘ b.N j = w729349 (w684624 (b.N j)) ∧
      Int.castRingHom ℂ ∘ b.N j = v337716 (w729349 (w684624 (b.N j))) ∧ w729349 (w684624 (b.N j)) ∈ w654877 D.L h 1 := fun j =>
    ⟨funext fun i => by simp [w729349, w684624], funext fun i => by simp [v337716, w729349, w684624],
      w719129.2 (((hP.top _).2 (Submodule.subset_span ⟨j, rfl⟩)).trans (one_smul _ _).symm)⟩
  have hU : ∀ u, ad D.L ℂ T *ᵥ u = -I • u → ad D.L ℂ T * ad D.L ℂ u - ad D.L ℂ u * ad D.L ℂ T = -I • ad D.L ℂ u :=
    fun u hu => by rw [← w343292, hu, w758509]
  obtain ⟨d, W, w547309, w603770, hWs⟩ := w842943 fun e : Fin b.m × Fin D.n => w284578 D.L (Fin N) ℤ (b.N e.1) (Pi.single e.2 1)
  have w638893 : ∀ (R : Type) [CommRing R] j z, W.map (Int.castRingHom R) * w284578 D.L (Fin N) R (Int.castRingHom R ∘ b.N j) z = 0 :=
    fun R _ j => w789671 fun i => by
      have := congrArg (·.map (Int.castRingHom R)) (w547309 (j, i))
      simp only [Matrix.map_mul, w490366, Matrix.map_zero _ (map_zero _)] at this
      rwa [show Int.castRingHom R ∘ Pi.single i 1 = Pi.single i 1 from funext fun k => by simp [Pi.single_apply]] at this
  obtain ⟨τ, hτ⟩ := hWs (w399324 (A * G)) fun e => by
    have h1 := w905124 _ (hN e.1).2.2
    rw [w490366, (hN e.1).2.1]
    generalize Int.castRingHom ℂ ∘ Pi.single e.2 1 = z
    generalize v337716 _ = u at h1 ⊢
    have h2 := w086625 w908345 (hU u h1) (w115076 w908345 z) (w842954 w908345 z)
    rw [← w343292] at h2
    have h3 := w029297 (A := A * G) (x := ad D.L ℂ (ad D.L ℂ u *ᵥ z))
      (C := A * G * ad D.L ℂ (ad D.L ℂ u *ᵥ z) * (D.e2 η * g₁.map ofRealHom * B)) (by
        rw [Matrix.mul_assoc _ _ (A * G), a1, ← a2, Matrix.mul_assoc (A * G), Matrix.mul_assoc (A * G), ← h2])
    rw [trace_mul_comm, ← Matrix.mul_assoc, a1] at h3
    rw [w284578, LinearMap.mk₂_apply, vecMul_add, vecMul_smul, vecMul_smul, h3, vecMul_one, smul_smul, ← add_smul,
      w398178 hx h1, zero_smul]
  set w464435 := W.map (Int.castRingHom ℂ) with w292249
  set w850611 := W.map (Int.castRingHom ℝ) with hWr
  have w652731 : ∀ {p q : Type} (M : Matrix p q ℤ), (M.map (Int.castRingHom ℝ)).map ofRealHom = M.map (Int.castRingHom ℂ) :=
    fun M => Matrix.ext fun _ _ => ofReal_intCast _
  have rep : ∀ p p' : w427199 D.n ℂ, w954675 D.L p → p * p' = 1 → (∀ u ∈ w654877 D.L h 1, ∃ s : ℂ, p *ᵥ v337716 u = s • v337716 u) →
      ∃ R : Matrix (Fin d) (Fin d) ℂ, w464435 * w687699 (Fin N) p = R * w464435 := fun p p' h1 h2 h3 => by
    choose R hR using fun k => hWs ((w464435 * w687699 (Fin N) p) k) fun e => by
      obtain ⟨s, hs⟩ := h3 _ (hN e.1).2.2
      refine congrFun (?_ : w464435 * w687699 (Fin N) p * (w284578 D.L (Fin N) ℤ (b.N e.1) (Pi.single e.2 1)).map (Int.castRingHom ℂ) = 0) k
      rw [w490366, Matrix.mul_assoc, w471526 h1 h2, (hN _).2.1, hs, map_smul, LinearMap.smul_apply, ← (hN _).2.1,
        ← Matrix.mul_assoc, Matrix.mul_smul, w638893, smul_zero, Matrix.zero_mul]
    exact ⟨of R, funext hR⟩
  have w065942 : ∀ (p : w427199 D.n ℂ) (R : Matrix (Fin d) (Fin d) ℂ), p * p = 1 → w464435 * w687699 (Fin N) p = R * w464435 → R.det ^ 2 = 1 :=
    fun p R h1 h2 => by
      have h3 : R * R * w464435 = (1 : Matrix (Fin d) (Fin d) ℂ) * w464435 := by
        rw [Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, ← w557286, h1, w567117, Matrix.mul_one,
          Matrix.one_mul]
      rw [sq, ← det_mul, show R * R = 1 from funext fun k => w603770 (congrFun h3 k), det_one]
  have w590317 : ∀ v ∈ w476996 D.L h, ∃ σ : ℝ, 0 < σ ∧ w850611 * w687699 (Fin N) (exp (ad D.L ℝ v)) = σ • w850611 := fun v w573381 => by
    suffices h1 : ∃ c : ℝ, w850611 * w387857 (Fin N) (ad D.L ℝ v) = c • w850611 from
      h1.elim fun c h1 => ⟨_, Real.exp_pos c, funext fun k => w745881 (congrFun h1 k)⟩
    induction w573381 using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      have h1 : w850611 * w284578 D.L (Fin N) ℝ u z = 0 := by
        obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
          ((hP.top u).1 ((w719129.1 hu).trans (one_smul _ _)))
        rw [map_sum, LinearMap.sum_apply, Matrix.mul_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [map_smul, LinearMap.smul_apply, Matrix.mul_smul, ← (hN j).1, w638893, smul_zero]
      rw [w284578, LinearMap.mk₂_apply, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at h1
      exact ⟨-2⁻¹ * (u ⬝ᵥ w825663 D.L ℝ *ᵥ z), by linear_combination (norm := module) (2⁻¹ : ℝ) • h1⟩
    | zero => exact ⟨0, by rw [w611040, map_zero, Matrix.mul_zero, zero_smul]⟩
    | add u v _ _ h1 h2 =>
      obtain ⟨⟨c, h1⟩, c', h2⟩ := And.intro h1 h2
      exact ⟨c + c', by rw [w512220, map_add, Matrix.mul_add, h1, h2, add_smul]⟩
    | smul s u _ h1 =>
      obtain ⟨c, h1⟩ := h1
      exact ⟨s * c, by rw [w758509, map_smul, Matrix.mul_smul, h1, smul_smul]⟩
  obtain ⟨w466090, w656272⟩ := rep _ _ (w582246 w908345) (w310680 w908345) fun u hu => ⟨-1, by
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, w905124 u hu, mulVec_smul, w905124 u hu]
    linear_combination (norm := module) (2 * I_sq) • v337716 u⟩
  refine ⟨G, N, d, W, g₁, ?_, w603770, fun z => ?_, fun γ γ' e => funext fun y => ?_, fun y hy γ hγ => ?_⟩
  · rintro rfl
    have := congrFun (w844873 (A * G) (D.e2 η * g₁.map ofRealHom * B)) id
    rw [hτ, Matrix.mul_assoc A, ← Matrix.mul_assoc G, mul_eq_one_comm.1 w659517, Matrix.one_mul, hAB] at this
    simp [w399324, vecMul, dotProduct] at this
  · have h1 := (w520948 w908345 (by rw [neg_sq, I_sq]) (hU (b.w366591 z) (by
      rw [w063846.w498032.w366591, mulVec_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [mulVec_smul, show (fun i => (b.N j i : ℂ)) = _ from (hN j).2.1, w905124 _ (hN j).2.2, smul_comm]))).2
    rw [neg_neg] at h1
    rw [← w282145, mul_assoc, w063846.e2, mul_add (v424999 _ _), mul_add (v424999 _ _), mul_one, sq, mul_smul_comm, ← mul_assoc (v424999 _ _), h1]
    simp
  · have := congrArg (·.map (Int.castRingHom ℂ)) e
    simp only [Matrix.map_mul, w433610] at this
    rw [w766246, w766246, hτ, vecMul_vecMul τ, vecMul_vecMul τ w464435]
    exact congrArg (fun M => (τ ᵥ* M ᵥ* _) id) this
  obtain ⟨q, w039537, hq⟩ : ∃ q, w379299 D q ∧ q *ᵥ D.y₀ = y := (w354342 _ D.mem y hy).elim fun Y h1 => ⟨_, w445618 D Y, h1.2.symm⟩
  have w011772 : w379299 D (γ.1.map (Int.castRingHom ℝ)) := (cone D).2.2.1 γ hγ
  obtain ⟨v1, m1, v2, w066881, v3, w894543, Y, w223984, y2, w501625, w822701, w372155⟩ := t.w451289 (w354342 x hx) (hX ▸ w011772.2 y hy)
  obtain ⟨z, σ, w744206, hσ, hz, w372155⟩ : ∃ z, ∃ σ : ℝ, w379299 D z ∧ 0 < σ ∧ w850611 * w687699 (Fin N) z = σ • w850611 ∧
      γ.1.map (Int.castRingHom ℝ) *ᵥ y = (z * exp (ad D.L ℝ Y)) *ᵥ x := by
    obtain ⟨⟨s1, p1, h1⟩, ⟨s2, p2, h2⟩, w624511, w042049, h3⟩ := And.intro (w590317 _ m1) (And.intro (w590317 _ w066881) (w590317 _ w894543))
    exact ⟨_, s1 * s2 * w624511, w379299.mul (w379299.mul (w445618 D v1) (w445618 D v2)) (w445618 D v3), by positivity, by
      simp only [w557286, ← Matrix.mul_assoc, h1, h2, h3, Matrix.smul_mul, smul_smul], w372155⟩
  have re : w379299 D (exp (ad D.L ℝ Y)) := w445618 D Y
  have fx : ∀ u, ad D.L ℝ Y *ᵥ u = 0 → (exp (ad D.L ℝ Y)).map ofRealHom *ᵥ v337716 u = v337716 u := fun u hu =>
    (w801708 _ _).symm.trans (by rw [w422105 (by rw [hu, mulVec_zero]), hu, add_zero])
  have w422123 := w789034 hx w223984
  have w070244 := w755093 (ad D.L ℝ Y)
  generalize exp (-ad D.L ℝ Y) = e' at w422123 w070244
  generalize exp (ad D.L ℝ Y) = e at *
  have cm : ∀ s : ℂ, e.map ofRealHom * D.e2 (s • η) = D.e2 (s • η) * e.map ofRealHom := fun s => by
    have h1 : Commute (e.map ofRealHom) (ad D.L ℂ (s • η)) := by
      have := w302944 re.1.2 (s • η)
      rwa [mulVec_smul, show e.map ofRealHom *ᵥ η = η by rw [w987726, mulVec_add, mulVec_smul, fx _ w501625, fx _ w822701]] at this
    exact ((Commute.one_right _).add_right h1).add_right ((h1.pow_right 2).smul_right _)
  have c1 := cm 1
  have c2 := cm (-1)
  rw [one_smul] at c1
  rw [neg_one_smul] at c2
  obtain ⟨R, hR⟩ := rep _ _ (w302944 re.1.2) (w665366 w070244) fun u hu => ⟨1, by rw [fx u (y2 u hu), one_smul]⟩
  have w043364 : R.det ^ 2 = 1 := by
    have h1 := w065942 (w178655 D.L T * e.map ofRealHom) (w466090 * R) (by
      have h2 : w178655 D.L (v337716 x) = (w178655 D.L x).map ofRealHom := by
        rw [w178655, w178655, w108612, two_smul, two_smul, ← RingHom.mapMatrix_apply, map_add, map_add, map_one, map_pow]
        rfl
      have h3 : w178655 D.L x * e * (w178655 D.L x * e) = 1 := by
        nth_rw 1 [← w422123]
        simp only [← mul_assoc, w310680 hx.1, one_mul]
        rw [mul_assoc e', w310680 hx.1, mul_one, mul_eq_one_comm.1 w070244]
      rw [hT, hp.w178655 w221971, h2, mul_assoc _ (D.e2 (-η)), ← c2, ← mul_assoc _ (e.map _), mul_assoc (D.e2 η) _ (e.map _), ← Matrix.map_mul]
      simp only [mul_assoc, ← mul_assoc (D.e2 (-η)) (D.e2 η), ee', one_mul]
      rw [← mul_assoc _ _ (D.e2 (-η)), w665366 h3, one_mul, w221971])
      (by rw [w557286, ← Matrix.mul_assoc, w656272, Matrix.mul_assoc, hR, Matrix.mul_assoc])
    rwa [det_mul, mul_pow, w065942 _ _ (w310680 w908345) w656272, one_mul] at h1
  have w402510 := w379299.mul w744206 re
  obtain ⟨k, rk, hk, eγ⟩ : ∃ k, w379299 D k ∧ k *ᵥ D.y₀ = D.y₀ ∧ γ.1.map (Int.castRingHom ℝ) * q = z * (e * (g₁ * k)) :=
    ⟨_, w379299.mul w575353 (w379299.mul ((cone D).2.1 _ w402510).1 (w379299.mul w011772 w039537)), by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hq, w372155, mulVec_mulVec x, nonsing_inv_mul _ w402510.1.1,
        one_mulVec, e0], by rw [← mul_assoc g₁, w931234, one_mul, ← mul_assoc z, mul_nonsing_inv_cancel_left _ _ w402510.1.1]⟩
  have w460362 := w379299.mul w575353 (w379299.mul re (w379299.mul r1 rk))
  have h1 : (W * w687699 (Fin N) γ.1).map (Int.castRingHom ℝ) = σ • (w850611 * w687699 (Fin N) e * w687699 (Fin N) (g₁ * k * q⁻¹)) := by
    rw [Matrix.map_mul, w433610, ← mul_nonsing_inv_cancel_right q (γ.1.map _) w039537.1.1, eγ, mul_assoc, mul_assoc e, w557286,
      w557286, ← Matrix.mul_assoc, ← hWr, hz, Matrix.smul_mul, Matrix.mul_assoc w850611]
  have w942729 : ∀ {p q : Type} (M : Matrix p q ℝ), (σ • M).map ofRealHom = (σ : ℂ) • M.map ofRealHom :=
    fun M => Matrix.ext fun _ _ => ofReal_mul _ _
  refine ⟨σ, _, k, q, R, hσ, w460362, rk, w039537, hk, hq, w043364, ?_, ?_, ?_⟩
  · rw [h1, ← mul_assoc g₁, w931234, one_mul, mul_assoc e, w557286 e, Matrix.mul_assoc]
  · rw [← w652731, h1, w942729, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, w652731, w433610 _ e, hR, Matrix.mul_assoc R]
  have h2 : D.w825404 (G * (z.map ofRealHom * (e * (g₁ * k)).map ofRealHom)) D.y₀ =
      σ * D.w825404 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀ := by
    have h3 := congrArg (·.map ofRealHom) hz
    simp only [Matrix.map_mul, w433610, w942729, hWr, w652731] at h3
    have h4 : D.e2 (D.co D.y₀ D.y₀) = 1 := by
      simp only [w063846.co, w063846.pm, w063846.w046811, smul_mulVec, sub_mulVec, sq, ← mulVec_mulVec, w567354, mulVec_zero, smul_zero,
        sub_zero, w063846.e2, w611040, mul_zero, add_zero]
    have h5 : (g₁ * k).map ofRealHom * D.v132842 D.y₀ = D.v132842 x * (g₁ * k).map ofRealHom := by
      have := w592388 (w302944 (w379299.mul r1 rk).1.2) I (v337716 D.y₀)
      rwa [show (g₁ * k).map ofRealHom *ᵥ v337716 D.y₀ = _ from (w801708 _ _).symm, ← mulVec_mulVec, hk, e1] at this
    rw [w766246, w557286, ← vecMul_vecMul, hτ, vecMul_vecMul τ, h3, vecMul_smul, smul_vecMul, smul_vecMul, ← hτ,
      Pi.smul_apply, ← w766246, smul_eq_mul]
    unfold w063846.w825404
    rw [h4, hG, Matrix.map_mul (L := g₀), Matrix.map_mul (L := e)]
    simp only [mul_one, mul_assoc, h5]
    rw [← mul_assoc (D.e2 _), ← c2, mul_assoc, ← mul_assoc (D.e2 _), n1]
  obtain ⟨h3, h4⟩ := w379299.w225675 cone w039537
  have h5 := (w379299.w225675 cone w460362).1
  have w911673 := congrArg norm (h4 (G * v930430 D γ))
  rw [hq] at h3 w911673
  rw [mul_assoc, show v930430 D γ = _ from (w652731 γ.1).symm, ← Matrix.map_mul, eγ, Matrix.map_mul, h2, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hσ.le, w652731] at w911673
  obtain ⟨C, c, h7, -⟩ := (cone D).2.2.2.2
  refine mul_right_cancel₀ (h7 _ ho).1.ne' ?_
  change _ = ‖D.w825404 (G * v930430 D γ) y‖ * _ at w911673
  generalize ‖D.w825404 (G * v930430 D γ) y‖ = j at *
  generalize ‖D.w825404 (q.map ofRealHom) D.y₀‖ = w542547 at *
  generalize ‖D.w825404 ((g₀ * (e * (g₁ * k))).map ofRealHom) D.y₀‖ = jp at *
  generalize v376252 D ((g₀ * (e * (g₁ * k))) *ᵥ D.y₀) = gp at *
  linear_combination (-j ^ 2 * gp) * h3 + σ ^ 2 * v376252 D y * h5 - gp * v376252 D y * (σ * jp + j * w542547) * w911673

end w581521.w964983.G
