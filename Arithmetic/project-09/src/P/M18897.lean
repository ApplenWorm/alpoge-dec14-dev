import P.M45419
import P.M41531
import P.M16563
import P.M25531

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.w550005

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem w741633 {R L : Type} [CommRing R] [Algebra k R] [CommRing L] [Algebra k L] (φ : R →ₐ[k]
    L)
    {N : ℕ} (S : Fin N → R) (P : MvPolynomial (Fin N) k) : φ (aeval S P) = aeval (fun i => φ (S i))
        P := by
  rw [← AlgHom.comp_apply, comp_aeval]

def w198431 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] K :=
  { w288685 ξ t with
    commutes' := fun c => by
      change w288685 ξ t (algebraMap k _ c) = _
      rw [Polynomial.algebraMap_apply, w916771, w293528]
      exact AlgHom.commutes _ _ }

theorem w225863 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    w198431 ξ t S = w288685 ξ t S := rfl

theorem w708173 (ξ : Fin n → K) (t : K) (h : MvPolynomial (Fin n) k) :
    w288685 ξ t (Polynomial.C h) = aeval ξ h := w293528 ξ t h

def lift {ι : Type} (a : Fin n → ι) (b : ι) (S : Polynomial (MvPolynomial (Fin n) k)) : MvPolynomial
    ι k :=
  S.eval₂ (rename a).toRingHom (X b)

theorem w830408 {ι L : Type} [CommRing L] [Algebra k L] (f : ι → L) (a : Fin n → ι) (b : ι)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    aeval f (lift a b S) = S.eval₂ (aeval (f ∘ a)).toRingHom (f b) := by
  change (aeval f).toRingHom (S.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun q => by simp [aeval_rename]
  · simp

variable [Algebra k ℂ]

def w994805 (p : v506607 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →ₐ[k] ℂ :=
  { w765188 p with
    commutes' := fun c => by
      change w765188 p (algebraMap k _ c) = _
      simp [w765188, Polynomial.algebraMap_apply] }

theorem w997177 (p : v506607 n × ℂ) (S : Polynomial (MvPolynomial (Fin n) k)) :
    w994805 p S = w765188 p S := rfl

theorem w913473 (p : v506607 n × ℂ) (h : MvPolynomial (Fin n) k) :
    w765188 p (Polynomial.C h) = aeval p.1 h := by
  simp [w765188]

theorem w794514 {N : ℕ} (y : v506607 N) (P : MvPolynomial (Fin N) k) :
    eval y (map (algebraMap k ℂ) P) = aeval y P := by
  rw [eval_map, aeval_def]

theorem w154907 {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : v748001 n}
    (w512847 : w744866 ξ t Δ Z) : aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, hdvd⟩, -⟩ := w512847
  intro h0
  have hΔ : Δ ≠ 0 := by
    rintro rfl
    exact Z.w176771 (by rw [hdisc, map_zero])
  have hd : P ∣ Polynomial.C Δ := (hdvd _).1 (by rw [w293528]; exact h0)
  have w795580 : P.natDegree = Z.eqn.natDegree := by
    rw [hP, w379750, Polynomial.natDegree_map_eq_of_injective
      (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)]
  have h := Polynomial.natDegree_le_of_dvd hd (Polynomial.C_ne_zero.mpr hΔ)
  rw [Polynomial.natDegree_C, w795580] at h
  exact Z.degree_pos.ne' (Nat.le_zero.mp h)

section w403563

variable {M : ℕ} {C : Cone (M + 1) n} {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z :
    v748001 n}
  {u : w045503 C Z} {x : Fin (M + 1) → K} {S : Fin (M + 1) → Polynomial (MvPolynomial (Fin n)
      k)}

omit [Algebra k ℂ] in
theorem w349663 (hS : ∀ i, w492717 ξ t (S i) = aeval ξ Δ * x i) (i : Fin (M + 1)) :
    w288685 ξ t (S i) = aeval ξ Δ * x i := hS i

omit [Algebra k ℂ] in
theorem w742580 (hS : ∀ i, w492717 ξ t (S i) = aeval ξ Δ * x i) {e : ℕ} {P : MvPolynomial
    (Fin (M + 1)) k}
    (hP : P.IsHomogeneous e) : w288685 ξ t (aeval S P) = aeval ξ Δ ^ e * aeval x P := by
  rw [← w225863, w741633]
  simp only [w225863, w349663 hS]
  exact w306198 hP _ x

theorem w970787 (he : u.e = 1) (hnum : ∀ i, u.num 0 i = w379750 (S i)) {p : v506607 n × ℂ} (hp :
    p ∈ Z.w715738)
    (i : Fin (M + 1)) : w765188 p (S i) = eval p.1 Z.w739387 * u.v779970 p i := by
  have h : u.v779970 p i = w765188 p (S i) / eval p.1 Z.w739387 := by
    simp only [w045503.v779970, v748001.v455516, he, pow_one, hnum, w426176]
  rw [h, mul_div_cancel₀ _ hp.2]

theorem w668694 (he : u.e = 1) (hnum : ∀ i, u.num 0 i = w379750 (S i)) {p : v506607 n × ℂ}
    (hp : p ∈ Z.w715738) {e : ℕ} {P : MvPolynomial (Fin (M + 1)) k} (hP : P.IsHomogeneous e) :
    w765188 p (aeval S P) = eval p.1 Z.w739387 ^ e * eval (u.v779970 p) (map (algebraMap k ℂ) P) := by
  rw [← w997177, w741633]
  simp only [w997177, w970787 he hnum hp, w794514]
  exact w306198 hP _ _

end w403563

theorem v950857 (Y : v827334 k K) {C : Cone (Y.M + 1) n} {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : v748001 n} {u : w045503 C Z} (hC : w911593 (k := k) Y.x
        C.w715738)
    (w512847 : w744866 ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
             k))
    (hnum : ∀ i, u.num 0 i = w379750 (S i)) (hS : ∀ i, w492717 ξ t (S i) = aeval ξ Δ * Y.x i)
    {e : ℕ} {B : MvPolynomial (Fin (Y.M + 1)) k} {F : Fin n ⊕ Fin 3 → MvPolynomial (Fin (Y.M + 1))
        k}
    (hB : B.IsHomogeneous e) (hF : ∀ l, (F l).IsHomogeneous (e + 1)) (w434634 : aeval Y.x B ≠ 0)
    (hξ : ∀ i, ξ i * aeval Y.x B = aeval Y.x (F (.inl i))) (ht : t * aeval Y.x B = aeval Y.x (F
        (.inr 0)))
    (hd : (aeval ξ Δ)⁻¹ * aeval Y.x B = aeval Y.x (F (.inr 1))) (y : v506607 (Y.M + 1)) (hy : y ∈
        C.w715738)
    (w349350 : eval y (map (algebraMap k ℂ) (X 0 * B)) ≠ 0) : ∃ p ∈ Z.w715738, y = y 0 • u.v779970 p := by
  rw [w794514] at w349350
  have hy0 : y 0 ≠ 0 := fun h => w349350 (by simp [h])
  have w344344 : aeval y B ≠ 0 := fun h => w349350 (by simp [h])
  have w764911 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  let G : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → MvPolynomial (Fin (Y.M + 1)) k := Sum.elim F fun i => X
      i * B
  have hG : ∀ l, (G l).IsHomogeneous (e + 1) := by
    rintro (l | i)
    · exact hF l
    · simpa [G, add_comm] using (isHomogeneous_X k i).mul hB
  let w : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → K := fun l => aeval Y.x (G l) / aeval Y.x (X 0 * B)
  let w' : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) → ℂ := fun l => aeval y (G l) / aeval y (X 0 * B)
  have tr : ∀ Q₁ Q₂ : MvPolynomial ((Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1)) k,
      aeval w Q₁ = aeval w Q₂ → aeval w' Q₁ = aeval w' Q₂ := by
    intro Q₁ Q₂ h
    have h' := w571283 (Q₁ - Q₂) hG hB1 hC hy (by rw [w764911]; exact w434634) w349350
      (by rw [map_sub]; exact sub_eq_zero.mpr h)
    rwa [map_sub, sub_eq_zero] at h'
  let a : Fin n → (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := fun i => .inl (.inl i)
  let b : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 0)
  let d : (Fin n ⊕ Fin 3) ⊕ Fin (Y.M + 1) := .inl (.inr 1)
  let p : v506607 n × ℂ := (w' ∘ a, w' b)
  have hwa : w ∘ a = ξ := by
    funext i
    change aeval Y.x (F (.inl i)) / aeval Y.x (X 0 * B) = ξ i
    rw [w764911, ← hξ i, mul_div_cancel_right₀ _ w434634]
  have hwb : w b = t := by
    change aeval Y.x (F (.inr 0)) / aeval Y.x (X 0 * B) = t
    rw [w764911, ← ht, mul_div_cancel_right₀ _ w434634]
  have w721472 : w d = (aeval ξ Δ)⁻¹ := by
    change aeval Y.x (F (.inr 1)) / aeval Y.x (X 0 * B) = _
    rw [w764911, ← hd, mul_div_cancel_right₀ _ w434634]
  have w107972 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w (lift a b P) = w492717 ξ t P := fun
      P => by rw [w830408, hwa, hwb]; rfl
  have w167635 : ∀ P : Polynomial (MvPolynomial (Fin n) k), aeval w' (lift a b P) = w765188 p P := fun
      P => by rw [w830408]; rfl
  obtain ⟨P, hP, -, hdvd⟩ := w512847.2.1
  have hD := w154907 w512847
  have ha : w765188 p P = 0 := by
    have h := tr (lift a b P) 0 (by rw [w107972, map_zero]; exact (hdvd P).2 dvd_rfl)
    rwa [map_zero, w167635] at h
  have hb' : w765188 p (Polynomial.C Δ) * w' d = 1 := by
    have h := tr (lift a b (Polynomial.C Δ) * X d) 1
      (by rw [map_mul, w107972, aeval_X, w721472, w293528, map_one, mul_inv_cancel₀ hD])
    rwa [map_mul, w167635, aeval_X, map_one] at h
  have hdisc : eval p.1 Z.w739387 ≠ 0 := by
    rw [← w512847.w937512]
    exact left_ne_zero_of_mul_eq_one hb'
  have hc : ∀ i, w765188 p (S i) = w765188 p (Polynomial.C Δ) * (y i / y 0) := by
    intro i
    have hwx : w (.inr i) = Y.x i := by
      change aeval Y.x (X i * B) / aeval Y.x (X 0 * B) = _
      rw [w764911, map_mul, aeval_X, mul_div_cancel_right₀ _ w434634]
    have w221638 : w' (.inr i) = y i / y 0 := by
      change aeval y (X i * B) / aeval y (X 0 * B) = _
      simp only [map_mul, aeval_X]
      exact mul_div_mul_right _ _ w344344
    have h := tr (lift a b (S i)) (lift a b (Polynomial.C Δ) * X (.inr i))
      (by rw [w107972, map_mul, w107972, aeval_X, hwx, w293528, hS i])
    rwa [w167635, map_mul, w167635, aeval_X, w221638] at h
  refine ⟨p, ?_, ?_⟩
  · change w021680 Z.eqn p = 0 ∧ eval p.1 Z.w739387 ≠ 0
    exact ⟨by rw [hP, ← w426176]; exact ha, hdisc⟩
  · funext i
    have hu : u.v779970 p i = y i / y 0 := by
      simp only [w045503.v779970, v748001.v455516, he, pow_one, hnum, ← w426176, ←
          w512847.w937512]
      rw [hc i, mul_div_cancel_left₀ _ (by rwa [w512847.w937512])]
    rw [Pi.smul_apply, smul_eq_mul, hu, mul_div_cancel₀ _ hy0]

theorem w288622 (z : v506607 n) (i : Fin (n + 1)) :
    ‖(Fin.cons 1 z : Fin (n + 1) → ℂ) i‖ ^ 2 ≤ 1 + w142498 z := by
  have h0 : 0 ≤ w142498 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa using h0
  · have h := Finset.single_le_sum (f := fun l => ‖z l‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ l)
    simp only [Fin.cons_succ]
    exact h.trans (le_add_of_nonneg_left zero_le_one)

theorem v983619 (hBD : w878916) (Y : v827334 k K) {C : Cone (Y.M + 1) n}
    {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : v748001 n} {u : w045503 C Z}
    (w512847 : w744866 ξ t Δ Z) (he : u.e = 1) (S : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n)
             k))
    (hnum : ∀ i, u.num 0 i = w379750 (S i)) (hS : ∀ i, w492717 ξ t (S i) = aeval ξ Δ * Y.x i)
    {E j e : ℕ} {s : K} (w114966 : w884518 k Y.x ξ E j s) {A B : MvPolynomial (Fin (Y.M + 1)) k}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hsA : s * aeval Y.x B = aeval Y.x A) :
    ∃ c : ℝ, ∀ p ∈ Z.w715738, ‖eval (u.v779970 p) (map (algebraMap k ℂ) A)‖ ^ 2 * w142498 (u.v779970 p) ^ E ≤
      c * ‖eval (u.v779970 p) (map (algebraMap k ℂ) B)‖ ^ 2 * (1 + w142498 p.1) ^ j := by
  classical
  let w285526 : Fin (n + 1) → MvPolynomial (Fin n) k := Fin.cons 1 fun l => X l
  let w664428 : Fin (Y.M + 1) → Polynomial (MvPolynomial (Fin n) k) := fun b => aeval S A * S b ^ E
  let G : Fin (n + 1) → Polynomial (MvPolynomial (Fin n) k) :=
    fun i => aeval S B * Polynomial.C (Δ ^ E * w285526 i ^ j)
  have hcons : ∀ i, aeval ξ (w285526 i) = (Fin.cons 1 ξ : Fin (n + 1) → K) i := by
    intro i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [w285526]
  have w793817 : ∀ (z : v506607 n) i, aeval z (w285526 i) = (Fin.cons 1 z : Fin (n + 1) → ℂ) i := by
    intro z i
    refine Fin.cases ?_ (fun l => ?_) i <;> simp [w285526]
  have hdom : ∀ b, w685947 k (fun i => w288685 ξ t (G i)) (w288685 ξ t (w664428 b)) := by
    intro b
    have h := (w114966 b).v731108 (aeval ξ Δ ^ (e + E) * aeval Y.x B)
    convert h using 1
    · funext i
      simp only [G, map_mul, w742580 hS hB, w708173, map_pow, hcons]
      ring
    · simp only [w664428, map_mul, map_pow, w742580 hS hA, w349663 hS, ← hsA]
      ring
  choose c hc using fun b => hBD k K (Fin (n + 1)) n ξ t Δ Z (w664428 b) G w512847 (hdom b)
  refine ⟨(Y.M + 1 : ℝ) ^ E * (n + 1) * ∑ b, |c b|, fun p hp => ?_⟩
  have hD : eval p.1 Z.w739387 ≠ 0 := hp.2
  have w874692 : aeval p.1 Δ = eval p.1 Z.w739387 := by rw [w512847.1, w794514]
  have w608906 : ∀ b, w765188 p (w664428 b) = eval p.1 Z.w739387 ^ e * eval (u.v779970 p) (map (algebraMap k ℂ)
      A) *
      (eval p.1 Z.w739387 * u.v779970 p b) ^ E := by
    intro b
    simp only [w664428, map_mul, map_pow, w668694 he hnum hp hA, w970787 he hnum hp]
  have w268925 : ∀ i, w765188 p (G i) = eval p.1 Z.w739387 ^ e * eval (u.v779970 p) (map (algebraMap k ℂ) B)
      *
      (eval p.1 Z.w739387 ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j) := by
    intro i
    simp only [G, map_mul, w668694 he hnum hp hB, w913473, map_pow, w793817, w874692]
  obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => ‖u.v779970 p b‖ ^ 2)
      Finset.univ_nonempty
  have w724563 : 0 ≤ w142498 (u.v779970 p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have w654061 : w142498 (u.v779970 p) ≤ (Y.M + 1 : ℝ) * ‖u.v779970 p b‖ ^ 2 := by
    calc w142498 (u.v779970 p) ≤ ∑ _i : Fin (Y.M + 1), ‖u.v779970 p b‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => hbmax i (Finset.mem_univ i)
      _ = _ := by simp
  set a := ‖eval (u.v779970 p) (map (algebraMap k ℂ) A)‖ ^ 2
  set β := ‖eval (u.v779970 p) (map (algebraMap k ℂ) B)‖ ^ 2
  set W := ∑ i, (‖(Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i‖ ^ 2) ^ j
  have h1 := hc b p hp
  simp only [← w426176, w608906, w268925, w142498] at h1
  have hX : ‖eval p.1 Z.w739387 ^ e * eval (u.v779970 p) (map (algebraMap k ℂ) A) * (eval p.1 Z.w739387 *
      u.v779970 p b) ^ E‖ ^ 2
      = (‖eval p.1 Z.w739387‖ ^ 2) ^ (e + E) * (a * (‖u.v779970 p b‖ ^ 2) ^ E) := by
    simp only [a, norm_mul, norm_pow]; ring
  have hY : ∑ i, ‖eval p.1 Z.w739387 ^ e * eval (u.v779970 p) (map (algebraMap k ℂ) B) *
      (eval p.1 Z.w739387 ^ E * (Fin.cons 1 p.1 : Fin (n + 1) → ℂ) i ^ j)‖ ^ 2 =
        (‖eval p.1 Z.w739387‖ ^ 2) ^ (e + E) * (β * W) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [β, norm_mul, norm_pow]; ring
  rw [hX, hY] at h1
  have hpos : 0 < (‖eval p.1 Z.w739387‖ ^ 2) ^ (e + E) := by positivity
  have h2 : a * (‖u.v779970 p b‖ ^ 2) ^ E ≤ c b * (β * W) := by
    refine le_of_mul_le_mul_left ?_ hpos
    calc _ ≤ c b * ((‖eval p.1 Z.w739387‖ ^ 2) ^ (e + E) * (β * W)) := h1
      _ = _ := by ring
  have hW : W ≤ (n + 1) * (1 + w142498 p.1) ^ j := by
    calc W ≤ ∑ _i : Fin (n + 1), (1 + w142498 p.1) ^ j :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (sq_nonneg _) (w288622 p.1 i) j
      _ = _ := by simp
  have hβ : 0 ≤ β := sq_nonneg _
  have w547309 : 0 ≤ W := Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _
  have hcb : |c b| ≤ ∑ b, |c b| := Finset.single_le_sum (f := fun b => |c b|) (fun _ _ => abs_nonneg
      _)
    (Finset.mem_univ b)
  have h3 : c b * (β * W) ≤ |c b| * (β * ((n + 1) * (1 + w142498 p.1) ^ j)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg hβ w547309)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hβ) (abs_nonneg _))
  have w446341 : 0 ≤ w142498 p.1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnp : 0 ≤ (1 + w142498 p.1) ^ j := pow_nonneg (by linarith) _
  calc a * w142498 (u.v779970 p) ^ E ≤ a * ((Y.M + 1 : ℝ) * ‖u.v779970 p b‖ ^ 2) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w724563 w654061 E) (sq_nonneg _)
    _ = (Y.M + 1 : ℝ) ^ E * (a * (‖u.v779970 p b‖ ^ 2) ^ E) := by rw [mul_pow]; ring
    _ ≤ (Y.M + 1 : ℝ) ^ E * (|c b| * (β * ((n + 1) * (1 + w142498 p.1) ^ j))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
    _ = ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + w142498 p.1) ^ j) * |c b| := by ring
    _ ≤ ((Y.M + 1 : ℝ) ^ E * (n + 1) * β * (1 + w142498 p.1) ^ j) * ∑ b, |c b| :=
        mul_le_mul_of_nonneg_left hcb (mul_nonneg (mul_nonneg (by positivity) hβ) hnp)
    _ = _ := by ring

end w439130.w772194.w550005

namespace w439130.w772194

open w550005 in
theorem w137399 : w588636 := by
  intro hBD w147088 k K _ _ _ _ n Y C ξ t Δ Z u m j s δ hC w966771 hm hj hs w114966
  classical
  obtain ⟨w512847, he, hnum⟩ := w966771
  choose S w879105 hS using hnum
  obtain ⟨e, B, F, hB, hF, w434634, hz⟩ := w340495 Y
    (Sum.elim ξ ![t, (aeval ξ Δ)⁻¹, s] : Fin n ⊕ Fin 3 → K)
  have w764911 : aeval Y.x (X 0 * B) = aeval Y.x B := by simp [Y.x_zero]
  have hB1 : (X 0 * B).IsHomogeneous (e + 1) := by
    simpa [add_comm] using (isHomogeneous_X k (0 : Fin (Y.M + 1))).mul hB
  have hsA : s * aeval Y.x (X 0 * B) = aeval Y.x (F (.inr 2)) := by
    rw [w764911]; simpa using hz (.inr 2)
  obtain ⟨c, hc⟩ := v983619 hBD Y w512847 he S w879105 hS w114966 (hF (.inr 2)) hB1 hsA
  have w167635 := v950857 Y hC w512847 he S w879105 hS hB hF w434634 (fun i => by simpa using hz (.inl i))
    (by simpa using hz (.inr 0)) (by simpa using hz (.inr 1))
  have hAB : aeval Y.x (F (.inr 2) * (X 0 * B)) ≠ 0 := by
    rw [map_mul, ← hsA, w764911]
    exact mul_ne_zero (mul_ne_zero hs w434634) w434634
  obtain ⟨S₀, h₀, hh₀, w209012⟩ := w512847.2.2 (aeval Y.x (F (.inr 2) * (X 0 * B)))⁻¹
  have w234476 : (F (.inr 2) * (X 0 * B)).IsHomogeneous ((e + 1) + (e + 1)) := (hF _).mul hB1
  refine ⟨map (algebraMap k ℂ) h₀, fun h => hh₀ (map_injective _ (algebraMap k ℂ).injective (by
      simpa using h)),
    fun p hp hph => w147088 Y.M n (e + 1) m j C Z u _ _ δ c ((hF _).map _) (hB1.map _) hm hj w167635 hc p hp
        ?_⟩
  have w107972 : w288685 ξ t (aeval S (F (.inr 2) * (X 0 * B)) * S₀) =
      w288685 ξ t (Polynomial.C (Δ ^ ((e + 1) + (e + 1)) * h₀)) := by
    rw [map_mul, w742580 hS w234476, w916771 ξ t S₀, ← w209012, w708173, mul_assoc,
      mul_inv_cancel_left₀ hAB, map_mul, map_pow]
  have w575759 := w512847.w789641 w107972 hp
  rw [map_mul (w765188 p), w668694 he w879105 hp w234476, w913473, map_mul (aeval p.1),
      map_pow (aeval p.1),
    show aeval p.1 Δ = eval p.1 Z.w739387 by rw [w512847.1, w794514], ← w794514 p.1 h₀,
    map_mul (map (algebraMap k ℂ))] at w575759
  intro h0
  rw [h0, mul_zero, zero_mul] at w575759
  exact mul_ne_zero (pow_ne_zero _ hp.2) hph w575759.symm

end w439130.w772194
