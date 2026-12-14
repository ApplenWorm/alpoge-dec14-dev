import P.M62117
import P.M14176
import P.M36673
import P.M53158

set_option autoImplicit false
namespace w399838.w561525.w337339
open w581521 MvPolynomial
open w926680 (w380327 w816164)
open w926680.J (w484330)
variable {D : w063846} {κ : Type} [Fintype κ] {k : ℕ} {a b : w295602 D.n ℝ → κ → ℂ}

theorem v202846 {r w : ℕ} {θ : w295602 D.n ℝ → Fin r → ℂ} (W : v568754.w654877 D 3 θ w) (d : w806956 D k b) :
    ∃ C : ℝ, ∀ y ∈ D.X, ∀ i, ‖θ y i‖ ^ k ≤ C * ‖b y‖ ^ w := by
  choose C hC using fun i => d.2 w (fun y => θ y i ^ k) (mul_comm w k ▸ (W.2 k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  obtain ⟨C', h⟩ := Finite.exists_le C
  exact ⟨C', fun y m i => (norm_pow _ _).ge.trans ((hC i y m).trans (mul_le_mul_of_nonneg_right (h i) (by positivity)))⟩
theorem w806956.v164908 (w925231 : w006228) (d : w806956 D k b) {y} (m : y ∈ D.X) : b y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, B⟩ := w925231 D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  obtain ⟨C, h⟩ := v202846 W d
  refine B.model.ne y m (funext fun i => norm_eq_zero.1 (pow_eq_zero_iff d.1.ne' |>.1 (le_antisymm ?_ (by positivity))))
  simpa [z, W.1.ne'] using h y m i
theorem w133911 (lv : F.w249175) (w925231 : w006228) (it : v568754.w299484) (ho : v568754.w444342) {Γ Y} (L : w816164 D Γ Y)
    (h : ∀ i, w380327 D Γ 1 k (a · i) ∧ w380327 D Γ 1 k (b · i)) (d : w806956 D k b) (e : ∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) :
    ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y := by
  simp only [w484330] at h
  obtain ⟨r, θ, 𝒯, B⟩ := w925231 D 3 (by decide) dvd_rfl
  obtain ⟨w, W⟩ := B.full
  have I := fun j u m => it D 3 _ θ 𝒯 (by decide) dvd_rfl B w j Γ u m W ⟨L.1, ⟨L.2.1.ne'⟩⟩
  have n := fun y => w806956.v164908 w925231 d (y := y)
  obtain ⟨C, hC⟩ := v202846 W d
  have w236842 : ∀ i, ∃ c : ℝ, ∀ y ∈ D.X, ‖a y i‖ ≤ max 1 c * ‖b y‖ := fun i => by
    obtain ⟨P, m, p⟩ := I k (fun y => a y i ^ w) ((v568754.w457948 D).pow_mem (h i).1.1 w) fun γ g y u =>
      (congrArg (· ^ w) ((h i).1.2 γ g y u)).trans (by ring)
    refine (w744003 m (max 1 C)).imp fun c hc y u => ?_
    have ρ := norm_pos_iff.2 (n y u)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((‖b y‖ : ℂ) ^ w)⁻¹ d.1
    have q : ‖s‖ ^ k = (‖b y‖ ^ w)⁻¹ := by rw [← norm_pow, hs, norm_inv, norm_pow, Complex.norm_real, norm_norm]
    have := hc _ ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => w022064 d.1 (by
      rw [Pi.smul_apply, norm_smul, mul_pow, q, inv_mul_le_iff₀' (by positivity)]; exact hC y u j)) _ (p s y u)
    rw [norm_mul, norm_pow, norm_pow, q, ← div_eq_inv_mul, ← div_pow] at this
    exact (div_le_iff₀ ρ).1 (w022064 W.1 this)
  choose c hc using w236842
  obtain ⟨c', l⟩ := Finite.exists_le c
  choose α dα eα using fun i => (h i).1.1.1
  choose β w488982 eβ using fun i => (h i).2.1.1
  obtain ⟨φ, w128438, w607904⟩ := w972899 dα w488982 (Set.forall_mem_image.2 fun y u => (Function.ne_iff.1 (n y u)).imp fun i v => (eβ i y u).symm.trans_ne v)
    (Set.forall_mem_image.2 fun y u i j => by rw [← eα i y u, ← eα j y u, ← eβ i y u, ← eβ j y u]; exact e y u i j)
  have f : ∀ y ∈ D.X, a y = φ (D.co D.y₀ y) • b y := fun y u => funext fun i =>
    (eα i y u).trans ((w607904 _ ⟨y, u, rfl⟩ i).trans (congrArg _ (eβ i y u).symm))
  have H : D.w750543 fun y => φ (D.co D.y₀ y) := ⟨φ, w128438, fun _ _ => rfl⟩
  obtain ⟨P, m, p⟩ := I 0 _ ⟨H, max 1 c', 0, fun y u => by
      rw [pow_zero, mul_one, ← mul_le_mul_iff_left₀ (norm_pos_iff.2 (n y u)), ← norm_smul, ← f y u]
      exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (hc i y u).trans (by gcongr; exact l i)⟩ fun γ g y u => by
    have v := v568754.w893910 lv (L.1 g) u
    obtain ⟨i, z⟩ := Function.ne_iff.1 (n _ v)
    refine mul_right_cancel₀ z ((congrFun (f _ v) i).symm.trans (((h i).1.2 γ g y u).trans ?_))
    show _ * a y i = _
    rw [show b (v089970 γ y) i = _ * b y i from (h i).2.2 γ g y u, show a y i = _ * b y i from congrFun (f y u) i]
    ring
  refine ⟨φ (D.co D.y₀ D.y₀), fun y u => (f y u).trans (congrArg (· • _) (isPreconnected_connectedComponentIn.constant_of_mapsTo
    (Polynomial.finite_setOfPred_isRoot (m.map (eval 0)).ne_zero).isDiscrete ((ho D).2.1 _ H).1 (fun x v => ?_) u
      (mem_connectedComponentIn D.mem)))⟩
  simpa using p 0 x v
theorem w443571 (lv : F.w249175) (w925231 : w006228) (it : v568754.w299484) (ho : v568754.w444342) : w919074 := fun _ _ _ _ _ _ _ => w133911 lv w925231 it ho

end w399838.w561525.w337339
