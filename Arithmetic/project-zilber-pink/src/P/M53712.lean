import P.M94191
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w581521.w704916.P
open Matrix Finset w581521.L
open w933418 (v088177)
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {N N' n : ℕ} {c : Fin N → w427199 N B} {L : w148367 N}

theorem w264436 {S ι : Type} [CommRing S] [Algebra S B] (s : Finset ι) (D : ι → Derivation S B B) (x : B) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := map_sum (AddMonoidHom.mk' (fun D : Derivation S B B => D x) fun _ _ => rfl) D s
def w671122 (c : Fin N → w427199 N B) : w295602 N B →ₗ[B] w427199 N B := Fintype.linearCombination B c
theorem w423593 (c : Fin N → w427199 N B) (x : w295602 N B) : v654344 c x = w671122 c x := rfl
theorem w133153 (c : Fin N → w427199 N B) (j : Fin N) : v654344 c (Pi.single j 1) = c j := by simp [v654344, Pi.single_apply]
theorem w100215 (β : B →+* R) (c : Fin N → w427199 N B) (x : w295602 N B) : (v654344 c x).map β = v654344 (fun i => (c i).map β) (β ∘ x) := by
  ext p q; simp [v654344, Matrix.sum_apply]
theorem w600122 (β : B →+* R) (x : w295602 N B) : (ad L B x).map β = ad L R (β ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem w101144 {ι κ : Type} [Fintype κ] (β : B →+* R) (g : Matrix ι κ B) (x : κ → B) : β ∘ (g *ᵥ x) = g.map β *ᵥ (β ∘ x) :=
  funext fun i => β.map_mulVec g x i
theorem Lie.map (h : Lie c) (β : B →+* R) : Lie fun i => (c i).map β :=
  ⟨fun i j k => (congrArg β (h.1 i j k)).trans (map_neg β _), fun i j => by
    have := congrArg β.mapMatrix (h.2 i j)
    rw [map_sub, map_mul, map_mul] at this
    exact this.trans (w100215 β c fun k => c i k j)⟩
theorem w955392 (h : Lie c) (x y : w295602 N B) : v654344 c (v654344 c x *ᵥ y) = v654344 c x * v654344 c y - v654344 c y * v654344 c x := by
  have e : ∀ i j, w671122 c (c i *ᵥ Pi.single j 1) = c i * c j - c j * c i := fun i j => by
    rw [h.2, mulVec_single_one]; rfl
  conv_lhs => rw [w423593, v654344, pi_eq_sum_univ' y]
  simp only [v654344, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, map_sum, map_smul, e, smul_sub, sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum, smul_smul]
  congr 1
  all_goals first | rfl | exact sum_comm.trans (by simp only [mul_comm])
theorem w818450 {c' : Fin N' → w427199 N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ j, g * c j = v654344 c' (g *ᵥ Pi.single j 1) * g)
    (x : w295602 N B) : g * v654344 c x = v654344 c' (g *ᵥ x) * g := by
  conv_rhs => rw [w423593, pi_eq_sum_univ' x]
  simp only [v654344, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sum_congr rfl fun j _ => congrArg _ (h j)
theorem w410337 {c' : Fin N' → w427199 N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ x, g * v654344 c x = v654344 c' (g *ᵥ x) * g) (β : B →+* R) :
    ∀ x, g.map β * v654344 (fun i => (c i).map β) x = v654344 (fun i => (c' i).map β) (g.map β *ᵥ x) * g.map β := w818450 fun j => by
  have := congrArg (·.map β) (h (Pi.single j 1))
  simp only [Matrix.map_mul, w133153, w100215, mulVec_single_one] at this ⊢
  exact this

section
variable (u : IsUnit (w825663 L B).det)
include u
theorem w292311 {S T : w427199 N B} (h : ∀ z x, z ⬝ᵥ w825663 L B *ᵥ S *ᵥ x = z ⬝ᵥ w825663 L B *ᵥ T *ᵥ x) : S = T :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (w307637 fun z x => by rw [← mulVec_mulVec, ← mulVec_mulVec, h])
theorem w046210 {x y : w295602 N B} (e : ad L B x = ad L B y) : x = y :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun i => by
    have := w891079 (L := L) (Pi.single i 1) x
    rwa [e, ← w891079, single_one_dotProduct, single_one_dotProduct] at this)
theorem v668078 {δ : w427199 N B} (d : ∀ x, ad L B (δ *ᵥ x) = δ * ad L B x - ad L B x * δ) : ∃ y, δ = ad L B y := by
  let φ : w295602 N B →ₗ[B] B := traceLinearMap _ B B ∘ₗ LinearMap.mulRight B δ ∘ₗ w447472 L B
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ w825663 L B *ᵥ y = (ad L B x * δ).trace := ⟨(w825663 L B)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, w292311 u fun a b => ?_⟩
  have := e (ad L B b *ᵥ a)
  rw [w891079, w343292] at this
  rw [w891079, w891079, d, w343292]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B a) _ (ad L B b)] at this ⊢
  exact this.symm
end

theorem w526196 (s : v088177) (β : B →+* R) : (w454723 s B).map β = w454723 s R := by
  rw [w454723, diagonal_map (map_zero β)]; simp [w454723]
theorem w176971 (s : v088177) : w454723 s B ^ 3 = w454723 s B := by
  rw [w454723, diagonal_pow]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.pow_apply]
  generalize s.w a = w
  fin_cases w <;> norm_num
theorem w587337 (s : v088177) (x : w295602 s.N B) : ad s.L B (w454723 s B *ᵥ x) = w454723 s B * ad s.L B x - ad s.L B x * w454723 s B := by
  ext p q
  simp only [w454723, ad, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    map_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases z : s.L.c a p q = 0
  · simp [z]
  · have := congrArg (Nat.cast : ℕ → B) (s.w779923 a q p z)
    push_cast at this
    linear_combination (-(x a * (s.L.c a p q : B))) * this

section
variable {I : Ideal B} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (Ideal.Quotient.mk I)
theorem v556037 {S : w427199 N B} : q S = 0 ↔ ∀ i j, S i j ∈ I := by
  simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
include hI
theorem v303878 {a b : B} (h : a ∈ I) (h' : b ∈ I) : a * b = 0 := hI.le (Ideal.mul_mem_mul h h')
theorem v385319 {S T : w427199 N B} (h : q S = 0) (h' : q T = 0) : S * T = 0 :=
  Matrix.ext fun i j => mul_apply.trans (sum_eq_zero fun k _ => v303878 hI (v556037.1 h i k) (v556037.1 h' k j))
theorem w936885 {g : w427199 N B} (h : IsUnit (q g)) : IsUnit g := by
  obtain ⟨b, e⟩ := ((isUnit_iff_isUnit_det _).1 h).exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← RingHom.map_det, ← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at e
  exact (isUnit_iff_isUnit_det _).2 (.of_mul_eq_one (b * (2 - g.det * b)) (by linear_combination -v303878 hI e e))

theorem w611327 (u : IsUnit (w825663 L B).det) (ρ : w295602 N B →ₗ[B] w427199 N B) (h : ∀ x y, ρ (ρ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (e : ∀ x, q (ρ x) = q (ad L B x)) {η : w427199 N B} (a : ∀ x, ad L B (η *ᵥ x) = η * ad L B x - ad L B x * η)
    (b : ∀ x, ρ (η *ᵥ x) = η * ρ x - ρ x * η) :
    ∃ ψ, q ψ = 0 ∧ ψ * η = η * ψ ∧ ∀ x, (1 + ψ) * ρ x = ad L B ((1 + ψ) *ᵥ x) * (1 + ψ) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, ρ = w447472 L B + φ := ⟨ρ - w447472 L B, (add_sub_cancel _ _).symm⟩
  simp only [LinearMap.add_apply, ← w945512] at h e b ⊢
  replace e : ∀ x, q (φ x) = 0 := fun x => add_eq_left.1 ((map_add _ _ _).symm.trans (e x))
  obtain ⟨T, hT⟩ := toBilin'.surjective (((LinearMap.mul B (w427199 N B)).compl₁₂ (w447472 L B) φ).compr₂ (traceLinearMap _ B B))
  have k : ∀ z x, z ⬝ᵥ w825663 L B *ᵥ ((w825663 L B)⁻¹ * T) *ᵥ x = (ad L B z * φ x).trace := fun z x => by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u, ← toBilin'_apply', hT]; rfl
  have t : q T = 0 := v556037.2 fun i j => by
    rw [← toBilin'_single T i j, hT]
    exact I.sum_mem (t := univ) fun p _ => v556037.1 (show q (ad L B (Pi.single i 1) * φ (Pi.single j 1)) = 0 by
      rw [map_mul, e, mul_zero]) p p
  have z : q ((w825663 L B)⁻¹ * T) = 0 := by rw [map_mul, t, mul_zero]
  generalize (w825663 L B)⁻¹ * T = ψ at k z
  have v : ∀ S, q S = 0 → ∀ y, φ (S *ᵥ y) = 0 ∧ q (ad L B (S *ᵥ y)) = 0 := fun S p y => by
    have m : ∀ i, (S *ᵥ y) i ∈ I := fun i => I.sum_mem (t := univ) fun j _ => I.mul_mem_right _ (v556037.1 p i j)
    refine ⟨?_, v556037.2 fun i j => ?_⟩
    · rw [pi_eq_sum_univ' (S *ᵥ y), map_sum]
      exact sum_eq_zero fun i _ => (map_smul _ _ _).trans (Matrix.ext fun _ _ => v303878 hI (m i) (v556037.1 (e _) _ _))
    · rw [ad, Matrix.sum_apply]
      exact I.sum_mem fun l _ => I.mul_mem_right _ (m l)
  refine ⟨ψ, z, w292311 u fun z x => ?_, fun x => ?_⟩
  · have p : φ (η *ᵥ x) = η * φ x - φ x * η := by linear_combination (norm := noncomm_ring) b x - a x
    have r := k (η *ᵥ z) x
    rw [w891079, a] at r
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, p, w891079, a]
    simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B z) _ η] at r ⊢
    linear_combination r
  · have p : φ x + ψ * ad L B x = ad L B (ψ *ᵥ x) + ad L B x * ψ := w292311 u fun z y => by
      have r : ad L B (φ x *ᵥ y) + φ (ad L B x *ᵥ y) = ad L B x * φ y - φ y * ad L B x + (φ x * ad L B y - ad L B y * φ x) := by
        have := h x y
        rw [add_mulVec, w512220, map_add, (v _ (e x) y).1, w343292] at this
        linear_combination (norm := noncomm_ring) this + v385319 hI (e x) (e y) - v385319 hI (e y) (e x)
      have r1 := k (ad L B z *ᵥ x) y
      have r2 := k (ad L B y *ᵥ z) x
      rw [w891079, w343292] at r1 r2
      rw [add_mulVec, add_mulVec, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, k,
        w891079, ← trace_add, ← mul_add, r, w891079, w891079, w343292, w343292]
      simp only [mul_sub, mul_add, sub_mul, trace_sub, trace_add, ← mul_assoc, trace_mul_cycle (ad L B z) _ (ad L B x),
        trace_mul_cycle (ad L B z) _ (ad L B y)] at r1 r2 ⊢
      linear_combination -r1 - r2
    rw [add_mulVec, one_mulVec, w512220]
    linear_combination (norm := noncomm_ring) p + v385319 hI z (e x) - v385319 hI (v _ z x).2 z
end

theorem w115331 : w317263 := fun s A B _ _ P φ ok un I g hI ⟨g1, g2, w731638⟩ => by
  obtain ⟨b, hb⟩ := un.1.exists_left_inv
  have lie := Lie.map ok.lie φ
  have w915672 : P.ad φ (φ ∘ P.h) ^ 3 = P.ad φ (φ ∘ P.h) := by
    have := congrArg φ.mapMatrix ok.w779923.1
    rwa [map_pow, RingHom.mapMatrix_apply, w100215] at this
  have mp : ∀ x, (Ideal.Quotient.mk I).mapMatrix (P.ad φ x) = P.ad ((Ideal.Quotient.mk I).comp φ) (Ideal.Quotient.mk I ∘ x) :=
    fun x => w100215 _ _ x
  have w694113 := w176971 (B := B) s
  have w303567 : (Ideal.Quotient.mk I).mapMatrix (g * P.ad φ (φ ∘ P.h) - w454723 s B * g) = 0 := by
    rw [map_sub, map_mul, map_mul, mp, sub_eq_zero]
    exact w731638.trans (congrArg (· * _) (w526196 s _).symm)
  have w117276 := w955392 lie (φ ∘ P.h)
  change ∀ y, P.ad φ (P.ad φ _ *ᵥ y) = P.ad φ _ * P.ad φ y - P.ad φ y * P.ad φ _ at w117276
  unfold w452882
  generalize P.ad φ (φ ∘ P.h) = θ at w915672 w303567 w117276
  have de := w587337 (B := B) s
  generalize w454723 s B = η at w694113 w303567 de
  obtain ⟨g₀, a1, a2⟩ : ∃ g₀, g₀ * θ = η * g₀ ∧ (Ideal.Quotient.mk I).mapMatrix g₀ = (Ideal.Quotient.mk I).mapMatrix g := by
    refine ⟨(1 - η ^ 2) * g * (1 - θ ^ 2) + b • (η ^ 2 * g * θ ^ 2 + η * g * θ), ?_, ?_⟩
    · rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg₂ (· + b • ·) (by linear_combination (norm := noncomm_ring) w694113 * g * (1 - θ ^ 2) - (1 - η ^ 2) * g * w915672)
        (by linear_combination (norm := noncomm_ring) η ^ 2 * g * w915672 - w694113 * g * θ ^ 2)
    · obtain ⟨W, hW⟩ : ∃ W, W = g * θ - η * g := ⟨_, rfl⟩
      have e1 : η ^ 2 * g * θ ^ 2 + η * g * θ = η ^ 2 * g + η ^ 2 * g + (η ^ 2 * (η * W + W * θ) + η * W) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * w694113 * g
      have e2 : (1 - η ^ 2) * g * (1 - θ ^ 2) + η ^ 2 * g = g - (1 - η ^ 2) * (η * W + W * θ) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * w694113 * g
      rw [← hW] at w303567
      rw [e1, smul_add, ← two_smul B (η ^ 2 * g), smul_smul, hb, one_smul, ← add_assoc, e2, Algebra.smul_def]
      simp only [map_add, map_sub, map_mul, w303567, mul_zero, zero_mul, add_zero, sub_zero]
  obtain ⟨G, rfl⟩ := w936885 hI ((congrArg IsUnit a2).mpr g1)
  have a3 : θ * G⁻¹.1 = G⁻¹.1 * η := by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← a1, Units.inv_mul_cancel_left]
  obtain ⟨ψ, p1, p2, w042049⟩ := w611327 hI un.2 (LinearMap.mulLeft B G.1 ∘ₗ LinearMap.mulRight B G⁻¹.1 ∘ₗ w671122 _ ∘ₗ G⁻¹.1.mulVecLin)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mulVecLin_apply, ← w423593]
      rw [mulVec_mulVec, Units.inv_mul_cancel_left, ← mulVec_mulVec, w955392 lie]
      simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]) (fun x => by
      have := g2 (Ideal.Quotient.mk I ∘ (G⁻¹.1 *ᵥ x))
      rw [← mp, ← RingHom.mapMatrix_apply, ← a2, RingHom.mapMatrix_apply _ G.1, ← w101144, mulVec_mulVec, Units.mul_inv,
        one_mulVec, ← w600122] at this
      refine ((map_mul _ _ _).trans (congrArg _ (map_mul _ _ _))).trans ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) this).trans ?_))
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]) de fun x => by
      change G.1 * (P.ad φ (G⁻¹.1 *ᵥ η *ᵥ x) * _) = η * (G.1 * (P.ad φ _ * _)) - G.1 * (P.ad φ _ * _) * η
      rw [mulVec_mulVec, ← a3, ← mulVec_mulVec, w117276, ← mul_assoc η, ← a1]
      simp only [mul_sub, sub_mul, mul_assoc, a3]
      rfl
  refine ⟨(1 + ψ) * G.1, ⟨(w936885 hI (by rw [map_add, p1, add_zero, map_one]; exact isUnit_one)).mul G.isUnit, fun x => ?_,
    by rw [mul_assoc, a1, ← mul_assoc, add_mul, p2, ← mul_assoc, mul_add, one_mul, mul_one]⟩,
    v556037.1 (by rw [map_sub, map_mul, map_add, p1, add_zero, map_one, one_mul, a2, sub_self])⟩
  have := w042049 (G.1 *ᵥ x)
  change _ * (G.1 * (P.ad φ (G⁻¹.1 *ᵥ G.1 *ᵥ x) * _)) = _ at this
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_mulVec] at this
  rw [← mul_assoc (ad _ _ _), ← this]
  simp only [mul_assoc, Units.inv_mul, mul_one]

end w581521.w704916.P
