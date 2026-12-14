module
public import P.M60333

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open w351061 NumberField Height Real Module

def w805377 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) : v294081 K F where
  A := A.toSubring
  φ :=
    { toFun := fun y => φ ⟨y.1, y.2⟩
      map_one' := by first | exact map_one φ | (convert map_one φ using 2)
      map_mul' := fun y y' => by first | exact map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2)
      map_zero' := by first | exact map_zero φ | (convert map_zero φ using 2)
      map_add' := fun y y' => by first | exact map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2) }

theorem w760185 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) {y : K} (hy : y ∈ A) : (w805377 φ).val y = φ ⟨y, hy⟩ := by
  unfold v294081.val
  split_ifs with h
  · rfl
  · exact absurd hy h

theorem w303327 : w481073 := by
  intro hcover hbounds w465089 w725415 𝒟 err frame P m k N f hf w029106 ε hε
  classical
  obtain ⟨w511153⟩ := hcover P m k N f hf
  obtain ⟨n, R, u, G, hR, hu, w513829, hb⟩ := hbounds P m k N f w029106 w511153
  have hε' : 0 < ε / (m + 1) := by positivity
  obtain ⟨G', hG'⟩ := frame P (Fin n) u hu w513829 (ε / (m + 1)) hε'
  let t : Finset P.K := Finset.univ.image P.x ∪ Finset.univ.image f ∪ G ∪ G'
  let U : P.w743066 f :=
    { A := Algebra.adjoin ℚ (t : Set P.K)
      fg := ⟨t, rfl⟩
      w548865 := fun i => Algebra.subset_adjoin (by simp [t])
      w339672 := fun i => Algebra.subset_adjoin (by simp [t]) }
  refine ⟨U, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG' d hd
  refine ⟨C, (m + 2) * Real.log R, ?_⟩
  intro F _ _ hF φ
  let z : v294081 P.K F := w805377 φ
  have w107972 : ∀ (y : P.K) (hy : y ∈ U.A), z.val y = φ ⟨y, hy⟩ := fun y hy => w760185 φ hy
  have w338755 : ∀ y ∈ t, y ∈ z.A := fun y hy =>
    (Algebra.subset_adjoin (Finset.mem_coe.2 hy) : y ∈ Algebra.adjoin ℚ (t : Set P.K))
  have hG : ∀ g ∈ G, g ∈ z.A := fun g hg => w338755 g (by simp [t, hg])
  have w082133 : ∀ g ∈ G', g ∈ z.A := fun g hg => w338755 g (by simp [t, hg])
  have hQ : ∀ q : ℚ, (q : P.K) ∈ z.A := fun q => by
    first
      | exact (U.A.algebraMap_mem q : _)
      | simpa using U.A.algebraMap_mem q
      | exact (by simpa [w536991] using U.A.algebraMap_mem q : (q : P.K) ∈ U.A)
  obtain ⟨hy0, w276914, w769121, hg, w636813, w348315, hloc⟩ := hb F z hG
  have hfin := (w725415 P F (fun b => z.val (P.x b))).2.2 hg
  have w592256 := (w725415 P F (fun b => z.val (P.x b))).1
  have hx0 : (fun b => z.val (P.x b)) ≠ 0 := by
    intro h
    have h0 : z.val (P.x 0) = 0 := congrFun h 0
    have h1 : (⟨P.x 0, U.w548865 0⟩ : U.A) = 1 := Subtype.ext P.x_zero
    rw [w107972 _ (U.w548865 0), h1, map_one] at h0
    exact one_ne_zero h0
  have hsum := w465089 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i))
    (fun b => z.val (P.x b)) (fun a => z.val (P.w965591 (u a))) (fun a i => z.val (u a i))
    (w621167 P fun b => z.val (P.x b)) w636813 w348315 hR hy0 hx0 w276914 w769121 hfin hloc
  have hframe : ∀ l : Fin m, w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i))
      (w636813 l) (w348315 l) ≤ ε / (m + 1) * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|) :=
    fun l => hC F hF z w082133 hQ (w636813 l) (w348315 l)
  have hS : ∑ l : Fin m, w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i))
      (w636813 l) (w348315 l) ≤ m * (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
        err C (Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
          err C (Real.log |(discr F : ℝ)|)) := Finset.sum_le_sum fun l _ => hframe l
      _ = _ := by
        first
          | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
          | (simp; ring)
  have hH : 0 ≤ logHeight (fun i => z.val (P.x i)) := by
    first
      | exact logHeight_nonneg _
      | exact Real.log_nonneg (one_le_mulHeight _)
      | (unfold logHeight; positivity)
  have hm : (m : ℝ) * (ε / (m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have w701725 : (m : ℝ) * (ε / (m + 1)) * logHeight (fun i => z.val (P.x i)) ≤
      ε * logHeight (fun i => z.val (P.x i)) := mul_le_mul_of_nonneg_right hm hH
  have hD : (0 : ℝ) < d := by
    rw [← hF]
    first
      | exact_mod_cast Module.finrank_pos
      | exact_mod_cast FiniteDimensional.finrank_pos
  have w579870 : (d : ℝ) ≠ 0 := hD.ne'
  rw [hF] at w592256 hsum
  have w445233 : logHeight (fun i => φ ⟨f i, U.w339672 i⟩) = logHeight (fun i => z.val (f i)) := by
    congr 1; funext i; exact (w107972 _ _).symm
  have ex : logHeight (fun i => φ ⟨P.x i, U.w548865 i⟩) = logHeight (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (w107972 _ _).symm
  have w368920 : P.w372658 (fun i => φ ⟨P.x i, U.w548865 i⟩) = P.w372658 (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (w107972 _ _).symm
  show logHeight (fun i => φ ⟨f i, U.w339672 i⟩) / d ≤ m * P.w372658 (fun i => φ ⟨P.x i, U.w548865 i⟩) +
    (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.w548865 i⟩) / d) +
      (m * (err C (Real.log |(discr F : ℝ)|) / d) + (m + 2) * Real.log R)
  rw [w445233, ex, w368920, w592256, div_le_iff₀ hD]
  calc _ ≤ (m : ℝ) * (∑ᶠ (w) (_ : w621167 P (fun b => z.val (P.x b)) w), w370835 w) +
        (k + ε) * logHeight (fun i => z.val (P.x i)) + m * err C (Real.log |(discr F : ℝ)|) +
        (m + 2) * Real.log R * d := by linear_combination hsum + hS + w701725
    _ = _ := by
      first
        | (field_simp; ring)
        | field_simp
        | (rw [eq_comm]; field_simp; ring)

end w439130.V.w874488
