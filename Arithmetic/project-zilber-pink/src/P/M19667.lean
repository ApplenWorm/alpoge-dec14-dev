import P.M29677
import P.M92333

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Module w581521.L w581521.Top.U NumberField w581521.E.w344946

theorem w755547 : w552144 := by
  intro F _ _ _ D₀ ε s c id ε0 e2
  replace c := w327887.2 c
  obtain ⟨m, P, hm, h⟩ := w502884 c id
  obtain ⟨L', l⟩ := h.v056009
  obtain ⟨ω, hω⟩ := h.v407895
  obtain ⟨ι, hι⟩ := h.w042993 (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ w715738 D₀.L) => h.v749107 l hι p
  have gen : ∀ f x, P *ᵥ Top.U.w972854 F (ω f *ᵥ w277309 ι *ᵥ x) = ε *ᵥ (f • Top.U.w972854 F x) := fun f x => by
    rw [← w172034, ← w172034, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have w685942 : ∀ x w, P *ᵥ Top.U.w972854 F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ w277309 ι *ᵥ Pi.single i 1 := fun x w q => h.w115801 (by
    rw [show Top.U.w972854 F (∑ i, ω (w i) *ᵥ w277309 ι *ᵥ Pi.single i 1) = ∑ i, Top.U.w972854 F (ω (w i) *ᵥ w277309 ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [Top.U.w972854, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, w480835])
  have dq := fun x => w685942 x (P *ᵥ Top.U.w972854 F x) (by rw [mulVec_mulVec, h.v062926])
  have w653472 : ∀ x, P * w246276 F (ad L' ℚ (w277309 ι *ᵥ x)) = w246276 F (ad D₀.L ℚ x) * P := fun x => by
    rw [← w824640, l, ← w172034, mulVec_mulVec, hι, h.w382864, w824640]
  have w168457 : ∀ x, w277309 ι * ad D₀.L ℚ x = ad L' ℚ (w277309 ι *ᵥ x) * w277309 ι := fun x => h.w376731 (by
    rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w653472, Matrix.mul_assoc _ P, hι, ← w824640, w327887.1 c])
  have ker := (s.2 (LinearMap.ker (w277309 ι).mulVecLin) fun x y (e : w277309 ι *ᵥ y = 0) => show w277309 ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, w168457, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show w277309 ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        w757076, Matrix.mul_zero])
  have w899443 : ∀ (f : F) (A : w427199 m ℚ), P * w246276 F A = f • P → A ∈ v325187 L' ℚ := fun f A e => w327887.2 fun z => h.w376731 (by
    rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← w824640, Matrix.smul_mul, l, Matrix.mul_assoc, e, Matrix.mul_smul])
  have w138154 := fun f => w899443 f _ (hω f)
  have cn : ∀ ψ ∈ v325187 L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * w246276 F (ψ * w277309 ι) ∈ v325187 D₀.L F := w062211 fun x => by
      rw [Matrix.mul_assoc, ← w675402, Matrix.mul_assoc, w168457, ← Matrix.mul_assoc ψ, w327887.1 a, Matrix.mul_assoc, w675402,
        ← Matrix.mul_assoc, w653472, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ (w327887.1 b)
    rw [← Matrix.mul_assoc, h.v062926, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← w675402] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, w155052 (pt _ D₀.mem) (w138154 t) (w138154 _), w155052 (pt _ D₀.mem) a (w138154 _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.w376731 q, ← mulVec_mulVec]
  obtain ⟨P₀, q⟩ := h.int
  choose O hO using fun f : 𝓞 F => h.w042993 (f • P₀)
  replace hO (f : 𝓞 F) : P * w246276 F (w277309 (O f)) = (f : F) • P := by
    rw [hO, q, ← Matrix.mul_smul]; exact congrArg _ (Matrix.ext fun _ _ => map_mul (w974190 F) _ _)
  have w174531 {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℤ} (e : A.map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ)) : A = B :=
    Matrix.map_injective Int.cast_injective e
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, P, ι, D₀.n * m, fun i => O (P₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
    fun i => single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1, ⟨w801258 (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, w168457, fun y a => w066167 pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, fun a u => ?_⟩, ⟨w174531 (h.w376731 ?_), fun i a _ => ⟨trivial, fun b _ => ?_⟩⟩, h.v062926,
    (congrArg _ (w227965 ι).symm).trans hι, l, fun f => ⟨ω f, w327887.1 (w138154 f), hω f⟩, Matrix.ext fun i k => ?_, fun i k => ?_⟩
  · have : D₀.y₀ ∈ w398963 ((⊥ : w508236 m).comap (w277309 ι).mulVecLin) := w034229.2 ((show w343542 (w277309 ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (w934931 (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cn a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, w327887.1 (w138154 _), rfl⟩
  · obtain ⟨t, e⟩ := e2 _ (w327887.1 (w413334 (R := F) (w327887.2 u)))
    refine ⟨ω t, w327887.1 (w138154 t), h.w376731 (A := w277309 ι * a) (B := ω t * w277309 ι) ?_⟩
    rw [w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, e]
  · have e (p : Fin D₀.n × Fin m) : P * w246276 F ((Int.castRingHom ℚ).mapMatrix (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ))) =
        ε * single p.1 p.2 (P₀.map (w974190 F) p.1 p.2) := by
      rw [RingHom.mapMatrix_apply, v817012, v817012, w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      erw [hO, Matrix.smul_mul, hι]
      rw [Matrix.smul_mul, ← Matrix.mul_smul]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      simp only [Matrix.smul_apply, w246276, map_apply, single, of_apply]
      split_ifs <;> simp
    rw [v881710, w568596, Matrix.mul_one, ← RingHom.mapMatrix_apply, map_sum, w442127, Matrix.mul_sum]
    refine ((finProdFinEquiv.symm.sum_comp fun p => P * w246276 F ((Int.castRingHom ℚ).mapMatrix
      (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ)))).trans (Finset.sum_congr rfl fun p _ => e p)).trans ?_
    rw [← Matrix.mul_sum, Fintype.sum_prod_type]
    exact (congrArg _ (matrix_eq_sum_single _).symm).trans q.symm
  · rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ b) (w174531 (by rw [v817012, v817012, v620471]; exact w327887.1 (w899443 _ _ (hO _)) _))
  · have := h.v324100 l (Pi.single i 1) (Pi.single k 1)
    rw [w480835, w480835, ← vecMul_transpose P (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at this
    rw [← w323583 (algebraMap ℚ ℂ), Matrix.sum_apply]
    exact ((congrArg (algebraMap ℚ ℂ) this).trans (trace_eq_sum_embeddings ℂ)).trans
      (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun _ => rfl)
  · obtain ⟨b, e⟩ := w154373 (t := (w825663 D₀.L F *ᵥ P *ᵥ Top.U.w972854 F (Pi.single k 1)) i) fun b => by
      obtain ⟨u, hu⟩ := h.w069986 (Pi.single i b)
      rw [show w974190 F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
        by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
      exact ⟨u ⬝ᵥ (w825663 L' ℤ).col k, by rw [← h.v757872 l hu, mulVec_single_one]; simp [dotProduct, w684624, w825663]⟩
    rw [w480835, mulVec_mulVec, mulVec_single_one] at e
    exact (show _ = (b : F) from e) ▸ b.isIntegral_coe

theorem w741213 (hA : w810138.F.w781405) : w339430 := w033020 hA w755547
end w581521.w608183.w421579
