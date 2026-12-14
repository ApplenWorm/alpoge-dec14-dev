import P.M94995
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w101355
open MvPolynomial IntermediateField E291425 Matrix w901613.w546555
open w901613.W (v182749 w413191 w880028 w037886 w051246 w910061 w096168)
noncomputable section
variable {κ K W : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] [Field K] [IsAlgClosed K] [CharZero K] [Field W]
  [IsAlgClosed W] [CharZero W] [Algebra κ K] [Algebra K W] [Algebra κ W] [IsScalarTower κ K W]
  {f g : v838904 κ 2} {b m m' e : ℕ} {ι ι' : Fin 3 → w704041 K 1} {q q' : w704041 K 2} {t : Fin 2 → W} {x x' : Fin 3 → W}

def w929671 (J : (Fin 2 → W) → Fin 3 → W) (H : w704041 κ 2) : Prop := ∀ s i, s i = 0 → aeval (J s) H = 0
set_option maxHeartbeats 800000 in
theorem v233583 (I : w763814) (B : w157879) (d2 : 2 ≤ f.d) (p : w682678 m ι q) (w : w353565 f b ι) (p' : w682678 m' ι' q') (l : ℕ) (e0 : 0 < e)
    (k : ∀ s : Fin 2 → W, (f.pow l).v987712 (v749107 ι s) = v749107 ι' (s ^ e)) (ht : AlgebraicIndependent K t) {u : Fin 2 → W}
    (hu : u ^ e = t) (θ : W →ₐ[κ] W) (bi : Function.Bijective θ)
    (d : v182749 θ (map (algebraMap K W) q) ∣ up W (f.pow l) (map (algebraMap K W) q))
    (hx : (f.pow l).v987712 (θ ∘ v749107 ι t) = v749107 ι t) : ∃ j : Fin 3 → w704041 W 1, (∀ s : Fin 2 → W, (f.pow l).v987712 (v749107 j s) = v749107 ι (s ^ e)) ∧
      v749107 j u = θ ∘ v749107 ι t ∧ ∀ H : w704041 κ 2, w929671 (W := W) (v749107 j) H ↔ w929671 (W := W) (v749107 ι) H := by
  obtain ⟨β, hβ⟩ : ∃ β, β = (θ : W →+* W).comp (algebraMap K W) := ⟨_, rfl⟩
  have w504903 : ∀ (ι : Fin 3 → w704041 K 1) (s : Fin 2 → W), v749107 (fun i => map β (ι i)) (θ ∘ s) = θ ∘ v749107 ι s := fun ι s =>
    funext fun i => (eval_map _ _ _).trans (hβ ▸ (eval₂_comp_left (θ : W →+* W) _ s _).symm)
  have sj : ∀ s : Fin 2 → W, ∃ s', θ ∘ s' = s := bi.2.comp_left
  have w857491 : ∀ s : Fin 2 → W, θ ∘ (s ^ e) = (θ ∘ s) ^ e := fun s => funext fun i => map_pow θ (s i) e
  have w779527 : ∀ (F : Fin 3 → w704041 W 1) (G : w704041 W 2) x, eval x (bind₁ F G) = eval (v749107 F x) G := fun F G x => aeval_bind₁ x F G
  have P0 := (B K m ι q p).2.2.2.1 W
  have w047994 : w682678 m' (fun i => map β (ι' i)) (map β q') := by
    have := (B K m' ι' q' p').2.2.2.1
    exact @this W _ _ β.toAlgebra
  have z : bind₁ (fun i => map β (ι' i)) (map (algebraMap K W) q) = 0 := MvPolynomial.funext fun s => by
    obtain ⟨s, rfl⟩ := sj s
    obtain ⟨r, rfl⟩ := v485831 e0 s
    obtain ⟨c, d⟩ := d
    rw [w779527, w504903, ← k, ← w806794, ← w051246, d, map_mul, w037886, on p, map_zero, map_zero, zero_mul]
  have as := w047994.prime.associated_of_dvd P0.prime (((B W _ _ _ w047994).1 _ (v489398 P0).1).1 z)
  obtain rfl : m' = m := (v489398 w047994).2.symm.trans ((le_antisymm (totalDegree_le_of_dvd_of_isDomain as.dvd P0.prime.ne_zero)
    (totalDegree_le_of_dvd_of_isDomain as.symm.dvd w047994.prime.ne_zero)).trans (v489398 P0).2)
  obtain ⟨M, M0, hM⟩ := (B W _ _ _ P0).2.2.1 _ ⟨⟨w047994.hom.1, P0.hom.2⟩, w047994.nz, P0.prime, z⟩
  simp only [w347319] at hM
  obtain ⟨n, ζ, w650935, hζ⟩ := v179701 d2 w l e0 k
  obtain ⟨π, μ, hμ⟩ := mono I B w ht M0 (z := θ ∘ Pi.mulSingle 0 ζ) (fun c => w650935 (by simpa using bi.1 c)) n fun s => by
    obtain ⟨s, rfl⟩ := sj s
    rw [← hM, ← hM, w504903, w806794, ← hζ 0, ← w806794, ← w504903]
    exact congrArg (fun y => (f.pow n).v987712 (v749107 _ y)) (funext fun i => (map_mul θ (Pi.mulSingle (M := fun _ => W) 0 ζ i) (s i)).symm)
  have k' : ∀ s : Fin 2 → W, (f.pow l).v987712 (v749107 (fun i => map β (ι i)) s) = v749107 ι (M *ᵥ s ^ e) := fun s => by
    obtain ⟨s, rfl⟩ := sj s
    rw [w504903, w806794, k, ← w504903, hM, w857491]
  rw [← w504903, k'] at hx
  obtain ⟨Δ, w024994, hΔ⟩ := inj (W := W) I B p
  have t0 : ∀ i, t i ≠ 0 := ht.ne_zero
  have u0 : ∀ i, u i ≠ 0 := fun i c => t0 i (by rw [← hu, Pi.pow_apply, c, zero_pow e0.ne'])
  obtain ⟨c, hc⟩ : ∃ c : W, M *ᵥ (θ ∘ t) ^ e = c • t := ⟨_ / t 0, funext (Fin.forall_fin_two.2
    ⟨(div_mul_cancel₀ _ (t0 0)).symm, by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, hΔ _ _ (mt (ht.eq_zero_of_aeval_eq_zero _) w024994) hx,
        mul_div_cancel_right₀ _ (t0 0)]⟩)⟩
  obtain ⟨i, hi⟩ := not_forall.1 fun c => t0 0 (congrFun (P0.nz t c) 0)
  have c1 : c ^ m' = 1 := mul_right_cancel₀ (b := v749107 ι t i) (fun c => hi ((congrFun (w347319 ι t) i).trans c))
    ((congrFun ((w199244 p.hom.1 c t).symm.trans (by rw [← hc, hx])) i).trans (one_mul _).symm)
  obtain ⟨a, ha⟩ : ∃ a : Fin 2 → W, ∀ i, a i * u (π.symm i) = θ (t i) := ⟨_, fun i => div_mul_cancel₀ _ (u0 _)⟩
  have a0 : ∀ i, a i ≠ 0 := fun i => left_ne_zero_of_mul ((ha i).trans_ne ((map_ne_zero θ).2 (t0 i)))
  have pj : ∀ s : Fin 2 → W, v749107 (fun i => bind₁ (fun k => C (a k) * X (π.symm k)) (map β (ι i))) s
      = v749107 (fun i => map β (ι i)) fun k => a k * s (π.symm k) := fun s => funext fun i =>
    (aeval_bind₁ s _ _).trans (by simp only [map_mul, aeval_X, aeval_C]; rfl)
  have w456816 : ∀ (y : Fin 3 → W) (H : w704041 κ 2), aeval (θ ∘ y) H = 0 ↔ aeval y H = 0 := fun y H =>
    (comp_aeval_apply y θ H).congr_left.symm.trans (map_eq_zero θ)
  refine ⟨_, fun s => ?_, (pj u).trans ((congrArg _ (funext ha)).trans (w504903 ι t)), fun H => ⟨fun h s i z => ?_, fun h s i z => ?_⟩⟩
  · rw [pj, k', ← one_smul W (v749107 ι (s ^ e)), ← c1, ← w199244 p.hom.1]
    refine congrArg _ (funext fun i => mul_right_cancel₀ (t0 i) ?_)
    have := congrFun hc i
    rw [hμ, Pi.pow_apply, Function.comp_apply, ← ha, π.symm_apply_apply, mul_pow, show u i ^ e = t i from congrFun hu i,
      Pi.smul_apply, smul_eq_mul] at this
    rw [hμ, Pi.pow_apply, π.symm_apply_apply, mul_pow, Pi.smul_apply, smul_eq_mul, Pi.pow_apply]
    linear_combination s i ^ e * this
  · have := h (fun k => θ (s (π k)) / a (π k)) (π.symm i) (by simp [z])
    rw [pj] at this
    simp only [π.apply_symm_apply, mul_div_cancel₀ _ (a0 _)] at this
    exact (w456816 _ H).1 ((congrArg (aeval · H) (w504903 ι s)).symm.trans this)
  · obtain ⟨s', e'⟩ := sj fun k => a k * s (π.symm k)
    rw [pj, ← e', w504903, w456816]
    exact h s' (π i) (by simpa [z] using congrFun e' (π i))

end
end w901613.w101355
