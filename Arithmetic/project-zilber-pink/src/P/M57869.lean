import P.M03116
import P.M27517
import P.M60563
import P.M35156

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w175273.w205455
open Matrix Complex w581521 w581521.L w175273.S w175273.w129794
open w810138 (w613553 v460876 w300491 w238469 w499241 w040329 v804937 w805591 w073643)
open w810138.w468798 (w074208 sym)
open w228282 (v602622 w601501 w819929 w907858 w781981 v708981 v918804 w340883 w833695 w982834 w772616 w599178 w694113)
section
variable {ι a b : Type} {R : Subalgebra ℂ (ι → ℂ)} {F : ι → Matrix a b ℂ}
theorem w382937 (h : w829812 R F) : w892880 R F := fun i j => h (entryLinearMap ℂ ℂ i j)
theorem w892880.w830936 [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (h : w892880 R F) : w829812 R F :=
  w829812.v361912 (E := b → ℂ) fun i => .v361912 fun j => .v376620 (h i j)
end
variable {n g r : ℕ} {D : w194980 n} {μ₀ μ s ξ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲) {F : w196953 D μ₀}
section
variable (R : Type) [Field R] [CharZero R] {R' : Type} [Field R'] [CharZero R']
def w723876 : w295602 n R →ₗ[R] v460876 (g + r) R := Fintype.linearCombination R fun i => w246276 R (e.ρ (Pi.single i 1))
variable {R}
theorem w860369 (x : w295602 n ℚ) : w723876 e ℚ x = e.ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [w723876, Fintype.linearCombination_apply, w108989]
theorem w917594 (f : R →+ R') (x : w295602 n R) : (w723876 e R x).map f = w723876 e R' (f ∘ x) := by
  ext; simp [w723876, Fintype.linearCombination_apply, Matrix.sum_apply, w246276, mul_comm (x _), ← Rat.smul_def, mul_comm (f _), map_rat_smul]
theorem w237066 (x : w295602 n ℚ) : w723876 e R (v508012 R x) = w246276 R (e.ρ x) := w860369 e x ▸ (w917594 e (Rat.castHom R).toAddMonoidHom x).symm
theorem w743961 (x y : w295602 n R) : w723876 e R (ad D.L R x *ᵥ y) = w723876 e R x * w723876 e R y - w723876 e R y * w723876 e R x := w357368 _ (fun i j => by
  rw [← w675402, ← w675402, ← show ∀ P Q : v460876 (g + r) ℚ, w246276 R (P - Q) = w246276 R P - w246276 R Q from map_sub (Rat.castHom R).mapMatrix,
    ← (e.w059037 _).2.2, ← w237066]
  exact congrArg (w723876 e R) (funext fun k => by simp [v508012, ad, Pi.single_apply])) x y
theorem w341922 (x y : w295602 n R) : w246276 R e.α *ᵥ ad D.L R x *ᵥ y = ad B.D.L R (w246276 R e.α *ᵥ x) *ᵥ w246276 R e.α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, show w246276 R e.α * ad D.L R x = ad B.D.L R (w246276 R e.α *ᵥ x) * w246276 R e.α from
    w577332 fun φ => by rw [w222755, w565251, S.w194913, S.w194913, w783970, (e.w059037 _).2.1]]
theorem inj {x : w295602 n R} (h : w723876 e R x = 0) (h' : w246276 R e.α *ᵥ x = 0) : x = 0 := w967535 fun φ => e.inj.2.1 _
  ((w860369 e _).symm.trans ((w917594 e φ.toAddMonoidHom x).symm.trans (by rw [h]; exact Matrix.map_zero _ φ.map_zero)))
  (by rw [← w783970, h']; exact funext fun _ => φ.map_zero)
theorem w836295 (x : w295602 n R) : w723876 e R (W D R *ᵥ x) = w723876 e R x * v602622 1 0 0 0 - v602622 1 0 0 0 * w723876 e R x := by
  rw [W, w743961, w237066, e.inj.2.2.1, show w246276 R (-w228282.v599993 g r) = -v602622 1 0 0 0 from (map_neg (Rat.castHom R).mapMatrix _).trans
    (congrArg _ ((e721402 (Rat.castHom R) _ _ _ _).trans (by simp))), neg_mul, mul_neg, neg_sub_neg]
theorem top {s : w295602 n R} (h : s ∈ G D R 2) (x : w295602 n R) : ad D.L R s *ᵥ x ∈ G D R 2 := by
  rw [← v989340 (D := D) x, mulVec_add, mulVec_add, w156768 h (v881710 x), w612142 h (w066881 x), add_zero, add_zero]
  exact w361513 h (v674970 x)
end
theorem w304552 (h : s ∈ G D ℂ 2) : w954675 D.L (1 + ad D.L ℂ s) ∧ (1 + ad D.L ℂ s) * (1 + ad D.L ℂ (-s)) = 1 := by
  have z : ∀ u ∈ G D ℂ 2, ad D.L ℂ u * ad D.L ℂ s = 0 := fun u m => w231635 fun v => by rw [← mulVec_mulVec, w612142 m (top h v), zero_mulVec]
  refine ⟨fun x => ?_, by rw [w846479, add_mul, mul_add, mul_add, mul_neg (ad D.L ℂ s), z s h]; simp⟩
  rw [add_mulVec, one_mulVec, w512220, add_mul (ad D.L ℂ x), mul_add (ad D.L ℂ (_ *ᵥ _)), z _ (top h x), w343292]
  noncomm_ring
theorem w171211 {a : w427199 n ℝ} (h : w323984 D μ₀ a) : w954675 D.L (v708981 a) ∧ v708981 a * v708981 a⁻¹ = 1 := by
  refine ⟨fun x => ?_, by rw [← w517237, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
  have k : ∀ u, v708981 a * ad D.L ℂ (v337716 u) = ad D.L ℂ (v708981 a *ᵥ v337716 u) * v708981 a := fun u => by
    rw [v708981, ← w801708, w108612, w108612]; exact (w517237 _ _).symm.trans ((congrArg v708981 (h.2.1 u)).trans (w517237 _ _))
  rw [show x = v337716 (re ∘ x) + I • v337716 (im ∘ x) from funext fun i => by simp [v337716, mul_comm I], mulVec_add, mulVec_smul, w512220, w512220,
    w758509, w758509, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, k, k]
theorem v099498 {a a' : w427199 n ℂ} (h : w954675 D.L a ∧ a * a' = 1) (f : w012146 D μ₀ μ F) (m : a' *ᵥ μ ∈ v202846 D μ₀) :
    w012146 D μ₀ (a' *ᵥ μ) (aᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose a ▸ isUnit_det_of_right_inverse h.2)).trans f.2.2⟩
  change _ * (aᵀ * of F) = -(aᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.1, mulVec_mulVec, h.2, one_mulVec, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem v749107 (m : μ ∈ v202846 D μ₀) : (e.σ μ).1 ∈ w982834 g r ∧ (e.σ μ).2 ∈ B.D.X ∧ v337716 (e.σ μ).2 = I • w246276 ℂ e.α *ᵥ μ ∧
    w228282.w779923 (e.σ μ).1 = (2 * I) • w723876 e ℂ μ := have := (e.pt μ _).1 ⟨m, rfl⟩; ⟨this.1.1, this.1.2, this.2⟩
variable (l : v804937) (M : w819929) (w882884 : w781981) (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D)
include w109143 h₀ in
theorem v569334 (f : w012146 D μ₀ μ F) {x} (h : (of F)ᵀ *ᵥ x = 0) : ∃ z, x = ad D.L ℂ μ *ᵥ z + z := by
  obtain ⟨a, s, ha, hs, q⟩ := ((w109143 n D μ₀ h₀).2.1 μ f.1).2.1
  have i : v708981 a * (1 + ad D.L ℂ s) * ((1 + ad D.L ℂ (-s)) * v708981 a⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (1 + _), (w304552 hs).2, one_mul, (w171211 ha).2]
  have k : (ad D.L ℂ μ + 1).rank = (ad D.L ℂ μ₀ + 1).rank := by
    rw [← rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse i), ← rank_mul_eq_right_of_isUnit_det _ (ad D.L ℂ μ₀ + 1)
      (isUnit_det_of_right_inverse i), add_mul, mul_add _ (ad D.L ℂ μ₀), (w171211 ha).1.mul (w304552 hs).1 μ₀, one_mul, mul_one, q]
    rfl
  have d := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have b := (ad D.L ℂ μ₀ + 1).rank_le_width
  obtain ⟨z, e⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.range (ad D.L ℂ μ + 1).mulVecLin) (S₂ := LinearMap.ker (of F)ᵀ.mulVecLin)
    (by
      rintro _ ⟨z, rfl⟩
      change (of F)ᵀ *ᵥ _ *ᵥ z = 0
      rw [mulVec_mulVec, Matrix.mul_add, show (of F)ᵀ * ad D.L ℂ μ = -(of F)ᵀ by
        rw [← transpose_neg, ← f.2.1, transpose_mul, transpose_transpose], Matrix.mul_one, neg_add_cancel, zero_mulVec]) (by
      rw [← Matrix.rank, rank_transpose, f.2.2, Module.finrank_fin_fun] at d
      rw [← Matrix.rank, k]
      have : w293545 D μ₀ = n - (ad D.L ℂ μ₀ + 1).rank := rfl
      omega)).ge h
  exact ⟨z, by rw [← e, mulVecLin_apply, add_mulVec, one_mulVec]⟩
include l M w882884
theorem w963695 {a} (ha : w323984 D μ₀ a) (m : μ ∈ v202846 D μ₀) : (w833695 (e.σ (v708981 a *ᵥ μ)).1).map im = (w833695 (e.σ μ).1).map im := by
  have k : ∀ μ ∈ v202846 D μ₀, w723876 e ℝ (ad D.L ℝ (im ∘ ((2 * I) • μ)) *ᵥ (re ∘ ((2 * I) • μ))) = v602622 0 0 0 ((4 : ℝ) • (w833695 (e.σ μ).1).map im) :=
    fun μ m => by
      rw [← w626879 l M w882884 (v749107 e m).1, (v749107 e m).2.2.2, ← map_smul, w743961]
      exact congrArg₂ (fun P Q => P * Q - Q * P) (w917594 e imAddGroupHom _).symm (w917594 e reAddGroupHom _).symm
  have z : w246276 ℝ e.α *ᵥ (im ∘ ((2 * I) • μ)) = 0 := funext fun i => by
    simpa [v337716, w246276, mulVec, dotProduct, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] using congrArg im (congrFun (v749107 e m).2.2.1 i).symm
  have c : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ ((2 * I) • v708981 a *ᵥ μ) = a *ᵥ (f ∘ ((2 * I) • μ)) := fun f => by
    rw [← mulVec_smul]
    generalize (2 * I) • μ = ν
    exact funext fun i => by simp [v708981, mulVec, dotProduct, ← real_smul]
  have k' := k _ (ha.2.2.2.le ⟨μ, m, rfl⟩)
  erw [c imLm, c reLm, ← w954675.w059037 ha.2.1, ha.2.2.1 _ (sub_eq_zero.1 (inj e ?_ ?_)), k μ m] at k'
  · have := congrArg w582664 k'
    rw [w666724, w666724] at this
    exact smul_right_injective _ (by norm_num) this.symm
  · erw [map_sub, map_smul, w836295, k μ m, v201174.2 (by rw [w666724])]
    simp
  · erw [mulVec_sub, mulVec_smul, w341922, w341922 e (im ∘ _), z]
    simp [w611040]
include w109143 h₀
theorem shift (m : μ ∈ v202846 D μ₀) (h : s ∈ G D ℂ 2) : let x := e.σ ((1 + ad D.L ℂ s) *ᵥ μ)
    x.2 = (e.σ μ).2 ∧ v918804 x.1 = v918804 (e.σ μ).1 ∧ w340883 x.1 = w340883 (e.σ μ).1 ∧ w833695 x.1 = w833695 (e.σ μ).1 + w582664 (w723876 e ℂ s) := by
  have d := ((w109143 n D μ₀ h₀).2.1 μ m).1
  refine ⟨funext fun i => ?_, w560734 l M w882884 (v749107 e m).1 (v749107 e (d s h)).1 ?_⟩
  · have k : ∀ s ∈ G D ℂ 2, ((e.σ ((1 + ad D.L ℂ s) *ᵥ μ)).2 i : ℂ) = (e.σ μ).2 i + I * (w246276 ℂ e.α *ᵥ ad D.L ℂ s *ᵥ μ) i := fun s h => by
      have := (v749107 e (d s h)).2.2.1
      conv_rhs at this => rw [add_mulVec, one_mulVec, mulVec_add, smul_add, ← (v749107 e m).2.2.1]
      exact congrFun this i
    have a := congrArg im (k _ ((G D ℂ 2).smul_mem I h))
    conv_rhs at a => rw [w758509, smul_mulVec, mulVec_smul]
    have b := congrArg re (k s h)
    simp only [Pi.smul_apply, smul_eq_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] at a b
    linarith
  · rw [← v201174.1 ((w836295 e s).symm.trans ((congrArg _ h).trans (map_smul _ _ _))), (v749107 e (d s h)).2.2.2, (v749107 e m).2.2.2, add_mulVec, one_mulVec,
      map_add, w743961, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
theorem v537254 (f : w012146 D μ₀ μ F) (x : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (c : ℂ) (h : (of F)ᵀ *ᵥ (c • μ₀ + ξ) = 0) :
    let H := w228282.w779923 (e.σ μ₀).1; let X := (2 * I) • w723876 e ℂ ξ; let y := (e.σ μ).2; let y₁ := (e.σ μ₀).2
    (H + I • 1) * X = 0 ∧ (w228282.w779923 (e.σ μ).1 - I • 1) * (c • (H + I • 1) + X) = 0 ∧
      (B.D.pm y * B.D.pm y₁ + (1 - B.D.pm y) * (1 - B.D.pm y₁)) *ᵥ w246276 ℂ e.α *ᵥ ξ = (c * I) • B.D.pm y *ᵥ v337716 y₁ := by
  intro H X y y₁
  obtain ⟨z, q⟩ := v569334 w109143 h₀ f h
  obtain ⟨a1, a2, a3, w560602⟩ := v749107 e f.1
  obtain ⟨w747348, w583709, w462446, w810668⟩ := v749107 e (mem_connectedComponentIn h₀)
  obtain ⟨c1, c2⟩ := w475049 (X := X) (w263994 w882884 w747348).1 (by
    rw [w810668, smul_mul_assoc, mul_smul_comm _ X, ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← w743961, x, map_neg, smul_neg, smul_neg,
      neg_smul])
  refine ⟨by rw [add_mul, c1, smul_one_mul, neg_smul, neg_add_cancel], w303567 (w263994 w882884 a1).1 (w263994 w882884 w747348).1 (w462961 l M w882884 a1 w747348) c2 ?_, ?_⟩
  · rw [← w456038 (w263994 w882884 a1).1 (w723876 e ℂ z), w810668, smul_comm, ← map_smul _ c, ← smul_add, ← map_add, q, map_add, w743961]
    congr 2
    rw [w560602, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  · have w : B.D.w046811 y₁ *ᵥ w246276 ℂ e.α *ᵥ ξ = -I • w246276 ℂ e.α *ᵥ ξ := by
      rw [w063846.w046811, w462446, w758509, smul_mulVec, ← w341922, x, mulVec_neg, smul_neg, neg_smul]
    have p : B.D.pm y₁ *ᵥ w246276 ℂ e.α *ᵥ ξ = w246276 ℂ e.α *ᵥ ξ := by
      rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w, mulVec_smul, w]
      match_scalars; simp; norm_num
    have p' : I • B.D.pm y *ᵥ w246276 ℂ e.α *ᵥ (c • μ₀ + ξ) = 0 := by
      rw [q, mulVec_add, w341922, ← mulVec_smul, smul_add, ← smul_mulVec, ← w758509, ← a3, mulVec_add, mulVec_mulVec _ (B.D.pm y)]
      erw [(w747705.w910285 a2).2.1]
      rw [smul_mulVec, mulVec_smul, neg_smul, neg_add_cancel]
    rw [smul_eq_zero_iff_right I_ne_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at p'
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm y₁), one_mulVec, p, sub_self, mulVec_zero, add_zero, w462446,
      mulVec_smul, smul_smul, mul_assoc, I_mul_I, mul_neg_one, neg_smul]
    exact eq_neg_of_add_eq_zero_right p'
theorem w425222 (ch : N.w722121) (w156992 : N.w781405) : let R := v343061 {z : w295602 n ℂ × w196953 D μ₀ | w012146 D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2
    w892880 R (fun z => (e.σ z.1).1) ∧ w829812 R fun z => B.D.co B.D.y₀ (e.σ z.1).2 := by
  intro R
  obtain ⟨w747348, w583709, -⟩ := v749107 e (mem_connectedComponentIn h₀)
  have b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (n := w293545 D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
  obtain ⟨A, hA⟩ := toLin'.surjective ((Submodule.subtype _).comp b.equivFun.symm.toLinearMap)
  have eA : ∀ c, A *ᵥ c = b.equivFun.symm c := LinearMap.congr_fun hA
  have a1 : ∀ c, ad D.L ℂ μ₀ *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => eq_neg_of_add_eq_zero_left (by
    rw [eA]; simpa only [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec] using (b.equivFun.symm c).2)
  have dt := fun y m => (((ch B.D).1 _ w583709).2 y m).2.2.1
  have u : ∀ z : w295602 n ℂ × w196953 D μ₀, w012146 D μ₀ z.1 z.2 → ((of z.2)ᵀ * A).det ≠ 0 := fun z f d => by
    obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 d
    obtain ⟨p1, p2, w042049⟩ := v537254 e l M w882884 w109143 h₀ f (a1 c) 0 (by rwa [zero_smul, zero_add, mulVec_mulVec])
    rw [zero_smul, zero_add] at p2
    rw [zero_mul, zero_smul] at w042049
    have := inj e ((smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1 ((w462961 l M w882884 (v749107 e f.1).1 w747348).mul_right_eq_zero.1
      (by rw [← sub_add_add_cancel (w228282.w779923 _) (w228282.w779923 _) (I • 1), add_mul, p2, p1, add_zero]))) (eq_zero_of_mulVec_eq_zero (dt _ (v749107 e f.1).2.1) w042049)
    exact ne (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ((eA c).symm.trans this)))
  have w371417 : w829812 R fun z => (of z.2)ᵀ := w892880.w830936 fun i j => w499083 (j, i)
  obtain ⟨η, v⟩ : ∃ η : w295602 n ℂ × w196953 D μ₀ → w295602 (w293545 D μ₀) ℂ, ∀ z, w012146 D μ₀ z.1 z.2 → ((of z.2)ᵀ * A) *ᵥ η z = (of z.2)ᵀ *ᵥ (-μ₀) :=
    ⟨fun z => ((of z.2)ᵀ * A)⁻¹ *ᵥ (of z.2)ᵀ *ᵥ (-μ₀), fun z f => by rw [mulVec_mulVec, mul_nonsing_inv _ (u z f).isUnit, one_mulVec]⟩
  have w736839 : w829812 R η := .solve ((w382937 w371417).mul (w382937 (.const A))).w830936 (w371417.w747341 (.const (-μ₀)) toLin'.toLinearMap) fun z f => ⟨u z f, v z f⟩
  have k := fun z (f : w012146 D μ₀ z.1 z.2) => v537254 e l M w882884 w109143 h₀ f (a1 (η z)) 1 (by
    rw [one_smul, mulVec_add, mulVec_mulVec, v z f, mulVec_neg, add_neg_cancel])
  let V := fun z => (w228282.w779923 (e.σ μ₀).1 + I • 1 + (2 * I) • w723876 e ℂ (A *ᵥ η z)) * w073643 (e.σ μ₀).1
  have w919233 : w892880 R V := (w382937 ((w829812.const _).add (w736839.v957874 ((2 * I) • w723876 e ℂ ∘ₗ A.mulVecLin)))).mul (w382937 (.const _))
  refine ⟨fun i j => w829812.solve (M := fun z => (V z).toRows₂ᵀ) (b := fun z => (V z).toRows₁ i) (η := fun z => (e.σ z.1).1 i)
    (w892880.w830936 fun p q => w919233 (.inr q) p) (.v361912 fun p => .v376620 (w919233 (.inl i) p)) (fun z f => ?_) (LinearMap.proj j),
    w350962 ch w156992 w583709 (mem_connectedComponentIn B.D.mem) (fun z f => (v749107 e f.1).2.1)
      (.solve (.const 1) (w736839.v957874 ((w246276 ℂ e.α).mulVecLin ∘ₗ A.mulVecLin)) fun z f => ⟨by simp, ?_⟩)⟩
  · exact row w882884 (v749107 e f.1).1 w747348 (k z f).1 (by simpa only [one_smul] using (k z f).2.1) i
  · have := (k z f).2.2
    rw [one_mul] at this
    rw [one_mulVec, w063846.co, ← mulVec_smul, ← this, mulVec_mulVec, nonsing_inv_mul _ (dt _ (v749107 e f.1).2.1).isUnit, one_mulVec]
    rfl
end w175273.w205455
