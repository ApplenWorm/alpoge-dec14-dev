import P.M10476
import P.M15518
import P.M78420
import P.M76016

set_option autoImplicit false
noncomputable section
namespace w175273.C
open Matrix Complex
open w581521 (w148367 ad w825663 v337716 v089970)
open w581521.L (w954675 w003932 w084195 w804354 w108612 w801708 w325980 w758509 w611040 w656176 w619373 w787498)
variable {n : ℕ} {L : w148367 n} {J₀ J : Fin n → ℝ}

def w353116 (J : Fin n → ℝ) : Fin n → ℂ := fun i => -I * J i
def w603763 (μ : Fin n → ℂ) : Fin n → ℝ := fun i => -(μ i).im
theorem w250200 (J : Fin n → ℝ) : w603763 (w353116 J) = J := funext fun i => by simp [w603763, w353116]
theorem w207518 : Function.Injective (w353116 (n := n)) := Function.LeftInverse.injective w250200
theorem w062002 (J : Fin n → ℝ) : w353116 J = -I • v337716 J := rfl
theorem w748874 (a : Matrix (Fin n) (Fin n) ℝ) (J : Fin n → ℝ) : a.map ofReal *ᵥ w353116 J = w353116 (a *ᵥ J) := by
  rw [w062002, w062002, w801708, mulVec_smul]
theorem w230021 {R : Type} [Field R] [CharZero R] {k : ℕ} (hk : k ≠ 0) {x : Fin n → R} (h : x ∈ w779923 L 0 R k) : x = 0 :=
  (smul_eq_zero.1 ((w804298 L R k x).1 h)).resolve_left (Nat.cast_ne_zero.2 hk)

theorem w732577 : w175273.w715738 (w698385 L) = w353116 '' w581521.w715738 L := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨J, h, rfl⟩; exact w783471 L J h)
  rintro _ ⟨J, v, s, p, w573381, hs, rfl⟩
  obtain rfl := w230021 one_ne_zero w573381
  obtain rfl := w230021 two_ne_zero hs
  have q := fun x => p.2.1 x ((w804298 L ℝ 0 x).2 (by simp))
  refine ⟨J, ⟨Matrix.ext_of_mulVec_single fun i => ?_, PosDef.of_dotProduct_mulVec_pos (IsHermitian.neg ?_) fun x hx => ?_⟩, ?_⟩
  · rw [neg_mulVec]; exact (q _).1
  · show (w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))ᵀ = _
    rw [transpose_mul, w804354, transpose_add, transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add,
      smul_mul_assoc, mul_assoc, w003932, mul_neg, ← mul_assoc, w003932, neg_mul, neg_neg, mul_assoc, one_mul, mul_one,
      mul_smul_comm]
  · rw [neg_mulVec, dotProduct_neg, star_trivial]
    refine neg_pos.2 ((q x).2 hx ?_)
    rw [show v508012 ℝ (w698385 L).w = 0 from funext fun i => by simp [v508012, w698385], mulVec_zero, dotProduct_zero]
  · funext i; simp [w698385, ad, w353116]

theorem w062206 (h : J₀ ∈ w581521.w715738 L) : w175273.v202846 (w698385 L) (w353116 J₀) = w353116 '' w581521.v202846 L J₀ := by
  have c1 : Continuous (w353116 (n := n)) := continuous_pi fun i => by unfold w353116; fun_prop
  have c2 : Continuous (w603763 (n := n)) := continuous_pi fun i => by unfold w603763; fun_prop
  unfold w175273.v202846 w581521.v202846
  rw [w732577]
  refine Set.Subset.antisymm (fun μ m => ?_) ((isPreconnected_connectedComponentIn.image _ c1.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h, rfl⟩ (Set.image_mono (connectedComponentIn_subset _ _)))
  obtain ⟨J, -, rfl⟩ := connectedComponentIn_subset _ _ m
  refine ⟨J, (isPreconnected_connectedComponentIn.image _ c2.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (Set.mem_image_of_mem _ h), w250200 _⟩ ?_ ⟨_, m, w250200 _⟩, rfl⟩
  rintro _ ⟨μ, m, rfl⟩
  obtain ⟨J, j, rfl⟩ := connectedComponentIn_subset _ _ m
  rwa [w250200]

theorem w266337 (h : J₀ ∈ w581521.w715738 L) : w353116 J ∈ w175273.v202846 (w698385 L) (w353116 J₀) ↔ J ∈ w581521.v202846 L J₀ := by
  rw [w062206 h, w207518.mem_set_image]

theorem w293190 (h : J₀ ∈ w581521.w715738 L) {a : Matrix (Fin n) (Fin n) ℝ} : w175273.w323984 (w698385 L) (w353116 J₀) a ↔
    a.det ≠ 0 ∧ w954675 L a ∧ a.mulVec '' w581521.v202846 L J₀ = w581521.v202846 L J₀ := by
  unfold w175273.w323984
  rw [w062206 h, Set.image_image, ← w207518.image_injective.eq_iff (a := a.mulVec '' _), Set.image_image]
  simp only [w748874]
  exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, fun s hs => by rw [w230021 two_ne_zero hs, mulVec_zero], e.2.2⟩⟩

theorem w601206 (h : J₀ ∈ w581521.w715738 L) {γ : GL (Fin n) ℤ} :
    w175273.w323984 (w698385 L) (w353116 J₀) (γ.1.map (Int.cast : ℤ → ℝ)) ↔ w581521.w323984 L J₀ γ := by
  rw [w293190 h]
  refine ⟨fun e => ⟨fun x => ?_, e.2.2⟩, fun e => ⟨(isUnit_det_of_right_inverse (w619373 (R := ℝ) γ).1).ne_zero, w787498 e, e.2⟩⟩
  have a : ∀ x : Fin n → ℤ, ad L ℝ (fun i => x i) = (ad L ℤ x).map (Int.castRingHom ℝ) := fun x => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
  have b := e.2.1 fun i => x i
  rw [show γ.1.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ)) = fun i => ((γ.1 *ᵥ x) i : ℝ) from
    funext fun i => by simp [mulVec, dotProduct], a, a] at b
  refine Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
  simp only [Matrix.map_mul]
  exact b

theorem v357690 {a a' : Matrix (Fin n) (Fin n) ℝ} (m : w954675 L a) (e : a * a' = 1) (h : J ∈ w581521.v202846 L J₀) (h' : a *ᵥ J ∈ w581521.v202846 L J₀) :
    a.mulVec '' w581521.v202846 L J₀ ⊆ w581521.v202846 L J₀ := by
  refine subset_of_subset_of_eq ((isPreconnected_connectedComponentIn.image _
    a.mulVecLin.continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn ⟨_, h, rfl⟩ ?_)
    (connectedComponentIn_eq h').symm
  rintro _ ⟨y, p, rfl⟩
  exact m.w715738 e (connectedComponentIn_subset _ _ p)

theorem trans (h : J₀ ∈ w581521.w715738 L) (j : J ∈ w581521.v202846 L J₀) : ∃ a, w175273.w323984 (w698385 L) (w353116 J₀) a ∧ a *ᵥ J = J₀ := by
  obtain ⟨Y, -, ⟨u, m⟩, e⟩ := (w581521.L.w764984 _ L _ h).2.2.2.2.2.1 J j
  generalize NormedSpace.exp (ad L ℝ Y) = a at u m e
  have u' := (isUnit_iff_isUnit_det _).1 u
  have e1 := mul_nonsing_inv a u'
  have e2 := nonsing_inv_mul a u'
  have e' : a⁻¹ *ᵥ J = J₀ := by rw [e, mulVec_mulVec, e2, one_mulVec]
  have w271445 : J₀ ∈ w581521.v202846 L J₀ := mem_connectedComponentIn h
  refine ⟨a⁻¹, (w293190 h).2 ⟨(isUnit_det_of_right_inverse e2).ne_zero, w954675.v308409 m e1,
    (v357690 (w954675.v308409 m e1) e2 j (e' ▸ w271445)).antisymm fun y p => ⟨a *ᵥ y, v357690 m e1 w271445 (e ▸ j) ⟨y, p, rfl⟩, ?_⟩⟩, e'⟩
  rw [mulVec_mulVec, e2, one_mulVec]

variable (L J₀) in
def v869863 {d : ℕ} (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ w581521.v202846 L J₀ ∧ (ad L ℝ J).map ofReal * of B = I • of B ∧ (of B).rank = d

theorem frames (h : J₀ ∈ w581521.w715738 L) {d : ℕ} (hd : d = w581521.w293545 L J₀) (j : J ∈ w581521.v202846 L J₀) : ∃ B : Fin n → Fin d → ℂ, v869863 L J₀ J B ∧
    ∀ F : Fin n → Fin d → ℂ, v869863 L J₀ J F → ((of F)ᴴ * w825663 L ℂ * of F).det ≠ 0 ∧
      ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of F = of B * u := by
  subst hd
  obtain ⟨B₀, T, d, c, -, -, -, f⟩ := w581521.v568754.w405855 w581521.L.w764984 w581521.L.w926741 ⟨n, L, J₀, h⟩
  obtain ⟨f1, -, -, -, -, f2⟩ := f J j
  exact ⟨_, f1, fun F p => ⟨w174642.w942788.v376252 p, (f2 F p).2.imp fun u q => ⟨q.1, q.2.1⟩⟩⟩

theorem w006131 (J : Fin n → ℝ) : ad L ℂ (w353116 J) = -I • (ad L ℝ J).map ofReal := by rw [w062002, w758509, w108612]

theorem w648953 {d : Type} (A : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) d ℂ) : (-I • A) * F = F ↔ A * F = I • F := by
  rw [Matrix.smul_mul]
  refine ⟨fun e => ?_, fun e => by rw [e, smul_smul]; simp⟩
  conv_rhs => rw [← e, smul_smul]
  simp

theorem w865828 (h : J₀ ∈ w581521.w715738 L) : w175273.w293545 (w698385 L) (w353116 J₀) = w581521.w293545 L J₀ := by
  have k := (w084195 (R := ℂ) h).isUnit
  obtain ⟨B, b, -⟩ := frames h rfl (mem_connectedComponentIn h)
  have e : (ad L ℂ (w353116 J₀) + 1).rank = (1 - ad L ℂ (w353116 J₀)).rank := by
    rw [← rank_transpose, ← rank_mul_eq_left_of_isUnit_det _ _ k, ← rank_mul_eq_right_of_isUnit_det _ (1 - _) k,
      transpose_add, transpose_one, add_mul, w003932, mul_sub, mul_one, one_mul, neg_add_eq_sub]
  have r := (1 - ad L ℂ (w353116 J₀)).mulVecLin.finrank_range_add_finrank_ker
  have s : (1 - ad L ℂ (w353116 J₀)).mulVecLin.ker = (of B).mulVecLin.range := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hx' : ad L ℂ (w353116 J₀) * replicateCol Unit x = replicateCol Unit x := by
        rw [← replicateCol_mulVec]
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
        rw [← hx]
      rw [w006131, w648953] at hx'
      have := w174642.w942788.w051792 (D := w174642.w942788.w871141 (ad L ℝ J₀)) hx'
      rw [w174642.w942788.w561160 (B := B) b, ← replicateCol_mulVec, ← mulVec_mulVec] at this
      exact ⟨_, replicateCol_injective this⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul, w006131, (w648953 _ _).2 b.2.1,
        Matrix.one_mul, sub_self, zero_mulVec]
  rw [s, show Module.finrank ℂ (of B).mulVecLin.range = _ from b.2.2, Module.finrank_fin_fun] at r
  show n - (ad L ℂ (w353116 J₀) + 1).rank = _
  rw [e]
  change (1 - ad L ℂ (w353116 J₀)).rank + _ = n at r
  omega

theorem w670917 (h : J₀ ∈ w581521.w715738 L) (F : w196953 (w698385 L) (w353116 J₀)) :
    w175273.w012146 (w698385 L) (w353116 J₀) (w353116 J) (w825663 L ℂ * of F :) ↔ v869863 L J₀ J F := by
  have k := (w084195 (R := ℂ) h).isUnit
  refine and_congr (w266337 h) (and_congr ?_ ?_)
  · show (ad L ℂ (w353116 J))ᵀ * (w825663 L ℂ * of F) = -(w825663 L ℂ * of F) ↔ _
    rw [← Matrix.mul_assoc, w003932, Matrix.neg_mul, neg_inj, Matrix.mul_assoc, ← w648953, ← w006131]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rw [← nonsing_inv_mul_cancel_left _ (ad L ℂ (w353116 J) * of F) k, e, nonsing_inv_mul_cancel_left _ _ k]
  · show (w825663 L ℂ * of F).rank = _ ↔ _
    rw [rank_mul_eq_right_of_isUnit_det _ _ k]

theorem w136555 (h : J₀ ∈ w581521.w715738 L) {μ : Fin n → ℂ} {B : w196953 (w698385 L) (w353116 J₀)} (f : w175273.w012146 (w698385 L) (w353116 J₀) μ B) :
    ∃ (J : Fin n → ℝ) (F : w196953 (w698385 L) (w353116 J₀)), v869863 L J₀ J F ∧ μ = w353116 J ∧ B = (w825663 L ℂ * of F :) := by
  obtain ⟨J, -, rfl⟩ := (w062206 h).le f.1
  have e : B = (w825663 L ℂ * ((w825663 L ℂ)⁻¹ * of B) :) := (mul_nonsing_inv_cancel_left _ (of B) (w084195 (R := ℂ) h).isUnit).symm
  refine ⟨J, ((w825663 L ℂ)⁻¹ * of B :), (w670917 h _).1 ?_, rfl, e⟩
  rw [e] at f
  exact f

theorem w677642 (h : J₀ ∈ w581521.w715738 L) {a : Matrix (Fin n) (Fin n) ℝ} (m : w175273.w323984 (w698385 L) (w353116 J₀) a) {d : ℕ}
    {F : Fin n → Fin d → ℂ} (f : v869863 L J₀ J F) : ∃ (J' : Fin n → ℝ) (F' : Fin n → Fin d → ℂ), v869863 L J₀ J' F' ∧ a *ᵥ J' = J ∧
      of F = a.map ofReal * of F' ∧ (a.map ofReal)ᵀ * (w825663 L ℂ * of F) = w825663 L ℂ * of F' ∧
      (of F)ᴴ * w825663 L ℂ * of F = (of F')ᴴ * w825663 L ℂ * of F' := by
  obtain ⟨u, m, s⟩ := (w293190 h).1 m
  obtain ⟨J', j, rfl⟩ := s.ge f.1
  have e := mul_nonsing_inv a u.isUnit
  have mm : ∀ x y : Matrix (Fin n) (Fin n) ℝ, (x * y).map ofReal = x.map ofReal * y.map ofReal := fun x y =>
    Matrix.map_mul (f := ofRealHom)
  have e1 : a.map ofReal * a⁻¹.map ofReal = 1 := by rw [← mm, e, Matrix.map_one _ ofReal_zero ofReal_one]
  have e2 := mul_eq_one_comm.1 e1
  have k : (a.map ofReal)ᵀ * w825663 L ℂ * a.map ofReal = w825663 L ℂ := by rw [w325980, ← transpose_map, ← mm, ← mm, m.w825663 e]
  obtain ⟨F', hF⟩ : ∃ F' : Fin n → Fin d → ℂ, of F = a.map ofReal * of F' :=
    ⟨(a⁻¹.map ofReal * of F :), show _ = a.map ofReal * (a⁻¹.map ofReal * of F) by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]⟩
  obtain ⟨-, f2, w207706⟩ := f
  rw [hF] at f2 w207706
  refine ⟨J', F', ⟨j, ?_, ?_⟩, rfl, hF, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← mm, ← m J', mm, Matrix.mul_assoc, ← Matrix.mul_smul] at f2
    rw [← Matrix.one_mul (_ * of F'), ← e2, Matrix.mul_assoc, f2, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  · rwa [rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse e1)] at w207706
  · rw [hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k]
  · conv_rhs => rw [← k]
    rw [hF, conjTranspose_mul, show (a.map ofReal)ᴴ = (a.map ofReal)ᵀ from Matrix.ext fun i j => by simp]
    simp only [Matrix.mul_assoc]
end w175273.C
