import P.M84566

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.S
open Matrix w581521 w581521.L Set
open NormedSpace (exp)
variable {n m : ℕ} {D : w194980 n} {L' : w148367 m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ}
  {R : Type} [Field R] [CharZero R]

structure v393366 (D : w194980 n) (L' : w148367 m) (α : Matrix (Fin m) (Fin n) ℚ) (β : Matrix (Fin n) (Fin m) ℚ) : Prop where
  inv : α * β = 1
  w277002 : v132881 D ℚ * β = β
  ker : ∀ x, α *ᵥ x = 0 ↔ v132881 D ℚ * ad D.L ℚ x = 0
  hom : ∀ x, α * ad D.L ℚ x = ad L' ℚ (α *ᵥ x) * α
theorem v604374 {M : Matrix (Fin m) (Fin n) R} (h : ∀ x, v132881 D R * ad D.L R x = 0 → M *ᵥ x = 0) : M * v132881 D R = M := w231635 fun v => by
  rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
  exact h _ (by rw [w599813, mulVec_sub, (w899749 (v674970 v)).1, sub_self, w611040, zero_mul])
theorem v179057 (D : w194980 n) : ∃ (m : ℕ) (L' : w148367 m), ∃ α β, v393366 D L' α β := by
  obtain ⟨m, L', α, β, a, b, c⟩ := w972899 (L := D.L) (LinearMap.ker (LinearMap.mulLeft ℚ (v132881 D ℚ) ∘ₗ w447472 D.L ℚ)) fun x y h => by
    change v132881 D ℚ * ad D.L ℚ _ = 0 at *
    rw [w343292, mul_sub, ← mul_assoc, ← mul_assoc, h, ← w504828, mul_assoc _ _ (ad _ _ y), h]; simp
  exact ⟨m, L', α, v132881 D ℚ * β, by rw [← Matrix.mul_assoc, v604374 fun x => (b x).2, a], by rw [← Matrix.mul_assoc, w607316], b, c⟩
namespace v393366
variable (A : v393366 D L' α β) {x y : w295602 n R}
include A
theorem w676887 (u : w295602 m R) : w246276 R α *ᵥ w246276 R β *ᵥ u = u := by rw [mulVec_mulVec, ← w675402, A.inv, w568596, one_mulVec]
theorem w429588 (u : w295602 m R) : w246276 R β *ᵥ u ∈ G D R 0 := by rw [← A.w277002, w675402, w362457, ← mulVec_mulVec]; exact v674970 _
theorem w331445 : w246276 R α *ᵥ x = 0 ↔ v132881 D R * ad D.L R x = 0 :=
  ⟨fun h => w577332 fun φ => by
    rw [← w362457, w222755, w194913, (A.ker _).1 (by rw [← w783970, h]; exact funext fun _ => φ.map_zero), Matrix.map_zero _ φ.map_zero],
  fun h => w967535 fun φ => by rw [w783970, A.ker, ← w194913, ← w222755, w362457, h, Matrix.map_zero _ φ.map_zero]⟩
theorem w195741 (x : w295602 n R) : w246276 R α * ad D.L R x = ad L' R (w246276 R α *ᵥ x) * w246276 R α :=
  w577332 fun φ => by rw [w222755, w565251, w194913, w194913, w783970, A.hom]
theorem w198630 (x y : w295602 n R) : w246276 R α *ᵥ ad D.L R x *ᵥ y = ad L' R (w246276 R α *ᵥ x) *ᵥ w246276 R α *ᵥ y := by
  rw [mulVec_mulVec, A.w195741, ← mulVec_mulVec]
theorem w551844 : w246276 R α * v132881 D R = w246276 R α := v604374 fun _ => A.w331445.2
theorem w661122 : w246276 R α *ᵥ v508012 R D.w = 0 := A.w331445.2 (w231635 fun v => by
  rw [w599813, (w899749 w579066).1, ← mulVec_mulVec, ← W, w306240.1 (v674970 v)]; simp)
theorem w708359 (hx : x ∈ G D R 0) : w246276 R α *ᵥ x = 0 ↔ ∀ y ∈ G D R 0, ad D.L R x *ᵥ y = 0 := by
  rw [A.w331445, w599813, (w899749 hx).1]
  exact ⟨fun h y m => by rw [← (w899749 m).1, mulVec_mulVec, h, zero_mulVec], fun h => w231635 fun v => by
    rw [← mulVec_mulVec, h _ (v674970 v), zero_mulVec]⟩
theorem w968029 (x y : w295602 n R) :
    (w246276 R α *ᵥ x) ⬝ᵥ w825663 L' R *ᵥ w246276 R α *ᵥ y = (v132881 D R * ad D.L R x * (v132881 D R * ad D.L R y)).trace := by
  have q : v132881 D R * ad D.L R y * w246276 R β * w246276 R α = v132881 D R * ad D.L R y := w231635 fun v => by
    have := congrArg (· *ᵥ y) (A.w331445.1 (show w246276 R α *ᵥ (v - w246276 R β *ᵥ w246276 R α *ᵥ v) = 0 by rw [mulVec_sub, A.w676887, sub_self]))
    simp only [← mulVec_mulVec, zero_mulVec] at this ⊢
    rw [w605519, mulVec_neg, neg_eq_zero, mulVec_sub, mulVec_sub, sub_eq_zero] at this
    exact this.symm
  rw [w891079, ← q, ← Matrix.mul_assoc, trace_mul_comm _ (w246276 R α)]
  refine congrArg _ (w231635 fun u => ?_)
  simp only [← Matrix.mul_assoc, A.w551844]
  simp only [← mulVec_mulVec, A.w198630]
  rw [mulVec_mulVec _ (w246276 R α), A.w551844, A.w198630, A.w676887]
end v393366

theorem w785633 {L : w148367 n} {δ : w427199 n R} (d : ∀ y z, δ *ᵥ ad L R y *ᵥ z = ad L R (δ *ᵥ y) *ᵥ z + ad L R y *ᵥ δ *ᵥ z) {x u : w295602 n R}
    (hx : (δ ^ 3) *ᵥ x = -(δ *ᵥ x)) (hu : (δ ^ 3) *ᵥ u = -(δ *ᵥ u))
    (h : (δ ^ 3) *ᵥ ad L R x *ᵥ δ *ᵥ u = -(δ *ᵥ ad L R x *ᵥ δ *ᵥ u)) :
    (1 + (2 : R) • δ ^ 2) *ᵥ ad L R ((1 + (2 : R) • δ ^ 2) *ᵥ x) *ᵥ u = ad L R x *ᵥ (1 + (2 : R) • δ ^ 2) *ᵥ u := by
  simp only [pow_three, ← mulVec_mulVec] at hx hu
  simp only [pow_three, pow_two, ← mulVec_mulVec, d, mulVec_add, add_mulVec, one_mulVec, smul_mulVec, mulVec_smul, w512220, w758509,
    hx, hu, mulVec_neg, w846479, neg_mulVec] at h ⊢
  linear_combination (norm := module) (4 / 3 : R) • h
theorem w122443 {L : w148367 n} (y : w295602 n R) : (w825663 L R * w178655 L y)ᵀ = w825663 L R * w178655 L y := by
  have := w003932 (L := L) y
  simp only [w178655, transpose_mul, transpose_add, transpose_one, two_smul, pow_two, w804354]
  linear_combination (norm := noncomm_ring) 2 * ((ad L R y)ᵀ * this - this * ad L R y)
variable {J J' J₀ d : w295602 n ℝ}
theorem w493417 (h : v229830 D J) {x : w295602 n ℝ} (hx : x ∈ G D ℝ 0) (z : v132881 D ℝ * ad D.L ℝ x ≠ 0) :
    (v132881 D ℝ * ad D.L ℝ x * (v132881 D ℝ * ad D.L ℝ (w178655 D.L J *ᵥ x))).trace < 0 := by
  obtain ⟨H, e⟩ : ∃ H : w427199 n ℝ, ∀ v, H *ᵥ v = v132881 D ℝ *ᵥ v - w731930 D ℝ (v132881 D ℝ *ᵥ v) • v508012 ℝ D.w :=
    ⟨(1 - vecMulVec (v508012 ℝ D.w) _) * v132881 D ℝ, fun v => by
      rw [← mulVec_mulVec, sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul, w731930, dotProduct_comm]⟩
  have h0 : ∀ v, H *ᵥ v ∈ G D ℝ 0 := fun v => e v ▸ sub_mem (v674970 v) ((G D ℝ 0).smul_mem _ w579066)
  have h1 : ∀ y ∈ G D ℝ 0, v132881 D ℝ * ad D.L ℝ y = ad D.L ℝ y * H ∧ H * (ad D.L ℝ y * H) = ad D.L ℝ y * H := fun y m =>
    ⟨w231635 fun v => by rw [w599813, (w899749 m).1, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_sub, mulVec_smul, w212288 m]; simp,
      w231635 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, e, (w899749 (w361513 m (h0 v))).1, w148651, zero_smul, sub_zero]⟩
  have mt : w178655 D.L J *ᵥ x ∈ G D ℝ 0 := by
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem hx ((G D ℝ 0).smul_mem _ (w361513 (j := 0) h.1 (w361513 (j := 0) h.1 hx)))
  have h2 : w178655 D.L J * (ad D.L ℝ (w178655 D.L J *ᵥ x) * H) = ad D.L ℝ x * w178655 D.L J * H := w231635 fun v => by
    simp only [← mulVec_mulVec]
    exact w785633 (v511422 J) (h.2.1 _ hx).1 (h.2.1 _ (h0 v)).1 (h.2.1 _ (w361513 hx (w361513 (j := 0) h.1 (h0 v)))).1
  refine LT.A.w749342 (Q := -(Hᵀ * (w825663 D.L ℝ * w178655 D.L J) * H) + (1 - H)ᵀ * (1 - H)) (PosDef.of_dotProduct_mulVec_pos ?_ fun v v0 => ?_) ?_ z
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_add, transpose_neg, transpose_mul, transpose_mul Hᵀ, w122443, transpose_mul]; simp [mul_assoc]
  · rw [star_trivial, add_mulVec, neg_mulVec, dotProduct_add, dotProduct_neg, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec _ (1 - H)ᵀ,
      dotProduct_mulVec v, dotProduct_mulVec v, vecMul_transpose, vecMul_transpose]
    by_cases c : H *ᵥ v = 0
    · rw [sub_mulVec, c]
      simpa using (dotProduct_self_star_pos_iff (v := v)).2 v0
    · have := (h.2.1 _ (h0 v)).2 c (e v ▸ w065835 (w851052 h) _)
      exact add_pos_of_pos_of_nonneg (neg_pos.2 this) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  · have a := congrArg transpose (h1 x hx).2
    have b := (h1 _ mt).2
    have c := w003932 (L := D.L) x
    rw [(h1 x hx).1, (h1 _ mt).1]
    simp only [transpose_mul, transpose_sub, transpose_one] at a ⊢
    linear_combination (norm := noncomm_ring) -(a * (w825663 D.L ℝ * w178655 D.L J * H + 1 - H)) - Hᵀ * c * w178655 D.L J * H -
      Hᵀ * w825663 D.L ℝ * h2 - (Hᵀ * w825663 D.L ℝ * w178655 D.L J + 1 - Hᵀ) * b
theorem v393366.w715738 (A : v393366 D L' α β) (h : v229830 D J) : w246276 ℝ α *ᵥ J ∈ w581521.w715738 L' := by
  refine ⟨w231635 fun u => ?_, PosDef.of_dotProduct_mulVec_pos (congrArg (-·) (w122443 _)) fun u u0 => ?_⟩
  · simpa only [pow_three, ← mulVec_mulVec, neg_mulVec, mulVec_neg, A.w198630, A.w676887] using congrArg (w246276 ℝ α *ᵥ ·) (h.2.1 _ (A.w429588 u)).1
  · have := w493417 h (A.w429588 u) fun z => u0 ((A.w676887 u).symm.trans (A.w331445.2 z))
    rw [← A.w968029] at this
    simpa only [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, w178655, pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec,
      mulVec_add (w246276 ℝ α), mulVec_smul (w246276 ℝ α), A.w198630, A.w676887] using this

def w704041 (D : w194980 n) (J χ : w295602 n ℝ) : Prop := ∀ v ∈ G D ℝ 1, v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v
theorem w754151 {a a' : w427199 n ℝ} (ha : w954675 D.L a) (e : a * a' = 1) (w : a *ᵥ v508012 ℝ D.w = v508012 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s)
    (h : v229830 D J) : v229830 D (a *ᵥ J) ∧ ∀ χ, w704041 D J χ → w704041 D (a *ᵥ J) χ := by
  have g : ∀ {b : w427199 n ℝ}, w954675 D.L b → b *ᵥ v508012 ℝ D.w = v508012 ℝ D.w → ∀ k, ∀ x ∈ G D ℝ k, b *ᵥ x ∈ G D ℝ k := fun hb w k x m => by
    rw [w306240, ← mulVec_smul, ← w306240.1 m, W, hb.w059037, w]
  have s : ∀ k, ∀ x ∈ G D ℝ k, ∃ y ∈ G D ℝ k, (x ≠ 0 → y ≠ 0) ∧ x = a *ᵥ y := fun k x m => by
    have : x = a *ᵥ a' *ᵥ x := by rw [mulVec_mulVec, e, one_mulVec]
    refine ⟨_, g (ha.v308409 e) ?_ k x m, fun x0 z => x0 (by rw [this, z, mulVec_zero]), this⟩
    conv_lhs => rw [← w, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec]
  have k : ∀ u v, (a *ᵥ u) ⬝ᵥ w825663 D.L ℝ *ᵥ a *ᵥ v = u ⬝ᵥ w825663 D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ha.w825663 e]
  have p : ∀ χ, w704041 D J χ → w704041 D (a *ᵥ J) χ := fun χ p v m v0 => by
    obtain ⟨y, my, w253539, rfl⟩ := s _ v m
    rw [← ha.w059037, ← ha.w059037, f _ (w361513 my (w361513 (j := 0) h.1 my))]
    exact p y my (w253539 v0)
  obtain ⟨h0, h1, ⟨χ, h2⟩, h3⟩ := h
  refine ⟨⟨g ha w 0 J h0, fun x m => ?_, ⟨χ, fun v m => ⟨?_, p χ (fun v m => (h2 v m).2) v m⟩⟩, fun s m => ?_⟩, p⟩
  · obtain ⟨y, my, w253539, rfl⟩ := s _ x m
    refine ⟨?_, fun x0 q => ?_⟩
    · simpa only [pow_three, ← mulVec_mulVec, mulVec_neg, ha.w059037] using congrArg (a *ᵥ ·) (h1 y my).1
    · have := (h1 y my).2 (w253539 x0) (by rw [← k, w, q])
      rw [← mulVec_mulVec, ← k] at this
      simpa only [pow_two, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, mulVec_add a, mulVec_smul a, ha.w059037] using this
  · obtain ⟨y, my, -, rfl⟩ := s _ v m
    simpa only [pow_two, ← mulVec_mulVec, smul_mulVec, mulVec_smul a, mulVec_neg, ha.w059037] using congrArg (a *ᵥ ·) (h2 y my).1
  · rw [← f s m, ← ha.w059037, h3 s m, mulVec_zero]
theorem w627236 {N : w427199 n ℝ} {v : w295602 n ℝ} (h : N *ᵥ v = 0) : exp N *ᵥ v = v := funext fun i => by
  have := LT.A.w812465 (φ := of fun i (_ : Fin 1) => v i) (M := 0) (N := N)
    ((Matrix.mul_zero _).trans (Matrix.ext fun i _ => (congrFun h i).symm))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact (congrFun (congrFun this i) 0).symm
abbrev w686899 (D : w194980 n) (J₀ : w295602 n ℝ) := connectedComponentIn {J | v229830 D J} J₀
def w528174 (D : w194980 n) (α : Matrix (Fin m) (Fin n) ℚ) (J₀ J : w295602 n ℝ) : Prop := (∀ χ, w704041 D J₀ χ → w704041 D J χ) ∧
  ∀ z ∈ G D ℝ 0, w246276 ℝ α *ᵥ z = 0 → z ⬝ᵥ w825663 D.L ℝ *ᵥ (J - J₀) = 0
theorem w686899.v451400 (h : J ∈ w686899 D J₀) : v229830 D J := connectedComponentIn_subset {J | v229830 D J} J₀ h
namespace v393366
variable (A : v393366 D L' α β)
include A
theorem v357690 (h : v229830 D J₀) : MapsTo (w246276 ℝ α).mulVec (w686899 D J₀) (w581521.v202846 L' (w246276 ℝ α *ᵥ J₀)) := fun _ m =>
  (isPreconnected_connectedComponentIn.image (w246276 ℝ α).mulVec
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := w581521.w715738 L')
    (mem_image_of_mem _ (mem_connectedComponentIn h)) (image_subset_iff.2 fun _ q => A.w715738 (w686899.v451400 q)) (mem_image_of_mem _ m)
theorem w069986 (h : v229830 D J₀) {y : w295602 m ℝ} (hy : y ∈ w581521.v202846 L' (w246276 ℝ α *ᵥ J₀)) : ∃ J ∈ w686899 D J₀, w246276 ℝ α *ᵥ J = y ∧ w528174 D α J₀ J := by
  obtain ⟨Z, -, -, rfl⟩ := (w764984 m L' _ (A.w715738 h)).2.2.2.2.2.1 y hy
  obtain ⟨Y, w279962, w590009, rfl⟩ : ∃ Y ∈ G D ℝ 0, w731930 D ℝ Y = 0 ∧ w246276 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.w429588 Z) ((G D ℝ 0).smul_mem _ w579066),
    by rw [w284523, w065835 (w851052 h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.w661122, A.w676887, smul_zero, sub_zero]⟩
  have p := fun t : ℝ => w754151 (a := exp (t • ad D.L ℝ Y)) (w758509 (L := D.L) t Y ▸ w206903 _) (w755093 _)
    (w627236 (by rw [smul_mulVec, w212288 w279962]; simp)) (fun s m => w627236 (by rw [smul_mulVec, w454538 (w851052 h) _ m, w590009]; simp)) h
  refine ⟨exp (ad D.L ℝ Y) *ᵥ J₀, (isPreconnected_range ((w986255 (ad D.L ℝ Y)).matrix_mulVec
    (continuous_const (y := J₀)))).subset_connectedComponentIn ⟨0, by simp⟩ (range_subset_iff.2 fun t => (p t).1) ⟨1, by simp⟩,
    by rw [mulVec_mulVec, LT.A.w812465 (A.w195741 Y), mulVec_mulVec], by simpa using (p 1).2, fun z z0 q => ?_⟩
  rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
  conv_lhs => rw [← w627236 (N := ad D.L ℝ Y) (v := z) (by rw [w605519, (A.w708359 z0).1 q Y w279962, neg_zero])]
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (w206903 Y).w825663 (w755093 _)]
theorem w684624 (h : v229830 D J) (d0 : d ∈ G D ℝ 0) (q : w246276 ℝ α *ᵥ d = 0) (a : v508012 ℝ D.w ⬝ᵥ w825663 D.L ℝ *ᵥ d = 0)
    (b : d ⬝ᵥ w825663 D.L ℝ *ᵥ d = 0) : d = 0 := by_contra fun z => by
  have := (h.2.1 d d0).2 z ((w198395 _ _).trans a)
  rw [← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w605519 J d, (A.w708359 d0).1 q J h.1] at this
  simp [b] at this
theorem w778835 (h : v229830 D J) (h' : v229830 D J') (q : w246276 ℝ α *ᵥ (J - J') = 0) : ad D.L ℝ (J - J') ^ 3 = -ad D.L ℝ (J - J') := by
  have z := (A.w708359 (sub_mem (S := Submodule ℝ _) h.1 h'.1)).1 q
  have c := congrArg (ad D.L ℝ) (z J h.1)
  have w020316 : ∀ s ∈ G D ℝ 2, ad D.L ℝ (J - J') *ᵥ s = 0 := fun s m => by rw [w550753, sub_mulVec, h.2.2.2 s m, h'.2.2.2 s m, sub_zero]
  refine w231635 fun v => ?_
  rw [← v989340 (D := D) v]
  simp only [mulVec_add, neg_mulVec, z _ (v674970 v), w020316 _ (w066881 v)]
  rw [pow_succ, ← mulVec_mulVec, ← mulVec_mulVec (w260135 D ℝ *ᵥ v), z _ (v674970 v), w020316 _ (w066881 v), ← pow_succ]
  rw [w343292, w611040, w550753] at c
  have a1 := congrArg (ad D.L ℝ J *ᵥ ·) (h.2.2.1.choose_spec _ (v881710 v)).1
  have a2 := (h.2.2.1.choose_spec _ (w361513 (j := 0) h'.1 (v881710 v))).1
  have a3 := congrArg (ad D.L ℝ J *ᵥ ·) (h'.2.2.1.choose_spec _ (v881710 v)).1
  have w560602 := congrArg (ad D.L ℝ J' *ᵥ ·) (h'.2.2.1.choose_spec _ (v881710 v)).1
  rw [w550753]
  generalize ad D.L ℝ J = X, ad D.L ℝ J' = Y at *
  rw [show (X - Y) ^ (2 + 1) = X * X ^ 2 - (X ^ 2 * Y + X ^ 2 * Y + X ^ 2 * Y) + (X * Y ^ 2 + X * Y ^ 2 + X * Y ^ 2) - Y * Y ^ 2 by
    linear_combination (norm := noncomm_ring) 2 * (X * c) + c * X - 2 * (c * Y) - Y * c]
  simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, smul_mulVec, mulVec_smul, mulVec_neg, mulVec_zero] at *
  linear_combination (norm := module) (4 : ℝ)⁻¹ • (a1 - (3 : ℝ) • a2 + (3 : ℝ) • a3 - w560602)
theorem w265582 (h : v229830 D J₀) (w513829 : J ∈ w686899 D J₀) : w528174 D α J₀ J := by
  obtain ⟨Q, e⟩ : ∃ Q : w427199 n ℝ, ∀ v x, v ⬝ᵥ Q *ᵥ x = (v132881 D ℝ *ᵥ v - w246276 ℝ β *ᵥ w246276 ℝ α *ᵥ v) ⬝ᵥ w825663 D.L ℝ *ᵥ x :=
    ⟨(v132881 D ℝ - w246276 ℝ β * w246276 ℝ α)ᵀ * w825663 D.L ℝ, fun v x => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, sub_mulVec, mulVec_mulVec]⟩
  obtain ⟨Λ, l⟩ := ((w246276 ℝ α).mulVecLin.prod (Q.mulVecLin.prod (1 - v132881 D ℝ).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x q => by
      obtain ⟨w087246, w105579, w358612⟩ : w246276 ℝ α *ᵥ x = 0 ∧ Q *ᵥ x = 0 ∧ (1 - v132881 D ℝ) *ᵥ x = 0 := 
        ⟨congrArg Prod.fst q, congrArg (·.2.1) q, congrArg (·.2.2) q⟩
      rw [sub_mulVec, one_mulVec, sub_eq_zero] at w358612
      exact A.w684624 h (w358612 ▸ v674970 x) w087246 (by simpa [w105579, A.w661122, w899749 w579066, -mulVec_mulVec] using (e (v508012 ℝ D.w) x).symm)
        (by simpa [w105579, w087246, ← w358612, -mulVec_mulVec] using (e x x).symm))
  let f := fun J => (1 + ad D.L ℝ (Λ (0, Q *ᵥ (J - J₀), 0)) ^ 2).det
  have k : ∀ J ∈ w686899 D J₀, f J ≠ 0 → f J = 1 ∧ w528174 D α J₀ J := fun J m z => by
    obtain ⟨J', m', q, p⟩ := A.w069986 h (A.v357690 h m)
    have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (w686899.v451400 m).1 (w686899.v451400 m').1
    have q' : w246276 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
    have e1 : Q *ᵥ (J' - J₀) = 0 := dotProduct_self_eq_zero.1 ((e _ _).trans (p.2 _ (sub_mem (v674970 _) (A.w429588 _))
      (by rw [mulVec_sub, A.w676887, mulVec_mulVec, A.w551844, sub_self])))
    have e2 : Λ (0, Q *ᵥ (J - J₀), 0) = J - J' := (congrArg Λ (Prod.ext q'.symm (Prod.ext
      (show _ = Q *ᵥ (J - J') by rw [← sub_add_sub_cancel J J' J₀, mulVec_add, e1, add_zero])
      (show 0 = (1 - v132881 D ℝ) *ᵥ (J - J') by rw [sub_mulVec, (w899749 d0).1, one_mulVec, sub_self])))).trans (LinearMap.congr_fun l _)
    simp only [f, e2] at z ⊢
    have w694113 : ad D.L ℝ (J - J') = 0 := ((isUnit_iff_isUnit_det _).2 z.isUnit).mul_left_eq_zero.1 (by
      linear_combination (norm := noncomm_ring) A.w778835 (w686899.v451400 m) (w686899.v451400 m') q')
    exact ⟨by simp [w694113], sub_eq_zero.1 (A.w684624 h d0 q' (by simp [w891079, w694113]) (by simp [w891079, w694113])) ▸ p⟩
  have c : Continuous f := (continuous_const.add (((w447472 D.L ℝ ∘ₗ Λ).continuous_of_finiteDimensional.comp (continuous_const.prodMk
    ((continuous_const.matrix_mulVec (continuous_id.sub continuous_const)).prodMk continuous_const))).pow 2)).matrix_det
  refine (k J w513829 fun z => ?_).2
  obtain ⟨J', m, q⟩ := isPreconnected_connectedComponentIn.intermediate_value w513829 (mem_connectedComponentIn h) c.continuousOn
    (show (2⁻¹ : ℝ) ∈ _ from ⟨by rw [z]; norm_num, by simp [f, Prod.mk_zero_zero, w611040]; norm_num⟩)
  have := (k J' m (by rw [q]; norm_num)).1
  norm_num [q] at this
theorem v754893 (h : v229830 D J₀) : BijOn (w246276 ℝ α).mulVec (w686899 D J₀) (w581521.v202846 L' (w246276 ℝ α *ᵥ J₀)) := by
  refine ⟨A.v357690 h, fun J m J' m' q => ?_, fun y hy => (A.w069986 h hy).imp fun _ a => ⟨a.1, a.2.1⟩⟩
  have d0 : J - J' ∈ G D ℝ 0 := sub_mem (S := Submodule ℝ _) (w686899.v451400 m).1 (w686899.v451400 m').1
  have q' : w246276 ℝ α *ᵥ (J - J') = 0 := by rw [mulVec_sub, q, sub_self]
  have k : ∀ z ∈ G D ℝ 0, w246276 ℝ α *ᵥ z = 0 → z ⬝ᵥ w825663 D.L ℝ *ᵥ (J - J') = 0 := fun z a b => by
    rw [← sub_sub_sub_cancel_right J J' J₀, mulVec_sub, dotProduct_sub, (A.w265582 h m).2 z a b, (A.w265582 h m').2 z a b, sub_zero]
  exact sub_eq_zero.1 (A.w684624 h d0 q' (k _ w579066 A.w661122) (k _ d0 q'))
theorem v301926 : α.rank = m :=
  le_antisymm (rank_le_height α) (by simpa [A.inv] using rank_mul_le_left α β)
end v393366
theorem w107538 : w951829 := fun _ D J₀ h =>
  let ⟨m, L', α, _, A⟩ := v179057 D
  ⟨⟨m, L', _, A.w715738 h⟩, α, A.v301926, A.hom, fun _ hx => A.w708359 (R := ℚ) hx, rfl, A.v754893 h, fun _ w513829 z z0 q =>
    (A.w265582 h w513829).2 _ (w498036 (Rat.castHom ℝ) z0) ((w358567 α z).trans (funext fun i => by simp [q]))⟩
end w175273.S
