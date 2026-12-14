import P.M24506

set_option autoImplicit false
noncomputable section
namespace w174642.B
open Matrix Complex v805736 Finset
open w810138 (w300491 v460876 w467740 Lie w613553 v089970 den w408147 v232593 w499241 w040329 toR v886128 w668408 w457948 w398963 v034485 w238469 v804937 v972529 w556393 w129794 w814766 w496948 v460018)
open w581521 (w148367 ad w825663 w715738 v202846 w293545 w196953 w012146 w323984 v724242)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : w148367 n} {J₀ : Fin n → ℝ}

section
variable {R : Type} [CommRing R]

theorem w307637 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ u v, u ⬝ᵥ A *ᵥ v = u ⬝ᵥ B *ᵥ v) : A = B := by
  ext i j
  simpa using h (Pi.single i 1) (Pi.single j 1)

theorem w059037 {κ : Type} [Fintype κ] [DecidableEq κ] (M : Fin n → Matrix κ κ R)
    (h : ∀ i j, M i * M j - M j * M i = ∑ k, (L.c i k j : R) • M k) (x y : Fin n → R) :
    ∑ k, (ad L R x *ᵥ y) k • M k = (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i := by
  have e : (∑ i, x i • M i) * (∑ j, y j • M j) - (∑ j, y j • M j) * ∑ i, x i • M i =
      ∑ i, ∑ j, (x i * y j) • (M i * M j - M j * M i) := by
    simp only [sum_mul_sum, smul_sub, sum_sub_distrib, smul_mul_smul_comm]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (y j)]
  rw [e]
  simp only [h, smul_sum, smul_smul, mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul,
    sum_mul, sum_smul]
  refine ((sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)).trans sum_comm).trans ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_right_comm]

variable (L R) in
def w447472 : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R := Fintype.linearCombination R fun i => (L.c i).map (Int.cast : ℤ → R)
theorem w945512 (x : Fin n → R) : ad L R x = w447472 L R x := rfl

theorem w343292 (x y : Fin n → R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x :=
  w059037 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y

theorem w605519 (x y : Fin n → R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := funext fun k => by
  simp only [mulVec, dotProduct, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, sum_mul, Pi.neg_apply,
    ← sum_neg_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring

theorem w891079 (x y : Fin n → R) : x ⬝ᵥ w825663 L R *ᵥ y = (ad L R x * ad L R y).trace := by
  have e : ∀ i j, w825663 L R i j = ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace := fun i j => by
    simp [w825663, trace, mul_apply]
  rw [ad, ad, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul]
  simp only [mulVec, dotProduct, mul_sum, e, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem w804354 : (w825663 L R)ᵀ = w825663 L R := Matrix.ext fun i j => congrArg Int.cast (trace_mul_comm _ _)

theorem w650301 (x : Fin n → R) : (ad L R x)ᵀ * w825663 L R + w825663 L R * ad L R x = 0 := w307637 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079,
    w343292, w343292, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, trace_mul_comm (ad L R x),
    mul_assoc, mul_assoc]
  ring

variable (R) in
abbrev w656176 (γ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) R := γ.1.map (Int.cast : ℤ → R)
theorem w283727 (γ δ : GL (Fin n) ℤ) : w656176 R (γ * δ) = w656176 R γ * w656176 R δ := Matrix.map_mul (f := Int.castRingHom R)
theorem w533388 : w656176 R (1 : GL (Fin n) ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem w619373 (γ : GL (Fin n) ℤ) : w656176 R γ * w656176 R γ⁻¹ = 1 ∧ w656176 R γ⁻¹ * w656176 R γ = 1 :=
  ⟨by rw [← w283727, mul_inv_cancel, w533388], by rw [← w283727, inv_mul_cancel, w533388]⟩

theorem w787498 {γ : GL (Fin n) ℤ} (h : w323984 L J₀ γ) (x : Fin n → R) :
    w656176 R γ * ad L R x = ad L R (w656176 R γ *ᵥ x) * w656176 R γ := by
  have mp : ∀ y : Fin n → ℤ, (ad L ℤ y).map (Int.cast : ℤ → R) = ad L R fun i => y i := fun y => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
  have e : ∀ i, w656176 R γ * w447472 L R (Pi.single i 1) = w447472 L R (w656176 R γ *ᵥ Pi.single i 1) * w656176 R γ := fun i => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.1 (Pi.single i 1))
    rw [map_mul, map_mul] at this
    refine (congrArg _ ((congrArg _ (funext fun k => ?_)).trans (mp _).symm)).trans
      (this.trans (congrArg (· * w656176 R γ) ((mp _).trans (congrArg _ (funext fun k => ?_)))))
    · simp [Pi.single_apply]
    · simp
  rw [w945512, w945512, pi_eq_sum_univ' x]
  simp only [map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]

theorem w490301 {γ : GL (Fin n) ℤ} (h : w323984 L J₀ γ) (x : Fin n → R) :
    ad L R (w656176 R γ *ᵥ x) = w656176 R γ * ad L R x * w656176 R γ⁻¹ := by rw [w787498 h, mul_assoc, (w619373 γ).1, mul_one]

theorem w924887 {γ : GL (Fin n) ℤ} (h : w323984 L J₀ γ) : (w656176 R γ)ᵀ * w825663 L R * w656176 R γ = w825663 L R := w307637 fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, w891079, w891079, w490301 h u, mul_assoc,
    w490301 h v, ← mul_assoc (w656176 R γ⁻¹), ← mul_assoc (w656176 R γ⁻¹), (w619373 γ).2, one_mul, ← mul_assoc, trace_mul_comm,
    ← mul_assoc, ← mul_assoc, (w619373 γ).2, one_mul]
end

variable {R : Type} [Field R] [CharZero R]

theorem w084195 (h : J₀ ∈ w715738 L) : (w825663 L R).det ≠ 0 := by
  have e : ∀ (S : Type) [CommRing S], (w825663 L S).det = ((w825663 L ℤ).det : ℤ) := fun S _ => (Int.cast_det (w825663 L ℤ)).symm
  have := h.2.det_pos.ne'
  rw [det_neg, det_mul, e] at this
  rw [e]
  exact Int.cast_ne_zero.2 (Int.cast_ne_zero.1 (left_ne_zero_of_mul (right_ne_zero_of_mul this)))

theorem w128633 (h : J₀ ∈ w715738 L) {x : Fin n → R} (e : ad L R x = 0) : x = 0 :=
  eq_zero_of_mulVec_eq_zero (w084195 h) (funext fun i => by
    have := w891079 (L := L) (Pi.single i 1) x
    rwa [e, mul_zero, trace_zero, single_dotProduct, one_mul] at this)

variable (c : v748001 L J₀ g m)

variable (R) in
def w258383 : (Fin n → R) →ₗ[R] v460876 g R := Fintype.linearCombination R fun i => (c.ρ i).map (Rat.cast : ℚ → R)
variable (R) in
def w982633 : (Fin m → R) →ₗ[R] v460876 g R := Fintype.linearCombination R fun i => (c.z i).map (Rat.cast : ℚ → R)
omit [CharZero R] in
theorem w698773 (x : Fin n → R) : w258383 R c x = ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R) := rfl
omit [CharZero R] in
theorem w232181 (x : Fin m → R) : w982633 R c x = ∑ i, x i • (c.z i).map (Rat.cast : ℚ → R) := rfl
theorem w290572 (x : Fin n → ℝ) : c.v463679 x = (2 : ℝ) • w258383 ℝ c x + w982633 ℝ c c.t := rfl

theorem w884941 : Function.Injective (w258383 R c) := by
  have a : LinearIndependent ℚ fun i (p : w613553 g × w613553 g) => c.ρ i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x h =>
    Fintype.linearIndependent_iff.1 c.ind x (Matrix.ext fun p q => by simpa [Matrix.sum_apply] using congrFun h (p, q))
  refine (injective_iff_map_eq_zero _).2 fun x h => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [w258383, Fintype.linearCombination_apply, Matrix.sum_apply] using congrFun (congrFun h p.1) p.2

theorem w566162 (x y : Fin n → R) : w258383 R c (ad L R x *ᵥ y) = w258383 R c x * w258383 R c y - w258383 R c y * w258383 R c x :=
  w059037 _ (fun i j => by
    have := congrArg (Rat.castHom R).mapMatrix (c.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (sum_congr rfl fun k _ => Matrix.ext fun p q => by simp)) x y

theorem w384556 (w : Fin m → R) (x : Fin n → R) : Commute (w982633 R c w) (w258383 R c x) := by
  rw [w232181, w698773]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.w481399 k).1 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _
theorem w689435 (w w' : Fin m → R) : Commute (w982633 R c w) (w982633 R c w') := by
  rw [w232181, w232181]
  exact Commute.sum_left _ _ _ fun k _ => (Commute.sum_right _ _ _ fun i _ =>
    (Commute.map ((c.w481399 k).2 i) (Rat.castHom R).mapMatrix).smul_right _).smul_left _

theorem w139012 (x y : Fin n → R) (w w' : Fin m → R) : (w258383 R c x + w982633 R c w) * (w258383 R c y + w982633 R c w') -
    (w258383 R c y + w982633 R c w') * (w258383 R c x + w982633 R c w) = w258383 R c (ad L R x *ᵥ y) := by
  simp only [w566162, add_mul, mul_add, (w384556 c w y).eq, (w384556 c w' x).eq, (w689435 c w w').eq]
  abel

theorem w845838 (h : J₀ ∈ w715738 L) {x y : Fin n → R} {A B : v460876 g R} (a : ∀ u, Commute A (w258383 R c u))
    (b : ∀ u, Commute B (w258383 R c u)) (e : w258383 R c x + A = w258383 R c y + B) : x = y := by
  refine sub_eq_zero.1 (w128633 h (w307637 fun u v => congrArg _ (w884941 c ?_)))
  rw [w566162, zero_mulVec, map_zero, map_sub, show w258383 R c x - w258383 R c y = B - A from sub_eq_sub_iff_add_eq_add.2
    (e.trans (add_comm _ _)), ((b v).sub_left (a v)).eq, sub_self]

theorem w030402 (x : Fin n → ℚ) : toR (w258383 ℚ c x) = w258383 ℝ c fun i => x i := by
  ext p q; simp [toR, w258383, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w922917 (x : Fin m → ℚ) : toR (w982633 ℚ c x) = w982633 ℝ c fun i => x i := by
  ext p q; simp [toR, w982633, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w083930 (A B : v460876 g ℚ) : toR (A + B) = toR A + toR B := Matrix.map_add _ Rat.cast_add _ _

theorem w512826 (A : v460876 g ℚ) : A ∈ c.v674267 ↔ ∃ x w, A = w258383 ℚ c x + w982633 ℚ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · let H : Lie g := { (w258383 ℚ c).range ⊔ (w982633 ℚ c).range with
      lie_mem' := fun {A B} a b => by
        obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 a
        obtain ⟨_, ⟨y, rfl⟩, _, ⟨w', rfl⟩, rfl⟩ := Submodule.mem_sup.1 b
        exact Submodule.mem_sup_left ⟨_, (w139012 c x y w w').symm⟩ }
    have : c.v674267 ≤ H := LieSubalgebra.lieSpan_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Submodule.mem_sup_left ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩
      · exact Submodule.mem_sup_right ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [w698773, w232181]
    exact add_mem (sum_mem fun i _ => c.v674267.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩)))
      (sum_mem fun i _ => c.v674267.smul_mem _ (LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩)))

theorem w990276 (Y : v460876 g ℝ) : Y ∈ w398963 c.v674267 ↔ ∃ x w, Y = w258383 ℝ c x + w982633 ℝ c w := by
  refine ⟨fun h => ?_, ?_⟩
  · have : w398963 c.v674267 ≤ (w258383 ℝ c).range ⊔ (w982633 ℝ c).range := Submodule.span_le.2 (by
      rintro _ ⟨A, a, rfl⟩
      obtain ⟨x, w, rfl⟩ := (w512826 c A).1 a
      exact Submodule.mem_sup.2 ⟨_, ⟨_, (w030402 c x).symm⟩, _, ⟨_, (w922917 c w).symm⟩, (w083930 _ _).symm⟩)
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (this h)
    exact ⟨x, w, rfl⟩
  · rintro ⟨x, w, rfl⟩
    rw [w698773, w232181]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, LieSubalgebra.subset_lieSpan (Or.inl ⟨i, rfl⟩), rfl⟩)) (sum_mem fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, LieSubalgebra.subset_lieSpan (Or.inr ⟨i, rfl⟩), rfl⟩))

theorem w637632 (x : Fin n → ℝ) : c.v463679 x ∈ w398963 c.v674267 := (w990276 c _).2 ⟨(2 : ℝ) • x, c.t, by rw [map_smul]; rfl⟩
theorem w785766 : Function.Injective c.v463679 := fun x y h =>
  w884941 c (smul_right_injective _ two_ne_zero (add_right_cancel h))
theorem w436422 (x y : Fin n → ℝ) (w : Fin m → ℝ) : c.v463679 x * (w258383 ℝ c y + w982633 ℝ c w) - (w258383 ℝ c y + w982633 ℝ c w) * c.v463679 x =
    (2 : ℝ) • w258383 ℝ c (ad L ℝ x *ᵥ y) := by
  rw [w290572, ← map_smul, w139012, w945512, map_smul, smul_mulVec, map_smul, w945512]
theorem w573169 (x y : Fin n → ℝ) : c.v463679 x * w258383 ℝ c y - w258383 ℝ c y * c.v463679 x = (2 : ℝ) • w258383 ℝ c (ad L ℝ x *ᵥ y) := by
  simpa using w436422 c x y 0

theorem w771417 (w285968 : w129794) : w810138.w522554 c.v674267 := fun A h => by
  obtain ⟨𝔰, h1, -⟩ := (w285968 g).2.1
  exact (h1 A).1 ((LieSubalgebra.lieSpan_le (K := 𝔰)).2 (by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [(h1 _).2 (c.w886904 i), (h1 _).2 (c.w680848 i)]) h)

theorem w481098 (l1 : v804937) : c.w878349 c.τ₀ J₀ :=
  ⟨⟨c.mem, _, w637632 c J₀, c.w040329⟩, ((((l1 g).1 _ c.mem).2.2.2.2 _).1 c.w040329).symm⟩
theorem w740267 (l1 : v804937) {τ : w300491 g} {x : Fin n → ℝ} (h : τ ∈ w499241 g) (e : w040329 τ = c.v463679 x) : c.w878349 τ x :=
  ⟨⟨h, _, w637632 c x, (((l1 g).1 _ h).2.2.2.2 _).2 e.symm⟩, e⟩
variable {c}
theorem v620471 (w285968 : w129794) {τ : w300491 g} {x : Fin n → ℝ} (h : c.w878349 τ x) : w668408 c.v674267 τ := ⟨h.1.1, w771417 c w285968, h.2 ▸ w637632 c x⟩

theorem w834791 (l1 : v804937) {τ : w300491 g} {x : Fin n → ℝ} (h : c.w878349 τ x) :
    w398963 c.v674267 ⊓ v034485 τ = (ad L ℝ x).mulVecLin.range.map (w258383 ℝ c) := by
  have s := ((l1 g).1 τ h.1.1).1
  have w464246 : ∀ A, A ∈ v034485 τ ↔ w040329 τ * A + A * w040329 τ = 0 := fun A => Iff.rfl
  rw [h.2] at s w464246
  refine Submodule.ext fun A => ⟨fun ⟨a, b⟩ => ?_, ?_⟩
  · obtain ⟨y, w, e⟩ := (w990276 c A).1 a
    have e1 := w436422 c x y w
    have e2 := w573169 c x (ad L ℝ x *ᵥ y)
    have b' := eq_neg_of_add_eq_zero_right ((w464246 A).1 b)
    rw [← e, b', sub_neg_eq_add, ← two_smul ℝ] at e1
    rw [← smul_right_injective _ two_ne_zero e1, mul_assoc, b', mul_neg, ← mul_assoc, s, sub_neg_eq_add, ← two_smul ℝ] at e2
    exact ⟨_, ⟨-(ad L ℝ x *ᵥ y), rfl⟩, by
      rw [mulVecLin_apply, mulVec_neg, map_neg, ← smul_right_injective _ two_ne_zero e2, neg_one_mul, neg_neg]⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    refine ⟨(w990276 c _).2 ⟨_, 0, ((congrArg _ (map_zero (w982633 ℝ c))).trans (add_zero _)).symm⟩,
      ((v034485 τ).smul_mem_iff (two_ne_zero (α := ℝ))).1 ((w464246 _).2 ?_)⟩
    rw [mulVecLin_apply, ← w573169, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, s, mul_assoc (w258383 ℝ c y), s,
      neg_one_mul, mul_neg_one]
    abel

theorem v072991 (l1 : v804937) (w285968 : w129794) : w228005 := fun g n m L J₀ c h => ⟨v620471 w285968 (w481098 c l1), w481098 c l1, by
  rw [w457948, w834791 l1 (w481098 c l1), ← (Submodule.equivMapOfInjective _ (w884941 c) _).finrank_eq]; rfl, w084195 h, w512826 c,
  fun R _ _ => ⟨w884941 c, (injective_iff_map_eq_zero (w447472 L R)).2 fun _ => w128633 h,
    fun x y => ⟨w566162 c x y, w343292 x y, w891079 x y, w650301 x⟩⟩⟩

end w174642.B
