import P.M25505
import P.M32929
import P.M73702
import P.M38801

set_option autoImplicit false
noncomputable section
namespace w581521.w355979.w099478
open Matrix w581521.L
theorem w025910 : w096297 := fun ℓ _ j h => w814886 ℓ j h
section
variable {n d : ℕ} {R : Type} [CommRing R] (L : w148367 n) {μ : Fin d → w427199 d ℤ} (s1 : ∀ k l s, μ k s l = μ l s k)
  (s2 : ∀ k l, μ k * μ l = ∑ s, μ k s l • μ s)
def v269580 : w148367 (n * d) where
  c p := w595371 (L.c (eq n d p).1) (μ (eq n d p).2)
  alt p q r := (congrArg₂ (· * ·) (L.alt (eq n d p).1 (eq n d q).1 (eq n d r).1) (s1 (eq n d p).2 (eq n d q).2 (eq n d r).2)).trans
    (neg_mul _ _)
  jac _ _ := w375104 L.jac s1 s2 _ _ _ _
theorem w538421 {u : w295602 d ℤ} (w624511 : ∑ k, u k • μ k = 1) (x : w295602 n R) :
    ad (v269580 L s1 s2) R (v510590 1 (fun k => (u k : R)) *ᵥ x) = w595371 (ad L R x) 1 := w207336 w624511 x
theorem w341101 : w825663 (v269580 L s1 s2) R = w595371 (w825663 L R) (of fun k l => (((μ k * μ l).trace : ℤ) : R)) := Matrix.ext fun p q => by
  show (((w595371 (L.c (eq n d p).1) (μ (eq n d p).2) * w595371 (L.c (eq n d q).1) (μ (eq n d q).2)).trace : ℤ) : R) = _
  rw [w983621, w572705, Int.cast_mul]
  rfl
end
theorem w081949 : w424432 := fun D f m _ r => by
  obtain ⟨μ, u, w, s1, s2, w624511, w886459, w407511, w215507, w550863⟩ := w939384 m r
  have pt : ∀ y ∈ w715738 D.L, v510590 1 (fun k => (u k : ℝ)) *ᵥ y ∈ w715738 (v269580 D.L s1 s2) := fun y h => by
    refine ⟨?_, ?_⟩ <;> rw [w538421 D.L s1 s2 w624511]
    · rw [pow_three, w983621, w983621, ← pow_three, h.1, mul_one, mul_one]
      exact map_neg (v324100 _) _
    · rw [w310509, w341101, w983621, mul_one]
      exact w434138 h.2 w550863
  refine ⟨⟨_, v269580 D.L s1 s2, _, pt _ D.mem⟩, v510590 1 u, w595371 1 w, ⟨fun x => ?_, fun y h => ?_⟩, w865470 w886459,
    ⟨m, (Polynomial.aeval_algHom_apply (w433707 D.n _) w f).trans (by rw [w407511, map_zero])⟩, w612991 w215507⟩
  · show (v510590 1 u).map Int.cast * _ = ad (v269580 D.L s1 s2) ℚ ((v510590 1 u).map Int.cast *ᵥ x) * (v510590 1 u).map Int.cast
    rw [w426285, w538421 D.L s1 s2 w624511, w261163, w244691, one_mulVec, one_mul, mul_one]
  · have e : ((v510590 (1 : w427199 D.n ℤ) u).map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = v510590 1 fun k => (u k : ℝ) :=
      (Matrix.ext fun _ _ => Rat.cast_intCast _).trans (w426285 u)
    refine (congrArg (fun M => M *ᵥ y ∈ v202846 (v269580 D.L s1 s2) _) e).mpr ?_
    have k : Continuous fun x : w295602 D.n ℝ => v510590 1 (fun k => (u k : ℝ)) *ᵥ x := continuous_const.matrix_mulVec continuous_id
    exact (isPreconnected_connectedComponentIn.image _ k.continuousOn).subset_connectedComponentIn (F := w715738 (v269580 D.L s1 s2))
      ⟨_, mem_connectedComponentIn D.mem, rfl⟩ (Set.image_subset_iff.2 fun x q => pt x (connectedComponentIn_subset _ _ q)) ⟨y, h, rfl⟩

section
variable {n m : ℕ} {L : w148367 n} {L' : w148367 m} {R S : Type} [CommRing R] [CommRing S]
theorem w895498 (f : R →+* S) (x : w295602 n R) : (ad L R x).map f = ad L S (f ∘ x) := Matrix.ext fun i j => by
  simp [ad, Matrix.sum_apply]
theorem w980722 (f : R →+* S) {α : Matrix (Fin m) (Fin n) R} (h : ∀ x, α * ad L R x = ad L' R (α *ᵥ x) * α) (x) :
    α.map f * ad L S x = ad L' S (α.map f *ᵥ x) * α.map f := by
  refine v957874 (mulLeftLinearMap _ S (α.map f) ∘ₗ w447472 L S) (mulRightLinearMap _ S (α.map f) ∘ₗ w447472 L' S ∘ₗ (α.map f).mulVecLin) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1))
  simp only [Matrix.map_mul, w895498] at this
  rwa [show f ∘ (α *ᵥ Pi.single i 1) = α.map f *ᵥ (f ∘ Pi.single i 1) from funext (f.map_mulVec α _), w662273] at this
theorem w835139 (f : R →+* S) {Ω : w427199 n R} (h : ∀ x, Ω * ad L R x = ad L R x * Ω) (x) : ad L S x * Ω.map f = Ω.map f * ad L S x := by
  refine v957874 (LinearMap.mulRight S (Ω.map f) ∘ₗ w447472 L S) (LinearMap.mulLeft S (Ω.map f) ∘ₗ w447472 L S) (fun i => ?_) x
  have := congrArg (·.map f) (h (Pi.single i 1)).symm
  simp only [Matrix.map_mul, w895498, w662273] at this
  exact this
theorem w329292 {T : w427199 n R} (b : ∀ x, ad L R x * T = T * ad L R x) (x : w295602 n R) : ad L R (T *ᵥ x) = T * ad L R x :=
  mulVec_injective (funext fun z => by rw [w605519, mulVec_mulVec, b, ← mulVec_mulVec, w605519 z, mulVec_neg, neg_neg, mulVec_mulVec])
end
theorem v163401 : w411425 := fun ℓ _ j D D₁ f ι Ω θ T P B z ir G hq => by
  obtain ⟨S, u1, w780697⟩ := w618727 B.bas (Int.castRingHom ℚ_[ℓ])
  let _ := j.toAlgebra
  obtain ⟨Q, w087246, w105579, w358612, w862949, w343697⟩ := v537254 (θ := θ) (B.rel.1.map (Int.castRingHom ℚ_[ℓ])) ir ((w182879 f θ).trans z)
    (B.rel.1.natDegree_map _) (w635458 B.rel.2) u1 w780697
  have hm := w980722 (Rat.castHom ℚ_[ℓ]) B.hom.1
  have e0 : (ι.map (Int.cast : ℤ → ℚ)).map (Rat.castHom ℚ_[ℓ]) = ι.map (Int.castRingHom ℚ_[ℓ]) := Matrix.ext fun _ _ => Rat.cast_intCast _
  have ce := w835139 (Int.castRingHom ℚ_[ℓ]) B.w481399
  have q0 := w087246 0
  rw [e0] at hm
  rw [pow_zero, pow_zero, one_smul, Matrix.one_mul] at q0
  rw [show algebraMap ℚ_[ℓ] ℂ = j from rfl] at q0 w087246 w105579 w358612 w862949 w343697
  choose P₁ hP using fun k => w343697 (P k) (hq k)
  have mv : ∀ {p r : ℕ} (A : Matrix (Fin p) (Fin r) ℚ_[ℓ]) x, j ∘ (A *ᵥ x) = A.map j *ᵥ (j ∘ x) := fun A x => funext (j.map_mulVec A x)
  have w425014 : ∀ x, Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q := fun x => by
    rw [← one_mulVec x, ← u1, Matrix.sum_mulVec]
    refine Finset.sum_induction _ (fun x => Q * (ad D₁.L ℚ_[ℓ] x).map j = ad D.L ℂ (Q *ᵥ (j ∘ x)) * Q) (fun x y a b => ?_) ?_ fun k _ => ?_
    · rw [w512220, Matrix.map_add _ (map_add j), Matrix.mul_add, a, b, show j ∘ (x + y) = j ∘ x + j ∘ y from funext fun _ => map_add j _ _,
        mulVec_add, w512220, Matrix.add_mul]
    · rw [w611040, show j ∘ (0 : w295602 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero, w611040, Matrix.map_zero _ (map_zero j),
        Matrix.mul_zero, Matrix.zero_mul]
    · rw [← mulVec_mulVec]
      generalize S k *ᵥ x = y
      rw [mv, mulVec_mulVec, w087246, smul_mulVec, one_mulVec, w758509, ← mulVec_mulVec, w329292 fun x => (Commute.pow_right (ce x) k).eq,
        Matrix.map_mul, ← Matrix.mul_assoc, w105579, Matrix.smul_mul, Matrix.smul_mul, w358612 _ _ (hm y).symm (ce _), w895498]
  have w080042 : ∀ {A B C : w427199 D₁.n ℚ_[ℓ]} {A' B' C' : w427199 D.n ℂ}, Q * A.map j = A' * Q → Q * B.map j = B' * Q → Q * C.map j = C' * Q →
      A' * B' * C' = 0 → A * B * C = 0 := fun a b c e => w862949 _ (by
    rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, a, Matrix.mul_assoc _ Q, b, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ Q, c, ← Matrix.mul_assoc, e, Matrix.zero_mul])
  refine ⟨P₁, ⟨sub_eq_zero.1 (w862949 _ ?_), fun k n => w862949 _ (by rw [hP, G.off k n, Matrix.zero_mul]), fun k l n => w862949 _ (by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hP, ← Matrix.mul_assoc, G.w358304 k l n, Matrix.zero_mul]),
    fun k l m x n => w080042 (hP m) (w425014 _) (hP l) (by rw [mv, mulVec_mulVec, hP, ← mulVec_mulVec]; exact G.w059037 k l m _ n)⟩,
    fun U h b w841755 k w450000 => ?_, fun g g₁ a b h k l n => w080042 (hP l) (w358612 g₁ g a b) (hP k) (h k l n)⟩
  · rw [← RingHom.mapMatrix_apply, map_sub, map_sum, map_one, Matrix.mul_sub, Matrix.mul_sum, Matrix.mul_one]
    simp only [RingHom.mapMatrix_apply, hP]
    rw [← Matrix.sum_mul, G.sum, Matrix.one_mul, sub_self]
  · have e : P₁ k *ᵥ ι.map (Int.castRingHom ℚ_[ℓ]) *ᵥ (Rat.castHom ℚ_[ℓ] ∘ b) = 0 := by
      rw [← e0]
      exact (congrArg (P₁ k *ᵥ ·) (funext ((Rat.castHom ℚ_[ℓ]).map_mulVec _ b)).symm).trans (h _ ⟨b, w841755, rfl⟩ k w450000)
    have := congrArg (fun x => Q *ᵥ (j ∘ x)) e
    simp only [mv] at this
    rw [mulVec_mulVec, hP, mulVec_mulVec, Matrix.mul_assoc, q0, Matrix.mul_one,
      show j ∘ (0 : w295602 D₁.n ℚ_[ℓ]) = 0 from funext fun _ => map_zero j, mulVec_zero] at this
    exact (congrArg (P k *ᵥ ·) (funext fun i => (map_ratCast j (b i)).symm)).trans this

end w581521.w355979.w099478
