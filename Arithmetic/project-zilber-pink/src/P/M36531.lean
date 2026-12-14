import P.M31225
import P.M07759
import P.M96277

set_option autoImplicit false
noncomputable section
namespace w056784.w675311
open Matrix Complex MvPolynomial Filter Topology
open w810138 w228282 w810138.w645496.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def w789840 {m n : Type} (A : Matrix m n ℝ) : Prop := ∃ B : Matrix m n ℤ, B.map (Int.cast : ℤ → ℝ) = A
section
variable {m n o : Type} {A B : Matrix m n ℝ}
theorem w789840.add (h : w789840 A) (h' : w789840 B) : w789840 (A + B) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a + b, by rw [← e, ← e']; ext; simp⟩
theorem w789840.smul (h : w789840 A) (k : ℤ) : w789840 ((k : ℝ) • A) := let ⟨a, e⟩ := h; ⟨k • a, by rw [← e]; ext; simp⟩
theorem w789840.mul [Fintype n] {C : Matrix n o ℝ} (h : w789840 A) (h' : w789840 C) : w789840 (A * C) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a * b, by rw [← e, ← e']; exact Matrix.map_mul (f := Int.castRingHom ℝ)⟩
theorem w789840.v159054 (h : w789840 A) : w789840 Aᵀ := let ⟨a, e⟩ := h; ⟨aᵀ, e ▸ rfl⟩
theorem w789840.v078602 {ι : Type} [Fintype ι] (k : ι → ℤ) (C : ι → Matrix m n ℤ) :
    w789840 (∑ i, (k i : ℝ) • (C i).map (Int.cast : ℤ → ℝ)) := ⟨∑ i, k i • C i, by ext; simp [Matrix.sum_apply]⟩
theorem w789840.w601501 {a b : w772616 g r ℝ} (h : w789840 a) (h' : w789840 b) : w789840 (w601501 a b) := by
  have j : w789840 (J (Fin g) ℝ) := ⟨_, Matrix.map_J _ (Int.castRingHom ℝ)⟩
  simpa [w228282.w601501, sub_eq_add_neg] using ((h'.v159054.mul j).mul h).add (((h.v159054.mul j).mul h').smul (-1))
end

def w234236 (q Y : ℕ) (T : w300491 (g + r)) : Prop := T ∈ w982834 g r ∧ (∃ t : v460876 g ℤ, w238469 t ∧ w645496.w290982 ⊤ t (v918804 T) ∧
  |(t * t).trace| ≤ Y) ∧ w789840 ((q : ℝ) • w340883 T) ∧ ∃ s, w833695 T = v708981 s ∧ w789840 ((q : ℝ) • s)

theorem w557412 {N : ℕ} {z : ℂ} (n : ℤ) (h : N * z = n) : ex z ^ N = 1 := by
  rw [ex, ← exp_nat_mul, mul_left_comm, h, mul_comm, exp_int_mul_two_pi_mul_I]

theorem w410411 (τ : w300491 g) : w228282.w309952 τ = w645496.w309952 τ := funext fun y => by unfold w228282.w309952 w645496.w309952; rfl

variable (f : w645496.Frame)
include f

theorem w234236.v089970 (w079641 : w867821) (w166225 : w907858) {q Y : ℕ} {T : w300491 (g + r)} (h : w234236 q Y T) {γ : w467740 (g + r)} (i : w419489 γ) :
    w234236 (2 * q) Y (v089970 γ.1 T) := by
  obtain ⟨hT, ⟨t, t1, t2, w823203⟩, w573381, s, s1, s2⟩ := h
  obtain ⟨-, γ₀, b, c, -, e⟩ := (w079641 g r).2.2.1 γ i
  obtain ⟨a1, a2, a3, w560602⟩ := w672237 f w166225 (w077119 w079641 i e) e hT
  have w965372 : w789840 (w343542 (b.map Int.cast)) := ⟨b, by ext; simp [w343542]⟩
  have w011396 := (show w789840 (w163463 γ₀.1) from ⟨_, rfl⟩).mul w573381
  refine ⟨a1, ⟨γ₀.1 * t * γ₀⁻¹.1, w027684.1 (by rw [w798397, w798397]; exact w745746 γ₀ (w027684.2 t1)),
    a2 ▸ w307655 f.hL2 (γ := γ₀) (w431854 := ⊤) (fun _ => Iff.rfl) hT.2 t2, ?_⟩, ?_,
    s + (w343542 ((2 : ℚ)⁻¹ • c.map Int.cast) + (2 : ℝ)⁻¹ • w601501 (w343542 (b.map Int.cast)) (w163463 γ₀.1 * w340883 T)),
    w560602.trans (by rw [s1]; exact (Matrix.map_add _ ofReal_add _ _).symm), ?_⟩
  · rwa [mul_assoc, ← mul_assoc γ₀⁻¹.1, ← mul_assoc γ₀⁻¹.1, v135646, one_mul, ← mul_assoc, trace_mul_comm,
      ← mul_assoc, ← mul_assoc, v135646, one_mul]
  · convert (w011396.add (w965372.smul q)).smul 2 using 1
    rw [a3, Matrix.mul_smul]
    push_cast
    module
  · convert (s2.smul 2).add (((show w789840 _ from ⟨c, rfl⟩).smul q).add (w965372.w601501 w011396)) using 1
    generalize w343542 (b.map Int.cast) = y
    ext
    simp [w343542, w601501]
    ring

theorem w234236.v754230 (w747348 : w971503) {M q R : ℕ} (G : w299695.w767388 g (M * q) R) (H : w299695.w587303 g (M * q) R) {T : w300491 (g + r)}
    (h : w234236 q R T) : ∃ (k : w645496.w870640) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ w299695.E 9 R) ∧ s ≠ 0 ∧
      ∀ i, s * w228282.co M T i ∈ k ∧ IsIntegral ℤ (s * w228282.co M T i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * w228282.co M T i)‖ ≤ Real.exp (w299695.E 17 R) := by
  obtain ⟨hT, ⟨t, t1, t2, w823203⟩, ⟨v, w573381⟩, S, s1, S', s2⟩ := h
  obtain ⟨k, w674330, w399631, -, s, s0, hs⟩ := w932725 f G H hT.2 t1 t2 w823203
  refine ⟨k, s, ⟨w674330.2.1, w399631⟩, s0, fun i => ?_⟩
  have hM := G.w441847.1
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').1
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').2
  have d1 := w645496.w926195.w562538 f.w831488 f.w587991 (w645496.w926195.hD1 f.w831488)
  obtain ⟨m, hm⟩ : ∃ m : Fin r → ℤ, ∀ j, w228282.v821038 i.1 j = m j :=
    ⟨fun j => i.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, fun j => by cases i.1 <;> simp [w228282.v821038]⟩
  obtain ⟨c, ζ, w617143, w020316⟩ := shift d1 hM hT.2 fun a => (i.2 a : ℕ) * q + M * (v *ᵥ m) a
  have e1 : (w340883 T *ᵥ fun j => (w228282.v821038 i.1 j : ℝ)) = fun a => ((v *ᵥ m) a : ℝ) / q := funext fun a => by
    have : ∀ j, (v a j : ℝ) = q * w340883 T a j := fun j => congrFun (congrFun w573381 a) j
    rw [eq_div_iff q0]
    simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.sum_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : w228282.w309952 (v918804 T) ((fun a => ((i.2 a : ℕ) : ℝ) / M) + fun a => ((v *ᵥ m) a : ℝ) / q) =
      ζ * w814753 (M * q) (v918804 T) c := by
    refine Eq.trans ?_ ((((d1 g).2 _ hT.2).2 _).trans w020316)
    rw [w410411]
    refine congrArg (w645496.w309952 (v918804 T)) (funext fun a => ?_)
    rw [Pi.add_apply]
    generalize (v *ᵥ m) a = y
    push_cast
    field_simp
  obtain ⟨ξ, x1, w838305⟩ : ∃ ξ : ℂ, ξ ^ (8 * (M * q) ^ 2) = 1 ∧ w228282.co M T i = ξ * w814753 (M * q) (v918804 T) c := by
    rw [(((w747348 g r).1 T hT).2.2.2 M i).1, e1, v892529, w228282.v269580, e2]
    refine ⟨_, ?_, (mul_right_comm _ _ _).trans (mul_assoc _ _ _).symm⟩
    rw [mul_pow, mul_pow, w617143, w557412 (-(4 * (M * q) * ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ v *ᵥ m))),
      w557412 (4 * M ^ 2 * q * (m ⬝ᵥ S' *ᵥ m)), one_mul, one_mul]
    · have : ∀ a b, (S' a b : ℂ) = q * w833695 T a b := fun a b => by
        have h : (S' a b : ℝ) = q * S a b := congrFun (congrFun s2 a) b
        rw [s1]
        exact (show (S' a b : ℂ) = q * (S a b : ℝ) by exact_mod_cast h)
      have w694113 : ((m ⬝ᵥ S' *ᵥ m : ℤ) : ℂ) = q * ((fun j => (w228282.v821038 i.1 j : ℂ)) ⬝ᵥ w833695 T *ᵥ fun j => (w228282.v821038 i.1 j : ℂ)) := by
        simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.mul_sum, Rat.cast_intCast]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [Int.cast_mul, w694113]
      push_cast
      ring
    · generalize v *ᵥ m = y
      rw [show ((fun a => ((i.2 a : ℕ) : ℝ) / M) ⬝ᵥ J (Fin g) ℝ *ᵥ fun a => (y a : ℝ) / q) =
        ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y : ℤ) / (M * q) by
        rw [← Matrix.map_J _ (Int.castRingHom ℝ)]
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; ring]
      have w064955 : (M : ℂ) ≠ 0 := by exact_mod_cast M0
      have w087246 : (q : ℂ) ≠ 0 := by exact_mod_cast q0
      generalize ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y) = Z
      push_cast
      field_simp
      try ring
  have p : 0 < 8 * (M * q) ^ 2 := by positivity
  rw [w838305, mul_left_comm]
  refine ⟨mul_mem (w645496.w414807 hM w674330.2.2.1 x1) (hs c).1, (IsIntegral.of_pow p (x1 ▸ isIntegral_one)).mul (hs c).2.1,
    fun σ => ?_⟩
  rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (show σ ξ ^ _ = 1 by rw [← map_pow, x1, map_one]) p.ne', one_mul]
  exact (hs c).2.2 σ

theorem w229576 (l : w326116) {𝔩 w431854 : Lie (g + r)} {b : w772616 g r ℚ} {c : w599178 r ℚ} (hc : c.IsSymm) (w391106 : w773707 (v453658 1 b c) w431854 𝔩)
    (w : v599993 g r ∈ w431854) {T₀} (h : w228282.w668408 𝔩 T₀) : (∀ S ∈ v638756 w431854, S.IsSymm) ∧ (∀ T, w228282.w668408 𝔩 T → ∃ τ v s, s.IsSymm ∧
      (w810138.w668408 (v918797 w431854) τ ∧ v ∈ w821985 ℝ (v527400 w431854) ∧ s ∈ w821985 ℂ (v638756 w431854)) ∧
      T = v749107 τ (v + w343542 b) (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) v))) ∧ ∀ τ v s, s.IsSymm →
      w810138.w668408 (v918797 w431854) τ ∧ v ∈ w821985 ℝ (v527400 w431854) ∧ s ∈ w821985 ℂ (v638756 w431854) →
      w228282.w668408 𝔩 (v749107 τ (v + w343542 b) (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) v))) := by
  have w837989 : v879467 (v453658 1 b c) := (((l.w051665 g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have u := SymplecticGroup.symplectic_det w837989.1
  have e : ∀ τ ∈ w499241 g, ∀ v s, s.IsSymm → w913766 (v453658 1 b c) (v749107 τ v s) =
      v749107 τ (v + w343542 b) (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) v)) := fun τ h v s hs => by
    rw [((l.w176739 g r).2.1 τ h v s hs).2.2.2.2 1 (one_mem _) b c hc, ((f.hL2 g).2.2.1 τ).1,
      show toR (1 : v460876 g ℚ) = 1 from Matrix.map_one _ (by simp) (by simp), Matrix.one_mul]
  generalize v453658 1 b c = α at *
  have pq' := (l.w207139 g r α w837989).1
  have k := fun T (h : w228282.w668408 𝔩 T) => (((l.w207139 g r _ pq').2.2.2 𝔩 w431854 fun A => by
    rw [w391106, nonsing_inv_nonsing_inv _ u, ← mul_assoc, mul_nonsing_inv_cancel_left _ _ u,
      mul_nonsing_inv_cancel_right _ _ u]).2.2 T h.1).2.1 h
  obtain ⟨w881442, -, eq, -⟩ := (l.w717386 g r _ h.1).2.2.1 w431854 (k _ h).2.1 (w431854.le_normalizer w)
  have w475049 := fun T (h : T ∈ w982834 g r) => ((l.w717386 g r T h).2.1 _ _ _ w881442).1
  simp only [← eq w] at w475049
  refine ⟨w881442.2.1, fun T hT => ?_, fun τ v s hs a => ?_⟩
  · have m := (k T hT).1
    obtain ⟨a1, a2, -⟩ := (l.w176739 g r).1 _ m
    refine ⟨_, _, _, a2, (w475049 _ m).1 (k T hT), ?_⟩
    rw [← e (v918804 (w913766 α⁻¹ T)) m.2 _ _ a2, a1,
      ← ((l.w751528 g r T hT.1).2.2.2 _ pq').2.2 α w837989, mul_nonsing_inv _ u, ((f.hL2 _).2.2.1 T).1]
  · obtain ⟨m, a1, a2, a3, -⟩ := (l.w176739 g r).2.1 τ a.1.1 v s hs
    exact e τ a.1.1 v s hs ▸ (((l.w207139 g r α w837989).2.2.2 _ _ w391106).2.2 _ m).2.1 ((w475049 _ m).2 (by rwa [a1, a2, a3]))

end w056784.w675311
