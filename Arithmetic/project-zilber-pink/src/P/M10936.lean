import P.M79516
import P.M98117
import P.M67993

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix Complex w581521.w380013 w581521.w380013.w559729 w581521.L
variable {D : w063846} {s : w681938} {E : w196953 s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q q' : w427199 s.s.N ℂ} {x y : w295602 D.n ℝ}
  {c z : w295602 s.s.N ℂ}

variable (s) in
theorem w113447 : w161820 s.H s.μ ℂ := (⟨s.hH.1.w825663.isUnit, by norm_num, fun i => by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega⟩ : w161820 s.H s.μ ℚ).map (Rat.castHom ℂ)
variable (s) in
def v130047 : w295602 s.s.N ℂ := I • (w113447 s).h
theorem w854941 : v692636 s.H.L (v130047 s) ∧ w804872 (v926915 s.H.L (v130047 s)) = v139598 s.H (-s.μ) ℂ ∧ w415392 (v926915 s.H.L (v130047 s)) = v139598 s.H s.μ ℂ := by
  have t : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1 := fun i => by
    have := abs_le.1 ((w113447 s).w i); omega
  rw [v692636, v926915, v130047, w758509, w161820.w371642, smul_smul, I_mul_I, neg_one_smul]
  simp only [w804872, w415392, w601201, v139598, diagonal_neg, diagonal_mul_diagonal, diagonal_sub, diagonal_add, ← diagonal_smul]
  refine ⟨?_, ?_, ?_⟩ <;> refine congrArg diagonal (funext fun i => ?_) <;> rcases t i with h | h | h <;>
    norm_num [h, dotProduct_neg]
theorem v179057 {n : ℕ} (L : w148367 n) (c : w295602 n ℂ) : (w804872 (v926915 L c))ᵀ * w825663 L ℂ = w825663 L ℂ * w415392 (v926915 L c) := by
  have a : (v926915 L c)ᵀ * w825663 L ℂ = -(w825663 L ℂ * v926915 L c) := by
    rw [v926915, transpose_smul, smul_mul_assoc, w003932, mul_smul_comm, smul_neg]
  rw [w804872, w415392, transpose_smul, smul_mul_assoc, mul_smul_comm, transpose_sub, transpose_mul]
  exact congrArg _ (by linear_combination (norm := noncomm_ring) (v926915 L c)ᵀ * a - a * v926915 L c - a)
theorem w718892 : w938593 s.H.L (v130047 s) z ↔ v139598 s.H (-s.μ) ℂ *ᵥ z = z := by rw [w938593, w854941.2.1]
theorem w285210 {c' : w295602 s.s.N ℂ} : w804872 (v926915 s.H.L c') * w804872 (v926915 s.H.L c) = w804872 (v926915 s.H.L c) ↔
    w415392 (v926915 s.H.L c) * w415392 (v926915 s.H.L c') = w415392 (v926915 s.H.L c) := by
  simpa only [one_mul, mul_one] using v757872 (g := 1) (g' := 1) (w113447 s).k (v179057 _ c) (v179057 _ c') (by simp)
theorem w171840 (w246440 : v692636 s.H.L c) : w938593 s.H.L (v130047 s) (v130047 s - c) ↔ v139598 s.H (-s.μ) ℂ * w804872 (v926915 s.H.L c) = w804872 (v926915 s.H.L c) ∧
    v139598 s.H s.μ ℂ * w415392 (v926915 s.H.L c) = v139598 s.H s.μ ℂ := by
  have pp : ∀ {c}, v692636 s.H.L c → ∀ v, w938593 s.H.L c (w804872 (v926915 s.H.L c) *ᵥ v) := fun {c} h v => by
    rw [w938593, mulVec_mulVec]
    refine congrArg (· *ᵥ v) ?_
    unfold v692636 at h
    simp only [w804872, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, ← mul_assoc, h]
    module
  rw [← w854941.2.1, ← w854941.2.2]
  refine ⟨fun u => ⟨ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.w118672 w854941.1 w246440 _).2 (pp w246440 v)),
    w285210.1 (ext_iff_mulVec.2 fun v => (mulVec_mulVec _ _ _).symm.trans ((u.w118672 w854941.1 w246440 _).1 (pp w854941.1 v)))⟩,
    fun ⟨a, b⟩ => ?_⟩
  have a' := w285210.1 a
  have b' := w285210.2 b
  have e : ad s.H.L ℂ (I • (v130047 s - c)) = w415392 (v926915 s.H.L (v130047 s)) - w415392 (v926915 s.H.L c) + (w804872 (v926915 s.H.L c) - w804872 (v926915 s.H.L (v130047 s))) := by
    rw [w758509, w550753, smul_sub, ← v926915, ← v926915]
    simp only [w804872, w415392]
    module
  rw [w854941.2.1] at a b' e
  rw [w854941.2.2] at a' b e
  have w := fun i => abs_le.1 ((w113447 s).w i)
  suffices k : w467740 s.H {v | 1 ≤ v ⬝ᵥ s.μ} (ad s.H.L ℂ (I • (v130047 s - c))) from w718892.2 (w303802 (Λ := ⊤) fun i n => ⟨by
    have : 1 ≤ s.H.wt i ⬝ᵥ s.μ := (w113447 s).w743629 k i (mul_ne_zero I_ne_zero n)
    have := w i
    rw [dotProduct_neg]; omega, trivial⟩)
  rw [e]
  refine w467740.add (fun i j n => ?_) fun i j n => ?_
  · have h1 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans (congrArg₂ (· - ·) v747052 a')) i j
    have h2 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans ((congrArg₂ (· - ·) v747052 b).trans (sub_self _))) i j
    generalize v139598 s.H s.μ ℂ - w415392 (v926915 s.H.L c) = X at n h1 h2
    simp only [v139598, mul_diagonal, diagonal_mul, Matrix.zero_apply] at h1 h2
    have := w i
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
  · have h1 := Matrix.ext_iff.2 ((mul_sub _ _ _).trans (congrArg₂ (· - ·) a v747052)) i j
    have h2 := Matrix.ext_iff.2 ((sub_mul _ _ _).trans ((congrArg₂ (· - ·) b' v747052).trans (sub_self _))) i j
    generalize w804872 (v926915 s.H.L c) - v139598 s.H (-s.μ) ℂ = X at n h1 h2
    simp only [v139598, mul_diagonal, diagonal_mul, Matrix.zero_apply, dotProduct_neg] at h1 h2
    have := w j
    rw [Set.mem_setOf, sub_dotProduct]
    split_ifs at h1 h2 <;> first | omega | simp_all
theorem w680675 (a : w954675 s.H.L q) (e : q * q' = 1) : w925180 s.H s.μ q ↔ w938593 s.H.L (v130047 s) (v130047 s - q *ᵥ v130047 s) := by
  have e' := mul_eq_one_comm.1 e
  rw [w171840 (a.w246440 e w854941.1), a.v926915 e, w667727 e', w593613 e', w854941.2.1, w854941.2.2, (w113447 s).w591590]
  exact ⟨fun ⟨h, k⟩ => ⟨by rw [← mul_assoc, k], by rw [← mul_assoc, ← mul_assoc, h, mul_assoc, e, mul_one]⟩, fun ⟨h, k⟩ =>
    ⟨by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) k,
      by simpa only [mul_assoc, e', mul_one] using congrArg (· * q) h⟩⟩

variable (E S) in
structure w380327 : Prop where
  w410163 : ∀ z, E *ᵥ S *ᵥ z = z
  w986238 : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v
  as : ∀ a z, ad D.L ℂ a *ᵥ S *ᵥ z = S *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z
  ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.w046811 y *ᵥ v = 0
theorem w015397 {v : w295602 D.n ℂ} (k : ∀ z, z ⬝ᵥ w825663 D.L ℂ *ᵥ v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (w084195 D.mem)
  (funext fun i => (single_one_dotProduct i _).symm.trans (k _))
theorem w218645 (u : Function.Surjective E.mulVec) (w986238 : ∀ a v, E *ᵥ ad D.L ℂ a *ᵥ v = ad s.H.L ℂ (E *ᵥ a) *ᵥ E *ᵥ v)
    (ker : ∀ v, E *ᵥ v = 0 ↔ ∀ y ∈ D.X, D.w046811 y *ᵥ v = 0) : ∃ S, w380327 E S := by
  obtain ⟨T, t⟩ : ∃ T : Matrix (Fin D.n) (Fin s.s.N) ℂ, ∀ v z, v ⬝ᵥ w825663 D.L ℂ *ᵥ T *ᵥ z = (E *ᵥ v) ⬝ᵥ w825663 s.H.L ℂ *ᵥ z :=
    ⟨(w825663 D.L ℂ)⁻¹ * (Eᵀ * w825663 s.H.L ℂ), fun v z => by
      rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (w084195 D.mem).isUnit, ← mulVec_mulVec, dotProduct_mulVec v,
        vecMul_transpose]⟩
  have as : ∀ a z, ad D.L ℂ a *ᵥ T *ᵥ z = T *ᵥ ad s.H.L ℂ (E *ᵥ a) *ᵥ z := fun a z => sub_eq_zero.1 (w015397 fun v => by
    rw [mulVec_sub, dotProduct_sub, t, ← neg_neg (v ⬝ᵥ _), ← w519622, t, w986238, w519622, neg_neg, sub_self])
  obtain ⟨R, r⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero (E * T).mulVecLin).2 fun z e =>
    (w113447 s).w065835 fun y => by
      obtain ⟨v, rfl⟩ := u y
      rw [mulVecLin_apply, ← mulVec_mulVec] at e
      refine (t v z).symm.trans ((w891079 _ _).trans (isNilpotent_trace_of_isNilpotent
        ⟨2, ext_iff_mulVec.2 fun w => ?_⟩).eq_zero)
      rw [pow_two, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w605519 _ w, as, mulVec_neg, as, mulVec_neg, as, e, w611040]
      simp)).exists_right_inv
  have l : ∀ z, R *ᵥ E *ᵥ T *ᵥ z = z := fun z => by
    rw [mulVec_mulVec z, mulVec_mulVec, mul_eq_one_comm.1 r, one_mulVec]
  have r' : ∀ z, E *ᵥ T *ᵥ R *ᵥ z = z := fun z => by rw [mulVec_mulVec _ E, mulVec_mulVec, r, one_mulVec]
  exact ⟨T * R, fun z => by rw [← mulVec_mulVec, r'], w986238, fun a z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, as, ← l (_ *ᵥ R *ᵥ z), ← as, w986238, r'], ker⟩
namespace w380327
variable (h : w380327 E S)
include h
theorem w537118 (z : w295602 s.s.N ℂ) (v : w295602 D.n ℂ) : ad D.L ℂ (S *ᵥ z) *ᵥ v = S *ᵥ ad s.H.L ℂ z *ᵥ E *ᵥ v := by
  rw [w605519, h.as, w605519, mulVec_neg, neg_neg]
theorem w302158 (m : y ∈ D.X) : S *ᵥ E *ᵥ v337716 y = v337716 y := sub_eq_zero.1 (w015397 fun z => by
  rw [w891079, w550753, (ext_iff_mulVec.2 fun v => by
    rw [h.w537118, ← h.as, eq_comm, ← sub_eq_zero, ← mulVec_sub]
    exact (h.ker _).1 (by rw [mulVec_sub, h.w410163, sub_self]) y m : ad D.L ℂ (S *ᵥ E *ᵥ v337716 y) = ad D.L ℂ (v337716 y)), sub_self,
    mul_zero, trace_zero])
theorem w440131 (a v : w295602 D.n ℂ) : E *ᵥ w804872 (v926915 D.L a) *ᵥ v = w804872 (v926915 s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v ∧
    E *ᵥ w415392 (v926915 D.L a) *ᵥ v = w415392 (v926915 s.H.L (E *ᵥ a)) *ᵥ E *ᵥ v := by
  simp only [w804872, w415392, v926915, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.w986238, and_self]
theorem w053276 (y : w295602 D.n ℝ) : w804872 (v926915 s.H.L (E *ᵥ v337716 y)) * E = E * D.v132842 y ∧ w415392 (v926915 s.H.L (E *ᵥ v337716 y)) * E = E * D.pm y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, w957593, w992889, h.w440131, implies_true, and_self]
theorem w566160 (a : w295602 D.n ℂ) (z : w295602 s.s.N ℂ) : w804872 (v926915 D.L a) *ᵥ S *ᵥ z = S *ᵥ w804872 (v926915 s.H.L (E *ᵥ a)) *ᵥ z ∧
    w415392 (v926915 D.L a) *ᵥ S *ᵥ z = S *ᵥ w415392 (v926915 s.H.L (E *ᵥ a)) *ᵥ z := by
  simp only [w804872, w415392, v926915, smul_mulVec, sub_mulVec, add_mulVec, ← mulVec_mulVec, mulVec_smul, mulVec_sub, mulVec_add,
    h.as, and_self]
theorem w246440 (m : y ∈ D.X) : v692636 s.H.L (E *ᵥ v337716 y) := ext_iff_mulVec.2 fun z => by
  have := congrArg (E *ᵥ · *ᵥ S *ᵥ z) (w906345 (connectedComponentIn_subset _ _ m) : v692636 D.L (v337716 y))
  simpa only [v926915, smul_mulVec, ← mulVec_mulVec, mulVec_smul, h.w986238, h.w410163] using this
theorem v905798 (a : w954675 s.H.L q) (e : q * q' = 1) : w380327 (q * E) (S * q') := by
  refine ⟨fun z => ?_, fun b v => ?_, fun b z => ?_, fun v => ?_⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, h.w410163, mulVec_mulVec, e, one_mulVec]
  · simp only [← mulVec_mulVec, h.w986238, a.w059037]
  · simp only [← mulVec_mulVec, h.as, (a.v308409 e).w059037]
    rw [mulVec_mulVec _ q', mul_eq_one_comm.1 e, one_mulVec]
  · rw [← h.ker, ← mulVec_mulVec]
    exact map_eq_zero_iff q.mulVecLin (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ e))
end w380327
theorem w670917 (m : y ∈ D.X) : w933418.Frame s.s y E ↔ (∃ S, w380327 E S) ∧ w938593 s.H.L (v130047 s) (v130047 s - E *ᵥ v337716 y) := by
  have w187560 : ∀ a, s.H.wt a ⬝ᵥ -s.μ = -1 ↔ s.s.w a = 2 := fun a => by
    have := s.hH.2.2 a; rw [dotProduct_neg, Fin.ext_iff, Fin.val_two]; omega
  have w579066 : ∀ a, s.H.wt a ⬝ᵥ s.μ = -1 ↔ s.s.w a = 0 := fun a => by
    have := s.hH.2.2 a; rw [Fin.ext_iff, Fin.val_zero]; omega
  have k : ∀ S, w380327 E S → (w938593 s.H.L (v130047 s) (v130047 s - E *ᵥ v337716 y) ↔
      ∀ a, (s.s.w a ≠ 2 → E a ᵥ* D.v132842 y = 0) ∧ (s.s.w a = 0 → E a ᵥ* D.pm y = E a)) := fun S h => by
    have c : ∀ P Q : w427199 s.s.N ℂ, P * E = Q * E ↔ P = Q := fun P Q => ⟨fun e => ext_iff_mulVec.2 fun z => by
      rw [← h.w410163 z, mulVec_mulVec (S *ᵥ z), e, mulVec_mulVec (S *ᵥ z)], fun e => by rw [e]⟩
    rw [w171840 (h.w246440 m), ← c (_ * w804872 _), ← c (_ * w415392 _), Matrix.mul_assoc, Matrix.mul_assoc, (h.w053276 y).1, (h.w053276 y).2,
      forall_and]
    refine and_congr ?_ ?_ <;> simp only [← Matrix.ext_iff, v139598, diagonal_mul, w187560, w579066] <;>
      refine forall_congr' fun a => ?_ <;> split_ifs with b <;> simp [b, funext_iff, mul_apply', vecMul, eq_comm]
  rw [w933418.Frame, ← s.hH.2.1]
  refine ⟨fun ⟨a, b, c, _, d⟩ => ?_, fun ⟨⟨S, h⟩, u⟩ => ?_⟩
  · obtain ⟨S, h⟩ := w218645 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin)
      (a.trans (Module.finrank_fin_fun ℂ).symm))) (fun a v => by rw [mulVec_mulVec, b, mulVec_mulVec]) c
    exact ⟨⟨S, h⟩, (k S h).2 d⟩
  have r : ∀ P : w427199 s.s.N ℂ, (P * E).rank = P.rank := fun P => (rank_mul_le_left _ _).antisymm ((congrArg rank
    (ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, ← mulVec_mulVec, h.w410163])).trans_le (rank_mul_le_left _ S))
  refine ⟨by rw [← Matrix.one_mul E, r, rank_one, Fintype.card_fin], fun a => ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, h.w986238, mulVec_mulVec], h.ker, ?_, (k S h).1 u⟩
  obtain ⟨a, b⟩ := (w171840 (h.w246440 m)).1 u
  rw [← w854941.2.2, ← w285210, w854941.2.1] at b
  rw [← (h.w053276 y).1, r, ((congrArg rank a.symm).trans_le (rank_mul_le_left _ _)).antisymm
      ((congrArg rank b.symm).trans_le (rank_mul_le_left _ _)), ← rank_transpose,
    ← rank_mul_eq_left_of_isUnit_det _ _ (w113447 s).k, w058631, rank_mul_eq_right_of_isUnit_det _ _ (w113447 s).k, v139598, rank_diagonal]
  exact (Fintype.card_congr (s.s.low.trans (Equiv.subtypeEquivRight fun a => by simp [w579066])).symm).trans (Fintype.card_fin _)

variable (E S) in
def lift (q : w427199 s.s.N ℂ) : w427199 D.n ℂ := S * q * E + (1 - S * E)
theorem w332363 (v : w295602 D.n ℂ) : lift E S q *ᵥ v = S *ᵥ q *ᵥ E *ᵥ v + (v - S *ᵥ E *ᵥ v) := by
  simp only [lift, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec]
theorem v653947 : lift E S 1 = 1 := by rw [lift, Matrix.mul_one, add_sub_cancel]
theorem w380327.w278577 (h : w380327 E S) (v : w295602 D.n ℂ) : E *ᵥ lift E S q *ᵥ v = q *ᵥ E *ᵥ v := by
  simp only [w332363, mulVec_add, mulVec_sub, h.w410163, sub_self, add_zero]
theorem w380327.v438869 (h : w380327 E S) : lift E S q * lift E S q' = lift E S (q * q') := ext_iff_mulVec.2 fun v => by
  rw [← mulVec_mulVec, w332363, h.w278577, w332363, w332363, ← mulVec_mulVec, add_sub_cancel_left]
theorem w380327.w550650 (h : w380327 E S) (a : w954675 s.H.L q) : w954675 D.L (lift E S q) := fun b => ext_iff_mulVec.2 fun v => by
  simp only [← mulVec_mulVec, w332363, w512220, w550753, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, h.as, h.w537118, h.w986238,
    h.w410163, a.w059037]
  abel
theorem w380327.w601178 (h : w380327 E S) (f : w938593 s.H.L (v130047 s) (v130047 s - E *ᵥ v337716 y)) (m : y ∈ D.X) (a : w954675 s.H.L q) (e : q * q' = 1) :
    x ∈ D.X ∧ w933418.Frame s.s x (q' * E) ↔ N.w165337 D (lift E S q) y x := and_congr_right fun k => by
  have e' := mul_eq_one_comm.1 e
  have h' := h.v905798 (a.v308409 e) e'
  have c : ∀ z, q *ᵥ q' *ᵥ z = z := fun z => by rw [mulVec_mulVec, e, one_mulVec]
  rw [w670917 k, and_iff_right ⟨_, h'⟩, w957593]
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have := congrArg (S *ᵥ ·) (a.up e ((u.w118672 w854941.1 (h'.w246440 k) _).1 (f.v121055 u)))
    simp only [← mulVec_mulVec, c, ← (h.w566160 _ _).1, sub_sub_sub_cancel_left] at this
    rwa [mulVec_sub q, c, mulVec_sub S, h.w302158 k, ← add_zero (S *ᵥ _), ← sub_self (v337716 y), ← congrArg (v337716 y - ·) (h.w302158 m),
      ← w332363] at this
  · have := (a.v308409 e).up e' ((h.w440131 _ _).1.symm.trans (congrArg (E *ᵥ ·) u))
    rw [mulVec_sub, h.w278577, mulVec_sub, mulVec_mulVec _ q' q, e', one_mulVec, mulVec_mulVec] at this
    simpa only [sub_sub_sub_eq, add_sub_add_right_eq_sub, sub_add_cancel, sub_sub, add_sub_cancel] using
      f.v121055 ((f.w118672 w854941.1 (h.w246440 m) _).2 ((this.w118672 (h'.w246440 k) (h.w246440 m) _).1 this))

end w581521.w438664.Q
