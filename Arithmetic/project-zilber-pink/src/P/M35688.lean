import P.M81994
import P.M99516
import P.M59510
import P.M35156

set_option autoImplicit false
noncomputable section
namespace w175273.v074069.w574571
open Matrix Complex w581521 w581521.w234091 w581521.w234091.w236753
open w581521.L (w656176 w283727 w619373)
open w810138 (v460876 w300491 w613553 w467740 w238469 v886128 toR)
open w810138.w047994 (w231131 w545080)
open w228282 (v602622 w601501 v453658 w683382 w694113 w772616 w599178 w155687 w819929 w867821 w781981 low w419489 v599993 w769232 w982834 toC)
variable {n g r : ℕ}

def w914793 {ι κ : Type} (A : Matrix ι κ ℚ) : Prop := ∀ i j, A i j ∈ (Int.castRingHom ℚ).range
section
variable {ι κ κ' : Type} {A : Matrix ι κ ℚ} {B : Matrix κ κ' ℚ} {c : ℚ}
theorem w914793.mul [Fintype κ] (a : w914793 A) (b : w914793 B) : w914793 (A * B) := fun i j => Subring.sum_mem _ fun k _ => mul_mem (a i k) (b k j)
theorem w914793.smul (a : w914793 A) (h : c ∈ (Int.castRingHom ℚ).range) : w914793 (c • A) := fun i j => mul_mem h (a i j)
theorem w914793.v480196 (a : w914793 A) : w914793 (-A) := fun i j => neg_mem (a i j)
theorem w914793.v159054 (a : w914793 A) : w914793 Aᵀ := fun i j => a j i
theorem v138830 : w914793 (0 : Matrix ι κ ℚ) := fun _ _ => zero_mem _
theorem w617143 [DecidableEq ι] : w914793 (1 : Matrix ι ι ℚ) := fun i j => by
  rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
end
theorem w981996 {A : v460876 g ℚ} : w914793 A ↔ ∃ B, A = v886128 B := ⟨fun h => by
  choose B e using fun i j => RingHom.mem_range.1 (h i j)
  exact ⟨of B, Matrix.ext fun i j => (e i j).symm⟩, fun ⟨B, e⟩ i j => ⟨B i j, by rw [e]; rfl⟩⟩
theorem w148712 (K : Type) [Field K] : (J (Fin g) ℤ).map (Int.castRingHom K) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem w796129 : w914793 (J (Fin g) ℚ) := w981996.2 ⟨_, (w148712 ℚ).symm⟩
theorem w423205 {a v v' S c d} (ha : w914793 a) (w573381 : w914793 v) (hv' : w914793 v') (hS : w914793 S) (hc : w914793 c) (hd : w914793 d) :
    w914793 (w683382 a v v' S c d : v460876 (g + r) ℚ) := fun i j => by
  obtain ⟨i, rfl⟩ := (w694113 g r).surjective i
  obtain ⟨j, rfl⟩ := (w694113 g r).surjective j
  simp only [w683382, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i | i <;> rcases j with j | j | j
  exacts [ha _ _, zero_mem _, w573381 _ _, hv' _ _, hc _ _, hS _ _, zero_mem _, zero_mem _, hd _ _]
theorem w870319 {c : ℚ} {v : w772616 g r ℚ} (h : c ∈ (Int.castRingHom ℚ).range) (w573381 : w914793 v) : w914793 (v602622 c 0 v 0) :=
  w423205 v138830 w573381 (w573381.v159054.mul w796129).v480196 v138830 (w617143.smul (neg_mem h)) (w617143.smul h)
section
variable (K : Type) [Field K] [CharZero K]
theorem w025902 {β : w467740 (g + r)} : w419489 β ↔ ∀ j, β.1.map (Int.cast : ℤ → K) *ᵥ low K g j = low K g j :=
  forall_congr' fun j => by
    simp only [low, mulVec_single_one, funext_iff, col_apply, map_apply, Pi.single_apply]
    refine forall_congr' fun i => ?_
    split_ifs <;> norm_cast
theorem w621389 {B : v460876 g ℤ} : B ∈ symplecticGroup (Fin g) ℤ ↔ B.map (Int.cast : ℤ → K) ∈ symplecticGroup (Fin g) K := by
  rw [SymplecticGroup.mem_iff', SymplecticGroup.mem_iff', ← w148712 K, ← (Matrix.map_injective (f := Int.castRingHom K) Int.cast_injective).eq_iff]
  simp only [Matrix.map_mul]
  rfl
end

theorem conj (l1 : w810138.v804937) (w079641 : w810138.v972529) (M : w819929) (M2 : w867821) (w882884 : w781981) {φ : v460876 (g + r) ℚ →ₗ[ℚ] v460876 (g + r) ℚ} (h : w954675 φ)
    (i0 : ∀ A, w155687 A → φ A = 0 → A = 0) (w174531 : ∀ A, w155687 A → w914793 A → w914793 (φ A)) (w187560 : ∃ B, w914793 B ∧ φ (v599993 g r) = v599993 g r + (2 : ℚ) • B)
    (w293545 : ∀ T ∈ w982834 g r, ∀ A, w155687 A → w228282.w779923 T = toC A → ∃ T' ∈ w982834 g r, w228282.w779923 T' = toC (φ A)) :
    ∃ β : w467740 (g + r), w419489 β ∧ ∀ A, w155687 A → φ A * v886128 β.1 = v886128 β.1 * A := by
  rcases r with _ | r
  · have w530770 : ∀ A : v460876 (g + 0) ℚ, w238469 A → w155687 A := fun A a => ⟨a, 0, fun j => j.elim0⟩
    have pu : ∀ A : v460876 (g + 0) ℂ, w769232 A = A := fun A => by ext (i | i) (j | j) <;> rfl
    have gc : ∀ T ∈ w982834 g 0, w228282.w779923 T = w228282.v708981 (w810138.w040329 T) := fun T t => (pu _).symm.trans
      ((congrArg w769232 (w882884 g 0 T t).2.2.1).trans ((M g 0).1 ℂ _ 0 0 _ 0 _ 0 _ 0).2.2.1)
    have w022064 : ∀ A : v460876 (g + 0) ℚ, w228282.v708981 (toR A) = toC A := fun A => by ext; simp [w228282.v708981, toR, toC]
    obtain ⟨β, e⟩ := w236753.v668078 l1 w079641 φ (fun A a => (h.par A (w530770 A a)).1) (fun A B a b => h.w059037 A B (w530770 A a) (w530770 B b))
      (fun B b => (h.w020667 B (w530770 B b)).imp fun A a => ⟨a.1.1, a.2⟩) (fun A a => i0 A (w530770 A a)) (fun Y ⟨y, τ, t, e⟩ => by
        obtain ⟨T, t', e'⟩ := w293545 τ ⟨t.1, t⟩ Y (w530770 Y y) (by rw [gc τ ⟨t.1, t⟩, e, w022064])
        rw [gc T t', ← w022064] at e'
        exact ⟨(h.par Y (w530770 Y y)).1, T, t'.2, Matrix.map_injective ofReal_injective e'⟩)
      fun A a => w981996.1 (w174531 _ (w530770 _ (w666946 (Int.castRingHom ℚ) a)) (w981996.2 ⟨A, rfl⟩))
    exact ⟨β, fun j => j.elim0, fun A a => e A a.1⟩
  obtain ⟨γ, s, b, S, q, e, w573381, H⟩ := w641148 M 0 h M2
  obtain ⟨B, w332852, eB⟩ := w187560
  have w275626 : w914793 γ := fun i k => by
    have := congrFun₂ (w573381 (single k 0 1)) i 0
    rw [mul_single_apply_same, mul_one] at this
    exact this ▸ w174531 _ (P M 0 _ v356608 isSymm_zero) (w870319 (zero_mem _) fun i j => by
      rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) _ _
  obtain rfl : b = (2 : ℚ) • w165243 B := by simpa [v599993, w779836] using congrArg w165243 (e.symm.trans eB)
  obtain rfl : S = (2 : ℚ) • pS B := by simpa [v599993, w684772] using congrArg pS (e.symm.trans eB)
  have w011396 : w914793 (w165243 B) := fun _ _ => w332852 _ _
  have w965372 := w011396.smul (c := 2) ⟨2, rfl⟩
  obtain ⟨β, eβ⟩ := w981996.1 (show w914793 (v453658 γ ((2 : ℚ) • w165243 B) ((2 : ℚ)⁻¹ • (2 : ℚ) • pS B)) from
    w423205 w275626 w965372 ((w965372.v159054.mul w796129).mul w275626).v480196 (by
      rw [Matrix.mul_smul, inv_smul_smul₀ two_ne_zero, inv_smul_smul₀ two_ne_zero]
      exact fun i j => sub_mem (w332852 _ _) ((w965372.v159054.mul w796129).mul w011396 i j)) w617143 w617143)
  obtain ⟨p1, p2⟩ := (((M2 g (r + 1)).1 ℚ).1 _).2 ⟨γ, s, _, _, q.smul _, eβ.symm⟩
  exact ⟨⟨β, (w621389 ℚ).2 p1⟩, (w025902 ℚ).2 p2, eβ ▸ H⟩

variable {𝔲 : w228282.Sub r} {D : w194980 n} {ρ : w295602 n ℚ →ₗ[ℚ] v460876 (g + r) ℚ} {β β' : w467740 (g + r)} {a a' : w427199 n ℤ}
section
variable (K : Type) [Field K] [CharZero K]
theorem w304101 (x : w295602 n ℚ) : v857391 ρ K (v508012 K x) = (ρ x).map Rat.cast := by
  have : ρ x = ∑ i, x i • ρ (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [map_sum, map_smul]
  rw [this]
  ext i j
  simp [v857391, Fintype.linearCombination_apply, Matrix.sum_apply, v508012]
theorem w200560 (a : w427199 n ℤ) (x : w295602 n ℚ) : v508012 K (a.map Int.cast *ᵥ x) = a.map Int.cast *ᵥ v508012 K x :=
  funext fun i => by simp [v508012, mulVec, dotProduct]
theorem w523582 (x y : w295602 n ℚ) : v508012 K (ad D.L ℚ x *ᵥ y) = ad D.L K (v508012 K x) *ᵥ v508012 K y :=
  funext fun i => ((Rat.castHom K).map_mulVec _ y i).trans (by rw [S.w600122]; rfl)
theorem v722287 : Function.Injective (v508012 K : w295602 n ℚ → _) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
omit [CharZero K] in
theorem v072991 {f : w295602 n K →ₗ[K] v460876 g K} {a : w427199 n K} {p : v460876 g K} (h : ∀ i, f (a *ᵥ Pi.single i 1) * p = p * f (Pi.single i 1))
    (x : w295602 n K) : f (a *ᵥ x) * p = p * f x := by
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, h]
end
theorem w932347 (a : w427199 n ℤ) (b : w295602 n ℤ) : w684624 (a *ᵥ b) = a.map Int.cast *ᵥ w684624 b := funext fun i => by simp [w684624, mulVec, dotProduct]
variable (ρ) in
def w287700 (β : w467740 (g + r)) (a : w427199 n ℤ) : Prop := ∀ x, ρ (a.map Int.cast *ᵥ x) * v886128 β.1 = v886128 β.1 * ρ x
theorem w287700.mul (h : w287700 ρ β a) (h' : w287700 ρ β' a') : w287700 ρ (β * β') (a * a') := fun x => by
  rw [show (a * a').map (Int.cast : ℤ → ℚ) = a.map Int.cast * a'.map Int.cast from Matrix.map_mul (f := Int.castRingHom ℚ),
    ← mulVec_mulVec, show v886128 (β * β').1 = v886128 β.1 * v886128 β'.1 from w231131 _ _, ← mul_assoc, h, mul_assoc, h', mul_assoc]
theorem w136914 (β : w467740 g) : v886128 β.1 * v886128 (β⁻¹).1 = 1 ∧ v886128 (β⁻¹).1 * v886128 β.1 = 1 :=
  ⟨(w231131 _ _).symm.trans ((congrArg (v886128 ·.1) (mul_inv_cancel β)).trans w545080),
    (w231131 _ _).symm.trans ((congrArg (v886128 ·.1) (inv_mul_cancel β)).trans w545080)⟩
theorem w287700.v308409 {γ : w473129 n} (h : w287700 ρ β γ.1) : w287700 ρ β⁻¹ (γ⁻¹).1 := fun x => by
  have := h (w656176 ℚ γ⁻¹ *ᵥ x)
  rw [mulVec_mulVec, (w619373 γ).1, one_mulVec] at this
  rw [← one_mul (ρ _ * _), ← (w136914 β).2, mul_assoc, ← mul_assoc (v886128 β.1), ← this, mul_assoc, (w136914 β).1, mul_one]
theorem w286238 : w287700 ρ 1 a ↔ ∀ x, ρ (a.map Int.cast *ᵥ x) = ρ x := forall_congr' fun x => by
  rw [show v886128 (1 : w467740 (g + r)).1 = 1 from w545080, mul_one, one_mul]
theorem w287700.ad (K : Type) [Field K] [CharZero K] (p : w419489 β) (h : w287700 ρ β a) : w691908 ρ K (β.1.map Int.cast) (a.map Int.cast) :=
  ⟨(w621389 K).1 β.2, (w025902 K).1 p, v072991 K fun i => by
    have := congrArg (·.map (Rat.castHom K)) (h (Pi.single i 1))
    simp only [Matrix.map_mul] at this
    rw [show (Pi.single i 1 : w295602 n K) = v508012 K (Pi.single i 1) from funext fun j => by by_cases e : j = i <;> simp [v508012, e],
      ← w200560, w304101, w304101, show β.1.map (Int.cast : ℤ → K) = (v886128 β.1).map (Rat.castHom K) by ext; simp [v886128]]
    exact this⟩
theorem w698713 (Q : w497977 𝔲 D ρ) (p : w419489 β) (p' : w419489 β⁻¹) : ∃ a, w287700 ρ β a := by
  have s : (v886128 (β⁻¹).1)ᵀ * J _ ℚ * v886128 (β⁻¹).1 = J _ ℚ := SymplecticGroup.mem_iff'.1 ((w621389 ℚ).1 (β⁻¹).2)
  have s1 : J _ ℚ * v886128 β.1 = (v886128 (β⁻¹).1)ᵀ * J _ ℚ := by rw [← s, mul_assoc, (w136914 β).2, mul_one, s]
  have s2 : (v886128 β.1)ᵀ * J _ ℚ = J _ ℚ * v886128 (β⁻¹).1 := by
    have := congrArg transpose s1
    rwa [transpose_mul, transpose_mul, transpose_transpose, J_transpose, mul_neg, neg_mul, neg_inj] at this
  have : ∀ i, ∃ b, ρ (w684624 b) = v886128 β.1 * ρ (Pi.single i 1) * v886128 (β⁻¹).1 := fun i => by
    obtain ⟨B, eB⟩ := (Q.int (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [w684624, e]⟩
    obtain ⟨u, c, v⟩ := (Q.w370625 _).2 ⟨Pi.single i 1, rfl⟩
    obtain ⟨x, e⟩ := (Q.w370625 (v886128 β.1 * ρ (Pi.single i 1) * v886128 (β⁻¹).1)).1 ⟨by
      rw [w238469, transpose_mul, transpose_mul, mul_assoc, mul_assoc, s2, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), s1,
        ← mul_assoc _ (J _ ℚ), mul_assoc _ (J _ ℚ) (ρ _), mul_assoc _ (J _ ℚ * _), ← mul_add, ← add_mul, u, zero_mul, mul_zero], c, fun j => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show v886128 (β⁻¹).1 *ᵥ _ = _ from (w025902 ℚ).1 p' j, v, mulVec_smul,
        show v886128 β.1 *ᵥ _ = _ from (w025902 ℚ).1 p j]⟩
    obtain ⟨b, rfl⟩ := (Q.int x).2 ⟨β.1 * B * (β⁻¹).1, by rw [e, eB, w231131, w231131]⟩
    exact ⟨b, e⟩
  choose b hb using this
  refine ⟨(of b)ᵀ, v072991 ℚ fun i => ?_⟩
  rw [mulVec_single_one]
  change ρ (w684624 (b i)) * _ = _
  rw [hb, mul_assoc, (w136914 β).2, mul_one]
theorem w126960 (M2 : w867821) (Q : w497977 𝔲 D ρ) (β : w467740 (g + r)) (p : w419489 β) : ∃ γ : w473129 n, w287700 ρ β γ.1 := by
  obtain ⟨G, hG⟩ := (M2 g r).2.1
  have p' := (hG _).1 (G.inv_mem ((hG β).2 p))
  obtain ⟨a, h⟩ := w698713 Q p p'
  obtain ⟨a', h'⟩ := w698713 Q p' (by rwa [inv_inv])
  have e : a * a' = 1 := Matrix.map_injective (Int.cast_injective (α := ℚ)) (w604243 fun x => by
    have := h.mul h'
    rw [mul_inv_cancel, w286238] at this
    simpa using Q.inj (this x))
  exact ⟨⟨a, a', e, mul_eq_one_comm.1 e⟩, h⟩
theorem w557200 (l1 : w810138.v804937) (w079641 : w810138.v972529) (M : w819929) (M2 : w867821) (w882884 : w781981) (Q : w497977 𝔲 D ρ) {μ₀} (pt : ∀ μ, μ ∈ v202846 D μ₀ ↔ ∃ T, w588642 ρ T μ)
    {δ : w473129 n} (h : w323984 D μ₀ (w656176 ℝ δ)) {z} (hz : w656176 ℚ δ *ᵥ D.w = D.w + (2 : ℚ) • w684624 z) : ∃ β, w419489 β ∧ w287700 ρ β δ.1 := by
  obtain ⟨l, hl⟩ := ρ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Q.inj)
  obtain ⟨φ, e⟩ : ∃ φ : v460876 (g + r) ℚ →ₗ[ℚ] v460876 (g + r) ℚ, ∀ x, φ (ρ x) = ρ (w656176 ℚ δ *ᵥ x) :=
    ⟨ρ ∘ₗ (w656176 ℚ δ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => ρ (w656176 ℚ δ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  have pr : ∀ x, w155687 (ρ x) := fun x => (Q.w370625 _).2 ⟨x, rfl⟩
  have w399631 : (2 * I : ℂ) ≠ 0 := by simp
  refine (conj l1 w079641 M M2 w882884 (φ := φ) ⟨fun A s => ?_, fun A B s s' => ?_, fun A s => ?_, fun S q => ?fx⟩ (fun A s z => ?_) (fun A s z => ?_)
    ⟨-ρ (w684624 z), (w981996.2 ((Q.int _).1 ⟨z, rfl⟩)).v480196, by
      rw [← neg_neg (v599993 g r), ← Q.w, map_neg, e, hz, map_add, map_smul, neg_add, smul_neg]⟩
    fun T t A s c => ?_).imp fun β q => ⟨q.1, fun x => (congrArg (· * _) (e x).symm).trans (q.2 _ (pr x))⟩
  case fx =>
    obtain ⟨x, ex⟩ := (Q.w370625 _).1 (P M 0 0 v356608 q)
    have : ad D.L ℚ D.w *ᵥ x = (2 : ℚ) • x := Q.inj (by
      rw [Q.w059037, Q.w, map_smul, ex, neg_mul, mul_neg, neg_sub_neg, v599993, w583709 M v356608, smul M]; simp [w755547])
    rw [← ex, e, v722287 ℝ ((w200560 ℝ _ x).trans (h.2.2.1 _ (show ad D.L ℝ _ *ᵥ _ = _ by
      rw [← w523582, this]; ext; simp [v508012])))]
  all_goals obtain ⟨x, rfl⟩ := (Q.w370625 _).1 s
  · exact e x ▸ pr _
  · obtain ⟨y, rfl⟩ := (Q.w370625 _).1 s'
    rw [← Q.w059037, e, e, e, ← Q.w059037]
    refine congrArg ρ (v722287 ℝ ?_)
    rw [w200560, w523582, w523582, w200560, w200560, mulVec_mulVec, h.2.1, mulVec_mulVec]
  · exact ⟨_, pr (w656176 ℚ δ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (w619373 δ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (w619373 δ).2, ← mulVec_mulVec, Q.inj ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero, map_zero]
  · obtain ⟨b, rfl⟩ := (Q.int x).2 (w981996.1 z)
    exact e _ ▸ w981996.2 ((Q.int _).1 ⟨_, (w932347 _ b).symm⟩)
  · obtain ⟨T', t', c'⟩ := (pt _).1 (h.2.2.2.le ⟨(2 * I : ℂ)⁻¹ • v508012 ℂ x, (pt _).2 ⟨T, t, by
      rw [map_smul, smul_inv_smul₀ w399631, w304101]; exact c⟩, rfl⟩)
    refine ⟨T', t', ?_⟩
    beta_reduce at c'
    rw [c', e, mulVec_smul, map_smul, smul_inv_smul₀ w399631, show (w656176 ℝ δ).map ofReal = δ.1.map Int.cast by ext; simp, ← w200560, w304101]
    rfl

theorem w326661 (l1 : w810138.v804937) (w079641 : w810138.v972529) (M : w819929) (M2 : w867821) (w882884 : w781981) (w715738 : w188430) (w248306 : w924645) : w837616 := by
  rintro n g r 𝔲 D ρ T₀ μ₀ Q h₀ Λ hΛ ⟨G, hG⟩
  choose! A hA using w126960 M2 Q
  obtain ⟨w, w784294⟩ := (Q.int D.w).2 (w981996.1 (Q.w ▸ (w870319 (one_mem _) v138830).v480196))
  let t := fun k : Fin n → ZMod 2 => Classical.epsilon fun γ : w473129 n => γ ∈ S.w455416 D μ₀ ∧ (fun i => ((γ.1 *ᵥ w) i : ZMod 2)) = k
  refine ⟨⟨⟨⟨{γ | ∃ β ∈ Λ, w287700 ρ β γ.1}, fun ⟨β, b, h⟩ ⟨β', b', h'⟩ => ⟨_, Λ.mul_mem b b', h.mul h'⟩⟩,
    1, Λ.one_mem, w286238.2 fun x => by simp⟩, fun ⟨β, b, h⟩ => ⟨_, Λ.inv_mem b, h.v308409⟩⟩,
    ⟨fun γ ⟨β, b, h⟩ => (w248306 n g r 𝔲 D ρ T₀ μ₀ Q h₀).1 _ _ (h.ad ℝ (hΛ β b)), Set.image2 (fun k β => t k * A β) Set.univ G,
      Set.finite_univ.image2 _ G.finite_toSet, fun γ h => ?_⟩,
    fun γ ⟨β, b, h⟩ => ⟨β, b, h.ad ℚ (hΛ β b)⟩, fun β b => ⟨A β, ⟨β, b, hA β (hΛ β b)⟩, (hA β (hΛ β b)).ad ℚ (hΛ β b)⟩⟩
  obtain ⟨k, h1, h2⟩ : ∃ k, t k ∈ S.w455416 D μ₀ ∧ (fun i => (((t k).1 *ᵥ w) i : ZMod 2)) = fun i => ((γ.1 *ᵥ w) i : ZMod 2) :=
    ⟨_, Classical.epsilon_spec (p := fun γ' : w473129 n => γ' ∈ S.w455416 D μ₀ ∧ (fun i => ((γ'.1 *ᵥ w) i : ZMod 2)) = _) ⟨γ, h, rfl⟩⟩
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).1 (congrFun h2 i)
  have e : w656176 ℚ γ *ᵥ w684624 w = w656176 ℚ (t k) *ᵥ w684624 w + (2 : ℚ) • w684624 z := by
    rw [← w932347, ← w932347]
    funext i
    simp only [w684624, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact_mod_cast eq_add_of_sub_eq' (hz i)
  obtain ⟨β, p, q⟩ := w557200 l1 w079641 M M2 w882884 Q (w715738 n g r 𝔲 D ρ T₀ μ₀ Q h₀).2 ((S.w455416 D μ₀).mul_mem ((S.w455416 D μ₀).inv_mem h1) h)
    (z := ((t k)⁻¹).1 *ᵥ z) (by
      rw [w784294, w283727, ← mulVec_mulVec, e, mulVec_add, mulVec_mulVec, (w619373 _).2, one_mulVec, mulVec_smul, w932347])
  obtain ⟨β', b, p', m⟩ := hG β p
  refine ⟨_, ⟨k, trivial, β', b, rfl⟩, _, m, ?_⟩
  rw [_root_.mul_inv_rev, mul_assoc]
  exact (hA β' p').v308409.mul q
theorem w365333 (a : w481439) : w188430 → w924645 → w837616 := w326661 a.G.f.w079153 a.G.f.w586532 a.l.w057649 a.l.w051665 a.l.w751528
end w175273.v074069.w574571
