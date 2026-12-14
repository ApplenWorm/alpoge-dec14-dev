module
public import P.M71635
public import P.M13325
public import P.M03099

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private structure w381591 (κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop where
  det : ∀ X, (κ X).det = X.det
  pair : ∀ X Y, w624301 (κ X) (κ Y) = w624301 X Y
  smul : ∀ (k : ZMod p) X, κ (k • X) = k • κ X

private theorem w381591.trans {σ κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : w381591 σ) (hκ : w381591 κ) : w381591 (σ.trans κ) :=
  ⟨fun X => by simp [hκ.det, hσ.det], fun X Y => by simp [hκ.pair, hσ.pair],
    fun k X => by simp [hκ.smul, hσ.smul]⟩

private theorem w381591.symm {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hσ : w381591 σ) : w381591 σ.symm :=
  ⟨fun X => by rw [← hσ.det, Equiv.apply_symm_apply],
    fun X Y => by rw [← hσ.pair, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
    fun k X => σ.injective (by rw [hσ.smul, Equiv.apply_symm_apply, Equiv.apply_symm_apply])⟩

private theorem w381591.v257364 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : w381591 κ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : κ X = 0 ↔ X = 0 := by
  have h0 : κ 0 = 0 := by simpa using hκ.smul 0 0
  exact ⟨fun h => κ.injective (h.trans h0.symm), fun h => h ▸ h0⟩

private theorem w381591.w131281 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : w381591 κ) (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    w050344 (κ ψ) (κ X) m = w050344 ψ X m := by
  simp only [w050344, hκ.pair, ← hκ.smul, κ.injective.eq_iff]

private theorem w381591.w599288 {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}
    (hκ : w381591 κ) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (w624301 (κ X) Y) * f Y =
      ∑ Y, ZMod.stdAddChar (w624301 X Y) * f (κ Y) := by
  rw [← Equiv.sum_comp κ]
  simp only [hκ.pair]

private theorem w069847 {a b : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hab : a.det * b.det = 1) :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), w381591 σ ∧ ∀ X, σ X = a * X * b := by
  have ha : IsUnit a.det := IsUnit.of_mul_eq_one _ hab
  have hb : IsUnit b.det := IsUnit.of_mul_eq_one_right _ hab
  refine ⟨⟨fun X => a * X * b, fun X => a⁻¹ * X * b⁻¹, fun X => ?_, fun X => ?_⟩,
    ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp only [mul_assoc, mul_nonsing_inv _ hb, mul_one, nonsing_inv_mul_cancel_left _ _ ha]
  · simp only [mul_assoc, nonsing_inv_mul _ hb, mul_one, mul_nonsing_inv_cancel_left _ _ ha]
  · change (a * X * b).det = X.det
    rw [det_mul, det_mul]
    linear_combination X.det * hab
  · change w624301 (a * X * b) (a * Y * b) = w624301 X Y
    rw [← one_mul (w624301 X Y), ← hab]
    simp only [w624301, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp

private theorem w783816 :
    ∃ σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p)), w381591 σ ∧ ∀ X, σ X = X.adjugate := by
  have hinv : Function.Involutive fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  refine ⟨hinv.toPerm _, ⟨fun X => ?_, fun X Y => ?_, fun k X => ?_⟩, fun X => rfl⟩
  · simp [det_adjugate]
  · change w624301 X.adjugate Y.adjugate = w624301 X Y
    simp only [w624301, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
      of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
    ring
  · simp [adjugate_smul]

open Classical in
private noncomputable def w362244 (w652736 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset (Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))) :=
  Finset.univ.filter fun κ => w381591 κ ∧ κ ψ = w652736

private theorem w820544 {w652736 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {κ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} :
    κ ∈ w362244 w652736 ψ ↔ w381591 κ ∧ κ ψ = w652736 := by
  simp [w362244]

private theorem w866794 {R : Type*} [AddCommMonoid R]
    {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))} (hσ : w381591 σ)
    (w652736 ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : Matrix (Fin 2) (Fin 2) (ZMod p) → R) :
    ∑ κ ∈ w362244 w652736 (σ ψ), f (κ (σ X)) = ∑ κ ∈ w362244 w652736 ψ, f (κ X) := by
  refine Finset.sum_nbij' (fun κ => σ.trans κ) (fun κ => σ.symm.trans κ) (fun κ hκ => ?_)
    (fun κ hκ => ?_) (fun κ _ => ?_) (fun κ _ => ?_) (fun κ _ => rfl)
  · rw [w820544] at hκ ⊢
    exact ⟨hσ.trans hκ.1, hκ.2⟩
  · rw [w820544] at hκ ⊢
    exact ⟨hσ.symm.trans hκ.1, by simpa using hκ.2⟩
  · ext1 X
    simp
  · ext1 X
    simp

private theorem w988926 {w652736 ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h₀ : w652736.det ≠ 0)
    (h : ψ.det = w652736.det) : (w362244 w652736 ψ).card = (w362244 w652736 w652736).card := by
  have hu : IsUnit w652736.det := isUnit_iff_ne_zero.2 h₀
  obtain ⟨σ, hσ, w938694⟩ := w069847 (a := ψ * w652736⁻¹) (b := 1) (by
    rw [det_one, mul_one, det_mul, h, ← det_mul, mul_nonsing_inv _ hu, det_one])
  have e : σ w652736 = ψ := by rw [w938694, mul_one, nonsing_inv_mul_cancel_right _ _ hu]
  have := w866794 hσ w652736 w652736 0 fun _ => (1 : ℕ)
  rw [e] at this
  simpa using this

private theorem w885822 (w652736 : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    0 < (w362244 w652736 w652736).card :=
  Finset.card_pos.2 ⟨Equiv.refl _, w820544.2
    ⟨⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, rfl⟩⟩

private theorem w672182 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

private theorem w016627.w601628 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A M : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : w016627 F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : w016627 F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, w800715, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (w672182 (a := fun m => c m X) hq M w800715).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (w672182 (a := fun m => c m X) hq A fun m => hM m X).1 h1

open Classical in
private theorem w514343 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (i m : ℕ) :
    w753086 ψ i (m, X) = if w816173 i = m ∧ w499150 ψ i X then 1 else 0 := by
  simp only [w753086, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases h : w816173 i = m <;> simp [h]

private theorem w983337 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (m : ℕ) :
    w641840 ψ (m, X) = if m = 0 then
      (if X.det = 0 ∧ w624301 X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0) else 0 := by
  simp only [w641840, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Prod.mk.injEq]
  rcases eq_or_ne m 0 with rfl | h
  · simp [eq_comm (a := (0 : Matrix (Fin 2) (Fin 2) (ZMod p)))]
  · simp [h, h.symm]

open Classical in
private theorem w671880 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) (n : ℕ) (w : ℕ → ℚ) (m : ℕ) :
    w730290 ψ n w (m, X) = w641840 ψ (m, X) +
      ∑ i ∈ Finset.range n, if w816173 i = m ∧ w499150 ψ i X then w i else 0 := by
  simp [w730290, w514343]

open Classical in
private theorem w380112 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (hm : 0 < m)
    (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    w050344 ψ X m = ∑ i ∈ Finset.range (3 * M),
      if w816173 i = m ∧ w499150 ψ i X then w606159 p i else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [← Finset.sum_subset (s₁ := {3 * k, 3 * k + 1, 3 * k + 2})]
  · have e0 : w816173 (3 * k) = k + 1 := by unfold w816173; omega
    have e1 : w816173 (3 * k + 1) = k + 1 := by unfold w816173; omega
    have e2 : w816173 (3 * k + 2) = k + 1 := by unfold w816173; omega
    have m0 : 3 * k % 3 = 0 := by omega
    have m1 : (3 * k + 1) % 3 = 1 := by omega
    have w066881 : (3 * k + 2) % 3 = 2 := by omega
    rw [Finset.sum_insert (by simp), Finset.sum_pair (by simp)]
    simp only [w499150, w606159, w050344, e0, e1, e2, m0, m1, w066881, hX]
    by_cases h0 : X = 0
    · subst h0
      have : ∃ k : ZMod p, (0 : Matrix (Fin 2) (Fin 2) (ZMod p)) = k • ψ := ⟨0, by simp⟩
      simp [this, w624301]
    · simp [h0]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
    omega
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [ite_eq_right]
    unfold w816173
    omega

private theorem w800565 {ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)} {M m : ℕ} {w : ℕ → ℚ}
    (hw : ∀ i < 3 * M, w606159 p i / 2 ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ 2 * w606159 p i)
    (hm : 0 < m) (hM : m ≤ M) (hX : (m : ZMod p) = X.det) :
    w050344 ψ X m / 2 ≤ (w730290 ψ (3 * M) w (m, X) : ℝ) ∧
      (w730290 ψ (3 * M) w (m, X) : ℝ) ≤ 2 * w050344 ψ X m := by
  rw [w380112 ψ X hm hM hX, w671880, w983337, ite_eq_right hm.ne', zero_add,
    Finset.sum_div, Finset.mul_sum]
  push_cast
  constructor <;> refine Finset.sum_le_sum fun i hi => ?_ <;> split_ifs
  · exact (hw i (Finset.mem_range.1 hi)).1
  · simp
  · exact (hw i (Finset.mem_range.1 hi)).2
  · simp

private theorem w007280 (ψ X : Matrix (Fin 2) (Fin 2) (ZMod p)) {M m : ℕ} (w : ℕ → ℚ)
    (hM : M < m) : w730290 ψ (3 * M) w (m, X) = 0 := by
  rw [w671880, w983337, ite_eq_right (by omega), zero_add]
  refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
  have := Finset.mem_range.1 hi
  unfold w816173
  omega

private theorem w340773 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) {X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (n : ℕ) (w : ℕ → ℚ) (hX : X.det = 0) :
    w730290 ψ n w (0, X) = (if w624301 X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0) := by
  simp [w671880, w983337, hX, w816173]

theorem w795115 {t : ZMod p} (ht : t ≠ 0)
    (hp : 1000 ≤ p) {M₀ : ℕ} (hM : p ^ 2 ≤ M₀) {w' : ℕ → ℚ}
    (hw' : ∀ i < 3 * M₀, w606159 p i / 2 ≤ (w' i : ℝ) ∧ (w' i : ℝ) ≤ 2 * w606159 p i)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : w935269 F)
    (hP : w288755 F (w730290 (w383697 t) (3 * M₀) w')) :
    ∃ N₀ c F', w778826 t N₀ M₀ c F' := by
  obtain ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩ := hF
  obtain ⟨A', c', hc', w860387⟩ := hP
  obtain rfl := hc.v525716 hc'
  choose z hz using hq
  have w385885 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have w100591 : ∀ m X, (z m X : ℂ) = d * c m X := fun m X => by rw [hz]; field_simp
  have w138866 : ∀ (m : ℕ) X, (z (-(m : ℤ)) X : ℚ) = d * w730290 (w383697 t) (3 * M₀) w' (m, X) :=
    fun m X => by
      have := w100591 (-(m : ℤ)) X
      rw [w860387] at this
      exact_mod_cast this
  have w333658 : ∀ m X, c m X = 0 → z m X = 0 := fun m X h => by
    have := w100591 m X
    rw [h, mul_zero] at this
    exact_mod_cast this
  have hcM : w016627 F M₀ c := hc.w601628 fun m X hm => by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [w860387, w007280 _ _ _ (by omega), Rat.cast_zero]
  have w557112 : (w383697 t).det = t := by simp [w383697, det_fin_two]
  have hinv : ∀ {σ : Equiv.Perm (Matrix (Fin 2) (Fin 2) (ZMod p))}, w381591 σ → ∀ ψ m X,
      (2 * p : ℤ) * ∑ κ ∈ w362244 (w383697 t) (σ ψ), z m (κ (σ X)) =
        (2 * p : ℤ) * ∑ κ ∈ w362244 (w383697 t) ψ, z m (κ X) := fun hσ ψ m X => by
    rw [w866794 hσ]
  refine ⟨2 * p * d * (w362244 (w383697 t) (w383697 t)).card,
    fun ψ m X => (2 * p : ℤ) * ∑ κ ∈ w362244 (w383697 t) ψ, z m (κ X),
    fun ψ X τ => 2 * p * d * ∑ κ ∈ w362244 (w383697 t) ψ, F (κ X) τ,
    Nat.mul_pos (Nat.mul_pos (by omega) hd) (w885822 _), hM, fun ψ hψ => ?_⟩
  rw [← w988926 (ψ := ψ) (by rwa [w557112]) (by rw [w557112, hψ])]
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX => ?_, fun m X hm hmM hX => ?_,
    fun g h m X => ?_, fun m X => ?_, fun u m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := w362244 (w383697 t) ψ) fun κ _ => (hcM (κ X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := w362244 (w383697 t) ψ) fun κ _ => (hcM (κ X)).1.2 τ).mul_left
      (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [w100591, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ ∈ w362244 (w383697 t) ψ, F (κ X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (w624301 X Y) * F (κ Y) τ) := fun κ hκ => by
      rw [hS, w390277, (w820544.1 hκ).1.w599288, Finset.mul_sum]
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ _ => w333658 _ _ ((hcM (κ X)).2.1 m hm), mul_zero]
  · beta_reduce
    rw [Finset.sum_eq_zero fun κ hκ => w333658 _ _
      ((hcM (κ X)).2.2 m (by rwa [(w820544.1 hκ).1.det])), mul_zero]
  · have e : ∀ κ ∈ w362244 (w383697 t) ψ, z 0 (κ X) =
        d * ((if w624301 X ψ = 0 then 1 else 0) + (if X = 0 then 1 else 0)) := fun κ hκ => by
      obtain ⟨hκ, w215385⟩ := w820544.1 hκ
      have := w138866 0 (κ X)
      rw [w340773 _ _ _ (by rwa [hκ.det]), ← w215385, hκ.pair] at this
      simp only [hκ.v257364] at this
      apply Int.cast_injective (α := ℚ)
      simpa using this
    beta_reduce
    rw [Finset.sum_congr rfl e, Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  · have e : ∀ κ ∈ w362244 (w383697 t) ψ, d * (w050344 ψ X m / 2) ≤ (z (-(m : ℤ)) (κ X) : ℝ) ∧
        (z (-(m : ℤ)) (κ X) : ℝ) ≤ d * (2 * w050344 ψ X m) := fun κ hκ => by
      obtain ⟨hκ, w215385⟩ := w820544.1 hκ
      have h1 : (z (-(m : ℤ)) (κ X) : ℝ) = d * (w730290 (w383697 t) (3 * M₀) w' (m, κ X) : ℝ) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) (w138866 m (κ X))
      have h2 := w800565 (ψ := w383697 t) (X := κ X) hw' hm hmM (by rwa [hκ.det])
      rw [← hκ.w131281, w215385, h1]
      exact ⟨by gcongr; exact h2.1, by gcongr; exact h2.2⟩
    have l1 := Finset.card_nsmul_le_sum _ _ _ fun κ hκ => (e κ hκ).1
    have w079641 := Finset.sum_le_card_nsmul _ _ _ fun κ hκ => (e κ hκ).2
    rw [nsmul_eq_mul] at l1 w079641
    have hp0 : (0 : ℝ) ≤ 2 * p := by positivity
    push_cast
    exact ⟨by linarith [mul_le_mul_of_nonneg_left l1 hp0],
      by linarith [mul_le_mul_of_nonneg_left w079641 hp0]⟩
  · obtain ⟨σ, hσ, e⟩ := w069847 (a := g.1) (b := h.1) (by simp)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := w783816 (p := p)
    simpa only [e] using hinv hσ ψ m X
  · obtain ⟨σ, hσ, e⟩ := w069847 (a := (u : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (b := (u⁻¹ : GL (Fin 2) (ZMod p))) (by rw [← det_mul, Units.mul_inv, det_one])
    simpa only [e] using hinv hσ ψ m X

end w387988
