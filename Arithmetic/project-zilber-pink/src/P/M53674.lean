module

public import P.M44989
public import P.M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w529903
open v746865 v747052.Sub Matrix
variable {A : v746865} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']

private theorem w536719 (e : ι ≃ κ) (y : ι → A.M.W) :
    v089970 A.M.W (w223589 ℚ e) y = fun k => y (e.symm k) := by
  funext k
  rw [w830422, Finset.sum_eq_single (e.symm k)
    (fun i _ h => by simp [w223589, Equiv.apply_eq_iff_eq_symm_apply, h]) (by simp)]
  simp [w223589]

theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (v639631 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  refine v747052.Sub.v501117.trans ⟨?_, fun h => ⟨_, h, by rw [w536719]; simp⟩⟩
  rintro ⟨y, hy, rfl⟩
  simpa [w536719] using hy
theorem w380618 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (w904492.w264436 U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 :=
  w904492.w380618 U x
omit [Fintype ι] [Fintype ι'] in
theorem w537788 {W : Type} (x : ι ⊕ ι' → W) :
    Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | i) <;> rfl
abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := v639631 (Equiv.sumComm ι ι') X

theorem w231894 (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (w550236 S S') = w550236 S' S := by
  ext x
  simp only [swap, w805911, w509559]
  exact and_comm
theorem w417960 (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥) =
      w550236 S' S ⊓ v747052.Sub.v663963 (fromCols t' t) ⊥ := by
  ext x
  simp only [swap, w805911, v105341, Submodule.mem_inf, w509559, v205885, v254729,
    Submodule.mem_bot, w015096]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃⟩ <;> exact ⟨⟨h₂, h₁⟩, by rwa [add_comm]⟩
theorem w201508 {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι ℚ) :
    A.v968609 (S ⊓ v747052.Sub.v663963 t ⊥) :=
  w067405 hS (w258868 t w870049)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem w984254 {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ}
    {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : w027489 a N) (hb : w027489 b N) (hc : w027489 c N) (he : w027489 e N) :
    w027489 (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]
omit [Fintype ι] [Fintype κ] in
theorem w615834 : w027489 (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp
omit [Fintype ι] in
theorem w999214 [DecidableEq ι] : w027489 (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [Matrix.one_apply]
  split_ifs <;> simp
omit [Fintype ι] [Fintype κ] in
theorem w504825 {g : Matrix κ ι ℚ} {N : ℝ} (hg : w027489 g N) (x : ℚ) :
    w027489 (x • g) (|(x : ℝ)| * N) := fun k i => by
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)
omit [Fintype ι] [Fintype κ] in
theorem w938415 {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : w027489 g N) (h : N ≤ N') : w027489 g N' :=
  fun k i => (hg k i).trans h
theorem w380485 {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : w027489 g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ w027489 g x := by
  obtain ⟨q, hq, w419551⟩ := exists_rat_btwn hN
  by_cases w713276 : Nonempty (κ × ι)
  · obtain ⟨p, -, hp⟩ := Finset.univ.exists_max_image (fun p : κ × ι => |g p.1 p.2|)
      (Finset.univ_nonempty_iff.2 w713276)
    refine ⟨max q |g p.1 p.2|, lt_max_of_lt_left (by exact_mod_cast hq), ?_, fun k i => ?_⟩
    · push_cast
      exact max_le w419551.le (hg p.1 p.2)
    · push_cast
      exact le_max_of_le_right (by exact_mod_cast hp (k, i) (Finset.mem_univ _))
  · exact ⟨q, by exact_mod_cast hq, w419551.le, fun k i => (w713276 ⟨(k, i)⟩).elim⟩
theorem w587367 (m : ℕ) : m * Real.log 2 ≤ w894435 m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [w894435]
  unfold w894435
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) (by linarith)) (by linarith)
theorem w126189 (g : Matrix ι ι ℤ) : w522081 g ≤ w894435 (Fintype.card ι) := by
  unfold w522081 w894435
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (2 * Fintype.card ι)) fun k _ => ?_).trans
    (by rw [Finset.card_univ, nsmul_eq_mul])
  have h₁ : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  have h₂ : ∀ s : Finset ι, (1 + s.card : ℝ) ≤ 2 * Fintype.card ι := fun s => by
    have : (s.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast s.card_le_univ
    linarith
  exact Real.log_le_log (by positivity) (h₂ _)
theorem w840698 {g : Matrix κ ι ℚ} (hg : w027489 g 1) :
    Real.log (v232916 (w394675 g)) ≤ Real.log (w997575 g) := by
  have hle : v232916 (w394675 g) ≤ w997575 g := Finset.sup_le fun p _ => by
    have e : ((w394675 g p.1 p.2 : ℤ) : ℝ) = w997575 g * g p.1 p.2 := by
      exact_mod_cast congrFun (congrFun (w841073 g) p.1) p.2
    have : (((w394675 g p.1 p.2).natAbs : ℕ) : ℝ) ≤ w997575 g := by
      rw [Nat.cast_natAbs, Int.cast_abs, e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg _ _)
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos (v232916 (w394675 g)) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hle)
variable (d : v622112 A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem w907960 [DecidableEq ι] (hS : A.v968609 S) {g s : Matrix ι ι ℚ} (hs : s * g = 1)
    (hg : w027489 g 1) :
    d.w921249 S g ≤ w894435 (Fintype.card ι) := by
  have hc : (w997575 g : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (w270838 g).ne'
  have hu := w841073 g
  have hK : S ⊓ v747052.Sub.v663963 g ⊥ = ⊥ := eq_bot_iff.2 fun x hx => by
    have h := congrArg (v089970 A.M.W s) ((Submodule.mem_bot ℚ).1 (v205885.1 hx.2))
    rw [w240270, hs, v834731, map_zero] at h
    exact (Submodule.mem_bot ℚ).2 h
  have hinj : Function.Injective (w394675 g).mulVec := fun v w hvw => by
    have h₀ : (w394675 g).mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have h₁ : w837720 ℚ (w394675 g) *ᵥ (Int.cast ∘ (v - w)) = 0 := funext fun k => by
      have := RingHom.map_mulVec (Int.castRingHom ℚ) (w394675 g) (v - w) k
      rw [h₀, Pi.zero_apply, map_zero] at this
      exact this.symm
    rw [hu, Matrix.smul_mulVec, smul_eq_zero_iff_right hc] at h₁
    have h₂ := congrArg (s *ᵥ ·) h₁
    simp only [Matrix.mulVec_mulVec, hs, Matrix.one_mulVec, Matrix.mulVec_zero] at h₂
    funext i
    simpa [sub_eq_zero] using congrFun h₂ i
  have w102701 := d.w373349 (w394675 g) S hS hinj
  have hlg := w322504.w361357 g S
  rw [hK, w322504.w629957, add_zero] at hlg
  have w463900 := mul_le_mul_of_nonneg_left (w840698 hg) (w322504.w847496 S)
  have hrows := w126189 (w394675 g)
  rw [v622112.w921249, v622112.w907786, v746865.v569334, v746865.w373349, hu, w956577 hc.isUnit, hK,
    d.w978364, w583701 hc.isUnit, ← hlg]
  rw [v746865.w373349, hu, w583701 hc.isUnit] at w102701
  linarith
private theorem w858472 [DecidableEq ι] :
    w837720 ℚ (w179921 ι ι') = fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ) := by
  ext i (j | j)
  · by_cases h : i = j
    · subst h
      simp [w179921]
    · simp [w179921, Matrix.one_apply, h, Ne.symm h]
  · simp [w179921]
private theorem w830084 (y : ι' → A.M.W) :
    v089970 A.M.W (w837720 ℚ (w788089 ι ι')) y = Sum.elim (0 : ι → A.M.W) y := by
  funext j
  rcases j with i | k
  · simp [w830422, w788089]
  · rw [w830422, Finset.sum_eq_single k (fun k' _ h => by simp [w788089, Ne.symm h]) (by simp)]
    simp [w788089]
theorem w638775 [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.v968609 X) :
    d.w921249 X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤
      w894435 (Fintype.card ι + Fintype.card ι') := by
  have hk : v746865.v569334 (w179921 ι ι') X = w550236 ⊥ (v746865.flat X) := by
    ext x
    simp only [v746865.v569334, v746865.flat, w858472, v105341, Submodule.mem_inf, v205885, w509559,
      v254729, Submodule.mem_bot, w015096, v834731, w237600, add_zero, w830084]
    constructor
    · rintro ⟨hx, h₀⟩
      exact ⟨h₀, by rwa [← h₀, w537788]⟩
    · rintro ⟨h₀, hx⟩
      rw [← h₀, w537788] at hx
      exact ⟨hx, h₀⟩
  have w469651 := d.cut X hX
  have h₂ := w587367 (Fintype.card (ι ⊕ ι'))
  rw [Fintype.card_sum] at w469651 h₂
  rw [← w858472, d.w830389 hX, v622112.w907786, hk, d.w530411 _ _ w870049 (w258868 _ hX),
    d.w978364]
  have hs : v746865.w373349 (w179921 ι ι') X = v746865.w771921 X := rfl
  rw [hs]
  push_cast at w469651 h₂
  linarith
theorem w624187 {X : A.M.Sub (ι ⊕ ι')} (hX : A.v968609 X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.w921249 (swap X) (fromCols t' t) = d.w921249 X (fromCols t t') := by
  have h : (fromCols t t').submatrix (Equiv.refl κ).symm (Equiv.sumComm ι ι').symm =
      fromCols t' t := by
    ext k (j | j) <;> rfl
  rw [← h]
  exact d.w135930 _ _ hX _
theorem w374008 [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.v968609 X) :
    d.w921249 X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤
      w894435 (Fintype.card ι + Fintype.card ι') := by
  rw [← w624187 d hX, Nat.add_comm]
  exact w638775 d (w807091 _ hX)

theorem w617047 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℚ)
    (t' : Matrix κ ι' ℚ) (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.w921249 (w550236 S S') (fromCols t t') = d.w921249 S' t' -
      d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥)
        (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← w624187 d (w999643 hS hS'), w231894, d.w367085 hS' hS t' t h, ← w417960,
    w624187 d (w201508 (w999643 hS hS') _)]
private theorem w388083 (hS : A.v968609 S) (hS' : A.v968609 S') (t' : Matrix κ ι' ℚ) :
    d.w921249 (w550236 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.w921249 S' t' := by
  have h := d.w689042 hS hS' (0 : Matrix Empty ι ℚ) t'
  rw [d.w384732 hS (w679744 S), zero_add] at h
  rw [← h]
  refine Eq.trans ?_ (d.w135930 (Equiv.refl _) (Equiv.emptySum Empty κ) (w999643 hS hS') _)
  congr 1
  · ext x
    rw [w805911]
    rfl
theorem w077890 [DecidableEq ι'] (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.w921249 (w550236 S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  rw [w388083 d hS hS', d.w092019 hS']
theorem w381142 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.w921249 (w550236 S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← w624187 d (w999643 hS hS'), w231894, w388083 d hS' hS, d.w092019 hS]
theorem w586584 [DecidableEq ι] (hS : A.v968609 S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ v747052.Sub.v663963 (p * g) ⊥ ≤ v747052.Sub.v663963 (g - 1) ⊥) :
    d.w921249 S (p * g) = d.w921249 S g + d.w921249 (S.map g : A.M.Sub ι) p := by
  have hK := w201508 hS (p * g)
  have := d.w912273 hS p g
  rwa [d.w732075 hK h, d.w092019 hK, add_zero] at this
theorem w205119 (hS : A.v968609 S) (hS' : A.v968609 S') (t' : Matrix κ ι' ℚ) :
    d.w921249 (w550236 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.w921249 S' t' :=
  w388083 d hS hS' t'
theorem w876110 (hS : A.v968609 S) (t : Matrix κ ι ℚ) :
    d.w921249 S (fromRows t (0 : Matrix κ' ι ℚ)) = d.w921249 S t := by
  have h := d.w689042 hS (w870049 (ι := Empty)) t (0 : Matrix κ' Empty ℚ)
  rw [d.w384732 w870049 (v985778 _), add_zero] at h
  rw [← h, ← d.w135930 (Equiv.sumEmpty ι Empty).symm (Equiv.refl _) hS]
  congr 1
  · ext x
    have h₀ : (fun k : Empty => x (.inr k)) ∈ (⊥ : A.M.Sub Empty).1 :=
      (Submodule.mem_bot ℚ).2 (funext fun k => k.elim)
    rw [w805911, w509559]
    exact (and_iff_left h₀).symm
  · ext (k | k) (j | j) <;> first | exact j.elim | simp
end w529903
end w357961
