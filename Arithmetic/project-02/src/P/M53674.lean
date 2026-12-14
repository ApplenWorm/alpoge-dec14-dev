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

theorem w805911 {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} : x ∈ (v639631 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have w980621 : ∀ z : ι → A.M.W, v089970 A.M.W (w223589 ℚ e) z = fun k => z (e.symm k) := fun z =>
    w216599 e.symm _ (fun k => by simp [w223589]) (fun k i h => by simp [w223589, ← Equiv.eq_symm_apply, h]) z
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [w980621] using hz
  · exact fun h => ⟨_, h, by simp [w980621]⟩

theorem w380618 {U : ι → A.M.Sub Unit} {x : ι → A.M.W} :
    x ∈ (w904492.w264436 U).1 ↔ ∀ j, (fun _ : Unit => x j) ∈ (U j).1 := by
  rw [w904492.w264436, ← Finset.inf_univ_eq_iInf]
  refine w942522.trans (forall_congr' fun j => ?_)
  refine (forall_prop_of_true (Finset.mem_univ j)).trans (v205885.trans (iff_of_eq ?_))
  exact congrArg (· ∈ (U j).1) (w216599 (fun _ => j) _ (by simp) (fun _ i h => by simp [h]) x)

omit [Fintype ι] [Fintype ι'] in
theorem w537788 {W : Type} (x : ι ⊕ ι' → W) : Sum.elim (fun i => x (.inl i)) (fun k => x (.inr k)) = x := by
  ext (i | k) <;> rfl

abbrev swap (X : A.M.Sub (ι ⊕ ι')) : A.M.Sub (ι' ⊕ ι) := v639631 (Equiv.sumComm ι ι') X

theorem w231894 (S : A.M.Sub ι) (S' : A.M.Sub ι') : swap (w550236 S S') = w550236 S' S :=
  w998530 fun _ => by rw [w805911]; exact and_comm

theorem w417960 (S : A.M.Sub ι) (S' : A.M.Sub ι') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    swap (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥) = w550236 S' S ⊓ v747052.Sub.v663963 (fromCols t' t) ⊥ :=
  w998530 fun _ => by
    simp only [w805911, v695908, w509559, v205885, w015096, Equiv.sumComm_apply, Sum.swap_inl,
      Sum.swap_inr]
    rw [add_comm, and_comm (a := _ ∈ S.1)]

theorem w201508 {S : A.M.Sub ι} (hS : A.v968609 S) (t : Matrix κ ι ℚ) : A.v968609 (S ⊓ v747052.Sub.v663963 t ⊥) :=
  w067405 hS (w258868 t w870049)

omit [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] in
theorem w984254 {a : Matrix κ ι ℚ} {b : Matrix κ ι' ℚ} {c : Matrix κ' ι ℚ} {e : Matrix κ' ι' ℚ} {N : ℝ}
    (ha : w027489 a N) (hb : w027489 b N) (hc : w027489 c N) (he : w027489 e N) : w027489 (fromBlocks a b c e) N := by
  rintro (k | k) (i | i)
  exacts [ha k i, hb k i, hc k i, he k i]

omit [Fintype ι] [Fintype κ] in
theorem w615834 : w027489 (0 : Matrix κ ι ℚ) 1 := fun _ _ => by simp

omit [Fintype ι] in
theorem w999214 [DecidableEq ι] : w027489 (1 : Matrix ι ι ℚ) 1 := fun k i => by
  rw [one_apply]; split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem w504825 {g : Matrix κ ι ℚ} {N : ℝ} (hg : w027489 g N) (x : ℚ) : w027489 (x • g) (|(x : ℝ)| * N) :=
  fun k i => by
    rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg k i) (abs_nonneg _)

omit [Fintype ι] [Fintype κ] in
theorem w938415 {g : Matrix κ ι ℚ} {N N' : ℝ} (hg : w027489 g N) (h : N ≤ N') : w027489 g N' :=
  fun k i => (hg k i).trans h

theorem w380485 {g : Matrix κ ι ℚ} {N : ℝ} (hN : 0 < N) (hg : w027489 g N) :
    ∃ x : ℚ, 0 < x ∧ (x : ℝ) ≤ N ∧ w027489 g x := by
  obtain ⟨q, hq₀, w419551⟩ := exists_rat_btwn hN
  let s : Finset ℚ := insert q (Finset.univ.image fun p : κ × ι => |g p.1 p.2|)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨s.max' hs, ?_, ?_, fun k i => ?_⟩
  · exact (Rat.cast_pos.1 hq₀).trans_le (s.le_max' q (Finset.mem_insert_self _ _))
  · rcases Finset.mem_insert.1 (s.max'_mem hs) with h | h
    · rw [h]; exact w419551.le
    · obtain ⟨p, -, h⟩ := Finset.mem_image.1 h
      rw [← h, Rat.cast_abs]
      exact hg _ _
  · rw [← Rat.cast_abs, Rat.cast_le]
    exact s.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(k, i), Finset.mem_univ _, rfl⟩))

theorem w587367 (m : ℕ) : m * Real.log 2 ≤ w894435 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [w894435]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log two_pos (by linarith)) (by positivity)

theorem w126189 (g : Matrix ι ι ℤ) : w522081 g ≤ w894435 (Fintype.card ι) := by
  classical
  rw [w522081, w894435, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  have h₁ : (1 : ℝ) ≤ (Finset.univ : Finset ι).card := by exact_mod_cast Finset.card_pos.2 ⟨k, Finset.mem_univ k⟩
  have h₂ : ((Finset.univ.filter fun i => g k i ≠ 0).card : ℝ) ≤ (Finset.univ : Finset ι).card := by
    exact_mod_cast Finset.card_filter_le _ _
  linarith

theorem w840698 {g : Matrix κ ι ℚ} (hg : w027489 g 1) :
    Real.log (v232916 (w394675 g)) ≤ Real.log (w997575 g) := by
  have hd := w270838 g
  have le : v232916 (w394675 g) ≤ w997575 g := Finset.sup_le fun p _ => by
    have e : ((w394675 g p.1 p.2 : ℤ) : ℚ) = w997575 g * g p.1 p.2 := congrFun (congrFun (w841073 g) p.1) p.2
    have h : |g p.1 p.2| ≤ 1 := by exact_mod_cast hg p.1 p.2
    have : |((w394675 g p.1 p.2 : ℤ) : ℚ)| ≤ w997575 g := by
      rw [e, abs_mul, Nat.abs_cast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) h
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  rcases (v232916 (w394675 g)).eq_zero_or_pos with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast le)

variable (d : v622112 A) {S : A.M.Sub ι} {S' : A.M.Sub ι'}

theorem w907960 [DecidableEq ι] (hS : A.v968609 S) {g s : Matrix ι ι ℚ} (hs : s * g = 1) (hg : w027489 g 1) :
    d.w921249 S g ≤ w894435 (Fintype.card ι) := by
  have hd : (w997575 g : ℚ) ≠ 0 := by exact_mod_cast (w270838 g).ne'
  have hs' : ((w997575 g : ℚ)⁻¹ • s) * w837720 ℚ (w394675 g) = 1 := by
    rw [w841073, smul_mul, mul_smul_comm, smul_smul, inv_mul_cancel₀ hd, one_smul, hs]
  have inj : Function.Injective (w394675 g).mulVec := by
    intro x y h
    have cast : ∀ z : ι → ℤ, (w837720 ℚ (w394675 g)).mulVec (fun i => (z i : ℚ)) = fun k => ((w394675 g).mulVec z k : ℚ) :=
      fun z => by ext k; simp [mulVec, dotProduct]
    have := congrArg (((w997575 g : ℚ)⁻¹ • s).mulVec) ((cast x).trans (h ▸ (cast y).symm))
    simp only [mulVec_mulVec, hs', one_mulVec] at this
    exact funext fun i => by exact_mod_cast congrFun this i
  have w441061 : v569334 (w394675 g) S = ⊥ := by rw [v569334, v751309 hs', inf_bot_eq]
  have hlg : w322504.w553964 (M := A.M) (S.map g) = w322504.w553964 S := by
    rw [w322504.w361357 g S, v751309 hs, inf_bot_eq, w322504.w629957, add_zero]
  have := d.w373349 (w394675 g) S hS inj
  have := w126189 (w394675 g)
  have := mul_le_mul_of_nonneg_left (w840698 hg) (w322504.w847496 S)
  rw [v622112.w921249, v622112.w907786, w441061, d.w978364, hlg]
  linarith

theorem w638775 [DecidableEq ι] {X : A.M.Sub (ι ⊕ ι')} (hX : A.v968609 X) :
    d.w921249 X (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) ≤ w894435 (Fintype.card ι + Fintype.card ι') := by
  have cast : w837720 ℚ (w179921 ι ι') = fromCols 1 0 := by
    ext i (j | j) <;> simp [w179921, one_apply, eq_comm]
  have w947021 : ∀ x : ι' → A.M.W, v089970 A.M.W (w837720 ℚ (w788089 ι ι')) x = Sum.elim (0 : ι → A.M.W) x := fun x => by
    classical
    ext (i | k) <;> simp [w830422, w788089]
  have w441061 : v569334 (w179921 ι ι') X = w550236 ⊥ (flat X) := w998530 fun x => by
    simp only [v569334, cast, v695908, v205885, w509559, v860310, w015096, v834731, w237600, add_zero, w947021]
    rw [and_comm]
    refine and_congr_right fun h => ?_
    rw [← h, w537788]
  have := d.cut X hX
  have := w587367 (Fintype.card (ι ⊕ ι'))
  rw [← cast, d.w830389 hX, v622112.w907786, w441061, d.w530411 _ _ w870049 (w258868 _ hX), d.w978364,
    ← Fintype.card_sum]
  linarith

theorem w624187 {X : A.M.Sub (ι ⊕ ι')} (hX : A.v968609 X) (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ) :
    d.w921249 (swap X) (fromCols t' t) = d.w921249 X (fromCols t t') := by
  rw [← d.w135930 (Equiv.sumComm ι ι') (Equiv.refl κ) hX]
  congr 1
  ext k (i | i) <;> rfl

theorem w374008 [DecidableEq ι'] {X : A.M.Sub (ι ⊕ ι')} (hX : A.v968609 X) :
    d.w921249 X (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) ≤ w894435 (Fintype.card ι + Fintype.card ι') := by
  rw [← w624187 d hX, add_comm]
  exact w638775 d (w807091 _ hX)

theorem w617047 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') (t : Matrix κ ι ℚ) (t' : Matrix κ ι' ℚ)
    (h : (S.map t : A.M.Sub κ) ≤ S'.map t') :
    d.w921249 (w550236 S S') (fromCols t t') = d.w921249 S' t' -
      d.w921249 (w550236 S S' ⊓ v747052.Sub.v663963 (fromCols t t') ⊥) (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) := by
  rw [← w624187 d (w999643 hS hS'), w231894, d.w367085 hS' hS t' t h, ← w417960,
    w624187 d (w201508 (w999643 hS hS') _)]

theorem w077890 [DecidableEq ι'] (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.w921249 (w550236 S S') (fromCols (0 : Matrix ι' ι ℚ) (1 : Matrix ι' ι' ℚ)) = 0 := by
  have zero : ∀ {μ : Type} [Fintype μ] {X : A.M.Sub μ}, A.v968609 X → d.w921249 X (0 : Matrix Unit μ ℚ) = 0 :=
    fun hX => d.w384732 hX (le_bot_iff.1 (v750146.2 (by rw [v306500]; exact le_top)))
  have := d.w367085 hS hS' (0 : Matrix Unit ι ℚ) 0
    ((v750146.2 (by rw [v306500]; exact le_top) : _ ≤ ⊥).trans bot_le)
  rw [fromCols_zero, zero (w999643 hS hS'), zero hS, v306500, inf_top_eq] at this
  linarith

theorem w381142 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.w921249 (w550236 S S') (fromCols (1 : Matrix ι ι ℚ) (0 : Matrix ι ι' ℚ)) = 0 := by
  rw [← w624187 d (w999643 hS hS'), w231894, w077890 d hS' hS]

theorem w586584 [DecidableEq ι] (hS : A.v968609 S) (p : Matrix κ ι ℚ) {g : Matrix ι ι ℚ}
    (h : S ⊓ v747052.Sub.v663963 (p * g) ⊥ ≤ v747052.Sub.v663963 (g - 1) ⊥) :
    d.w921249 S (p * g) = d.w921249 S g + d.w921249 (S.map g : A.M.Sub ι) p := by
  have hK := w201508 hS (p * g)
  rw [← d.w912273 hS p g, d.w732075 hK h, d.w092019 hK, add_zero]

theorem w205119 (hS : A.v968609 S) (hS' : A.v968609 S') (t' : Matrix κ ι' ℚ) :
    d.w921249 (w550236 S S') (fromCols (0 : Matrix κ ι ℚ) t') = d.w921249 S' t' := by
  classical
  have := d.w912273 (w999643 hS hS') t' (fromCols (0 : Matrix ι' ι ℚ) 1)
  have w441061 : w550236 S S' ⊓ v747052.Sub.v663963 (fromCols (0 : Matrix κ ι ℚ) t') ⊥ = w550236 S (S' ⊓ v747052.Sub.v663963 t' ⊥) :=
    w998530 fun x => by
      simp only [v695908, v205885, w509559, w015096, w237600, zero_add, and_assoc]
  have w428092 : (w550236 S S').map (fromCols (0 : Matrix ι' ι ℚ) 1) = S' := by
    rw [w182493, v747052.Sub.v117787, sup_eq_right]
    exact v750146.2 (by rw [v306500]; exact le_top)
  rwa [mul_fromCols, Matrix.mul_zero, Matrix.mul_one, w441061, w428092, w077890 d hS hS',
    w077890 d hS (w201508 hS' _), add_zero, zero_add] at this

theorem w876110 (hS : A.v968609 S) (t : Matrix κ ι ℚ) :
    d.w921249 S (fromRows t (0 : Matrix κ' ι ℚ)) = d.w921249 S t := by
  classical
  have := d.w912273 hS (fromCols (1 : Matrix κ κ ℚ) (0 : Matrix κ κ' ℚ)) (fromRows t 0)
  have w428092 : S.map (fromRows t (0 : Matrix κ' ι ℚ)) = w550236 (S.map t) ⊥ := w998530 fun y => by
    simp only [v501117, w509559, v860310, w668979, w237600]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx, e⟩, e'⟩
      exact ⟨x, hx, by rw [e, ← e', w537788]⟩
  have w579418 : d.w921249 (S ⊓ v747052.Sub.v663963 t ⊥) (fromRows t (0 : Matrix κ' ι ℚ)) = 0 :=
    d.w384732 (w201508 hS t) <| le_bot_iff.1 <| v750146.2 fun x hx => by
      rw [v205885, v860310, w668979, w237600, v860310.1 (v205885.1 hx.2), Sum.elim_zero_zero]
  rw [fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_zero, add_zero, w579418, w428092,
    w381142 d (w807091 t hS) w870049] at this
  linarith

end w529903
end w357961
