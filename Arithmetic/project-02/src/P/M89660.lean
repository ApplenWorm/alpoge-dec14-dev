import P.M38577

namespace w439130.v240138
namespace w703599
open w563048.V IsLocalRing
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U : ValuationSubring L} {f x y : L}

theorem w136735 {φ : L} (h : φ ∈ ({f, f⁻¹} : Set L)) (hU : φ ∈ U) : gen W.toSubring {φ} ≤ v807956 W f U := fun x hx =>
  Subring.subset_closure ⟨φ, h, hU, 1, one_mem _, map_one _, by
    rw [one_mul]; exact isIntegral_algebraMap (x := (⟨x, hx⟩ : gen W.toSubring {φ}))⟩

theorem w772659 (h : f ∈ U) : f ∈ v807956 W f U := w136735 (.inl rfl) h (w551681 rfl)

theorem w170137 (h : f⁻¹ ∈ U) : f⁻¹ ∈ v807956 W f U := w136735 (.inr rfl) h (w551681 rfl)

theorem w509576 (a : W) : algebraMap K L a ∈ v807956 W f U := (U.mem_or_inv_mem f).elim
  (fun h => w136735 (.inl rfl) h (w394308 a.2)) fun h => w136735 (.inr rfl) h (w394308 a.2)

theorem w836623 (a : W) : w037300 W (x - algebraMap K L a) = w037300 W x := by
  ext V
  have m := (V.above a).2 a.2
  refine ⟨fun h => ⟨by simpa using add_mem h.1 m, fun b => ?_⟩, fun h => ⟨sub_mem h.1 m, fun b => ?_⟩⟩
  · simpa using h.2 (b - a)
  · simpa [sub_sub] using h.2 (a + b)

theorem w747086 : U.valuation x⁻¹ < 1 ↔ x = 0 ∨ x ∉ U := by
  rcases eq_or_ne x 0 with rfl | x0
  · simp
  · rw [← U.valuation_le_one_iff, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))]
    simp only [x0, false_or, not_le]

variable [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w324161) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem v551651 (hf : Transcendental K f) (hU : w652623 W U) (hx : ∀ U', w652623 W U' → v807956 W f U = v807956 W f U' → x ∈ U') :
    x ∈ v807956 W f U := by
  obtain ⟨_, _, -, hb, hQ⟩ := h.basic K L W hW
  by_cases m : w492574 K U f
  · rw [(h.w868155 K L W hW f hf U hU).2.2.2.2.2.1 m]
    exact hx U hU rfl
  exact h.locality K L W hW f hf U hU m x (fun b _ e => (((hb b).2 x).2.1.1 (hx _ (hb b).1 e.symm)).1)
    fun Q e => (((hQ Q).2 x).2.1.1 (hx _ (hQ Q).1 e.symm)).1

theorem shift (hf : Transcendental K f) (hU : w652623 W U) (a : W) (hx : x ∈ v807956 W f U ∨ x⁻¹ ∈ v807956 W f U) :
    x + algebraMap K L a ∈ v807956 W f U ∨ (x + algebraMap K L a)⁻¹ ∈ v807956 W f U := by
  obtain ⟨-, -, le, inv, -⟩ := h.w868155 K L W hW f hf U hU
  by_cases m : x ∈ v807956 W f U
  · exact .inl (add_mem m (w509576 a))
  have m' := hx.resolve_left m
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  have l : U.valuation x⁻¹ < 1 := ((U.valuation_le_one_iff _).2 (le m')).lt_of_ne fun e => m (inv_inv x ▸ inv _ m' e)
  have := inv _ (add_mem (one_mem _) (mul_mem m' (w509576 a))) (U.valuation.map_one_add_of_lt (by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 ((hU _).2 a.2))))
  refine .inr ?_
  convert mul_mem m' this using 1
  rw [← mul_inv, mul_add, mul_one, mul_inv_cancel_left₀ x0]

theorem w944187 (a : ∀ U, w652623 W U → x ∈ U ∨ y ∈ U) : w037300 W x ⊆ w037300 W (x + y) := fun V m => by
  obtain ⟨_, _, hV, hb, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have t := (mv x).1 m
  obtain ⟨P, hP⟩ := w141057 (t := (V.v040221 x)⁻¹) (fun e => t (IsAlgebraic.inv_iff.1 e)) 0
  have x0 : V.v040221 x ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
  rw [map_zero, sub_zero, map_inv₀, inv_lt_one₀ (zero_lt_iff.2 (by simpa using x0))] at hP
  obtain ⟨hy, le⟩ := ((hb ⟨V, P⟩).2 y).2.1.1 ((a _ (hb ⟨V, P⟩).1).resolve_left fun e =>
    hP.not_ge (((hb ⟨V, P⟩).2 x).2.1.1 e).2)
  have e : P.1 (V.v040221 x + V.v040221 y) = P.1 (V.v040221 x) := P.1.map_add_eq_of_lt_left (le.trans_lt hP)
  refine (mv _).2 ?_
  rw [V.w315292 m.1 hy]
  exact w380809 P (fun z => by rw [← e, z, map_zero] at hP; exact not_lt_zero hP) (e ▸ hP.ne')

theorem w117287 (a : ∀ U, w652623 W U → x ∈ U ∨ y ∈ U) : w037300 W (x + y) = w037300 W x ∪ w037300 W y := by
  refine Set.Subset.antisymm (fun V m => ?_) (Set.union_subset (w944187 h hW a)
    (add_comm x y ▸ w944187 h hW fun U hU => (a U hU).symm))
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨_, -, mv, -⟩ := hV V
  have : x ∈ V.V ∧ y ∈ V.V := (a _ V.above).elim (fun e => ⟨e, by simpa using sub_mem m.1 e⟩)
    fun e => ⟨by simpa using sub_mem m.1 e, e⟩
  have t := (mv _).1 m
  rw [V.w315292 this.1 this.2] at t
  by_contra n
  exact t ((not_not.1 fun e => n (.inl ((mv _).2 e))).add (not_not.1 fun e => n (.inr ((mv _).2 e))))

theorem w278090 (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, w652623 W U → x ∈ U ∨ y ∈ U) (hU : w652623 W U)
    (hx : x ∈ U) (hy : y ∉ U) {U' : ValuationSubring L} (hU' : w652623 W U') (c : v807956 W f U = v807956 W f U') : y ∉ U' := by
  have w085608 : f ≠ 0 := fun z => hf (z ▸ isAlgebraic_zero)
  have w086941 : f ∉ U := fun m => hy (by simpa [← e] using sub_mem m hx)
  have i : f⁻¹ ∈ v807956 W f U := w170137 ((U.mem_or_inv_mem f).resolve_left w086941)
  have dom := (h.w868155 K L W hW f hf U hU).2.2.2.2.2.2.2.1
  have l : U.valuation f⁻¹ < 1 := w747086.2 (.inr w086941)
  have q : x * f⁻¹ = 1 - y * f⁻¹ := by rw [eq_sub_iff_add_eq, ← add_mul, e, mul_inv_cancel₀ w085608]
  have m : x * f⁻¹ ∈ v807956 W f U := v551651 h hW hf hU fun U' hU' c => by
    have := ((dom U' hU').1 c _ i).1
    exact (a U' hU').elim (mul_mem · this) fun m => q ▸ sub_mem (one_mem _) (mul_mem m this)
  have l' := ((dom U' hU').1 c _ m).2 (by
    rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le l ((U.valuation_le_one_iff _).2 hx))
  intro m'
  rw [q, U'.valuation.map_one_sub_of_lt (by
    rw [map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le (((dom U' hU').1 c _ i).2 l) ((U'.valuation_le_one_iff _).2 m'))] at l'
  exact l'.false

theorem v863023 (hf : Transcendental K f) (e : x + y = f) (a : ∀ U, w652623 W U → x ∈ U ∨ y ∈ U) (hU : w652623 W U) :
    x ∈ v807956 W f U ∨ x⁻¹ ∈ v807956 W f U := by
  by_cases hx : x ∈ U
  · refine .inl (v551651 h hW hf hU fun U' hU' c => ?_)
    by_cases hy : y ∈ U
    · have : f ∈ U' := (h.w868155 K L W hW f hf U' hU').2.2.1 (c ▸ w772659 (e ▸ add_mem hx hy))
      exact (a U' hU').elim id fun m => by simpa [← e] using sub_mem this m
    · exact (a U' hU').resolve_right (w278090 h hW hf e a hU hx hy hU' c)
  · exact .inr (v551651 h hW hf hU fun U' hU' c => (U'.mem_or_inv_mem x).resolve_left (w278090 h hW hf
      ((add_comm _ _).trans e) (fun U hU => (a U hU).symm) hU ((a U hU).resolve_left hx) hx hU' c))

theorem v224196 (hx : Transcendental K x) (hy : Transcendental K y) : ∃ f, Transcendental K f ∧
    w037300 W f = w037300 W x ∪ w037300 W y ∧ ∀ U, w652623 W U → (x ∈ v807956 W f U ∨ x⁻¹ ∈ v807956 W f U) ∧
      (y ∈ v807956 W f U ∨ y⁻¹ ∈ v807956 W f U) := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  obtain ⟨c, hc⟩ := v207764 (W := W) (σ := Fin 2) (v616128 (K := K) x y)
  have a : ∀ U, w652623 W U → (x - algebraMap K L (c 0))⁻¹ ∈ U ∨ (y - algebraMap K L (c 1))⁻¹ ∈ U := fun U hU => by
    have := hc U hU
    rw [Fin.exists_fin_two] at this
    refine this.imp ?_ ?_ <;>
      exact fun l => (U.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)
  have s : ∀ z, Transcendental K z → ∀ b : W, w037300 W (z - algebraMap K L b)⁻¹ = w037300 W z := fun z hz b =>
    (h.closure K L W hW _ fun e => hz (by simpa using e.add (isAlgebraic_algebraMap (b : K)))).2.2.1.trans
      (w836623 b)
  have e := w117287 h hW a
  rw [s x hx, s y hy] at e
  obtain ⟨V, m⟩ := (h.closure K L W hW x hx).2.1
  have t := ((hV V).2.2.2 _ (e.ge (.inl m))).1
  refine ⟨_, t, e, fun U hU => ⟨?_, ?_⟩⟩
  · simpa using shift h hW t hU (c 0) (x := x - algebraMap K L (c 0))
      (by simpa using (v863023 h hW t rfl a hU).symm)
  · simpa using shift h hW t hU (c 1) (x := y - algebraMap K L (c 1))
      (by simpa using (v863023 h hW t (add_comm _ _) (fun U hU => (a U hU).symm) hU).symm)

end w703599
open w703599

theorem w196508 (h : w324161) : v850939 := by
  intro K L _ _ _ _ _ _ W hW s ne
  induction ne using Finset.Nonempty.cons_induction with
  | singleton x =>
    refine fun t => ⟨x, t x (by simp), by simp, fun U hU y hy => ?_⟩
    rw [Finset.mem_singleton.1 hy]
    exact (U.mem_or_inv_mem x).imp w772659 w170137
  | cons x s n ne ih =>
    intro t
    obtain ⟨y, hy, e, m⟩ := ih fun z hz => t z (Finset.mem_cons_of_mem hz)
    obtain ⟨f, hf, e', m'⟩ := v224196 h hW (t x (Finset.mem_cons_self _ _)) hy
    refine ⟨f, hf, by rw [e', e]; simp [Set.iUnion_or, Set.iUnion_union_distrib], fun U hU z hz => ?_⟩
    rcases Finset.mem_cons.1 hz with rfl | hz
    · exact (m' U hU).1
    · have := ((h.w868155 K L W hW f hf U hU).2.2.2.2.2.2.2.2 y hy (m' U hU).2).1
      exact (m U hU z hz).imp (this ·) (this ·)

end w439130.v240138
