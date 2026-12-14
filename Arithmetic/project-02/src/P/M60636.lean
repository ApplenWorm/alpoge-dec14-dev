import P.M31453

namespace w439130.v240138
namespace w620131
open w563048.V IsLocalRing WithZero
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem w503447 (V : v005280 L W) {ι : Type} (s : Finset ι) (a : ι → W) {e : ι → L} (he : ∀ i, e i ∈ V.V) :
    V.v040221 (∑ i ∈ s, (a i : K) • e i) = ∑ i ∈ s, residue W (a i) • V.v040221 (e i) := by
  have m : ∀ i, (a i : K) • e i ∈ V.V := fun i => by
    rw [Algebra.smul_def]; exact mul_mem ((V.above _).2 (a i).2) (he i)
  induction s using Finset.induction_on with
  | empty => simp [V.w156057]
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, V.w315292 (m i) (sum_mem fun j _ => m j), ih, Algebra.smul_def,
      Algebra.smul_def, V.w574632 ((V.above _).2 (a i).2) (he i), V.w369072]

section Field
variable [IsAlgClosed K] [w523590 K L]

theorem v798554 (w085608 : f ≠ 0) (P : v921748 K L) : P.1 f ≤ 1 ∧ (w269440 K f)⁻ P = 0 ∨ 1 < P.1 f ∧ exp ((w269440 K f)⁻ P) = P.1 f := by
  have := w788797 (k := K) w085608 P
  refine (le_or_gt (P.1 f) 1).imp (fun h => ⟨h, ?_⟩) fun h => ⟨h, by rwa [max_eq_right h.le] at this⟩
  rwa [max_eq_left h, ← exp_zero, exp_inj] at this

theorem w772659 (w085608 : f ≠ 0) : f ∈ w169090 (w269440 K f)⁻ := w459524.2 fun P => w788797 (k := K) w085608 P ▸ le_max_right _ _

theorem v193183 (w085608 : f ≠ 0) {D : w385141 K L} {y : L} (h : y ∈ w169090 (D + (w269440 K f)⁻)) (h' : f * y ∈ w169090 (D + (w269440 K f)⁻)) :
    y ∈ w169090 D := w459524.2 fun P => by
  rcases v798554 w085608 P with ⟨-, e⟩ | ⟨l, e⟩
  · simpa only [Finsupp.add_apply, e, add_zero] using w459524.1 h P
  · have := w459524.1 h' P
    rw [Finsupp.add_apply, exp_add, e, map_mul, mul_comm] at this
    exact le_of_mul_le_mul_right this (zero_lt_one.trans l)

theorem bound (w085608 : f ≠ 0) {x : L} (h : ∀ P : v921748 K L, P.1 f ≤ 1 → P.1 x ≤ 1) : ∃ n : ℕ, x ∈ w169090 (n • (w269440 K f)⁻) := by
  obtain ⟨E, -, hE⟩ := w842944 (k := K) x
  obtain ⟨M, hM⟩ := E.finite_range.bddAbove
  refine ⟨M.toNat, w459524.2 fun P => ?_⟩
  rw [Finsupp.smul_apply]
  rcases v798554 w085608 P with ⟨l, e⟩ | ⟨l, e⟩
  · rw [e, smul_zero]; exact h P l
  · rw [← e, ← exp_zero, exp_lt_exp] at l
    refine (w459524.1 hE P).trans (exp_le_exp.2 ((hM ⟨P, rfl⟩).trans ?_))
    rw [nsmul_eq_mul]
    nlinarith [Int.self_le_toNat M, Int.natCast_nonneg M.toNat]

theorem split [CharZero K] (h : w090445) (w085608 : f ≠ 0) {D : w385141 K L} (hD : 2 * (w236986 K L : ℤ) - 1 ≤ D.degree) {x : L}
    (hx : x ∈ w169090 (D + (w269440 K f)⁻ + (w269440 K f)⁻)) : ∃ b ∈ w169090 (D + (w269440 K f)⁻), x - f * b ∈ w169090 (D + (w269440 K f)⁻) := by
  obtain ⟨b, hb, hα⟩ := (h K L).2 (D + (w269440 K f)⁻) D (le_add_of_nonneg_right (negPart_nonneg _)) hD
    (fun P => if P.1 f ≤ 1 then 0 else x / f) fun P => by
      rcases v798554 w085608 P with ⟨l, e⟩ | ⟨l, e⟩
      · simp [l]
      · have := w459524.1 hx P
        rw [Finsupp.add_apply, exp_add, e] at this
        simpa only [l.not_ge, ite_false, map_div₀, div_le_iff₀ (zero_lt_one.trans l)] using this
  refine ⟨b, hb, w459524.2 fun P => ?_⟩
  rcases v798554 w085608 P with ⟨l, e⟩ | ⟨l, e⟩
  · refine P.1.map_sub_le (by simpa only [Finsupp.add_apply, e, add_zero] using w459524.1 hx P) ?_
    simpa using mul_le_mul' l (w459524.1 hb P)
  · have := hα P
    simp only [Pi.sub_apply, l.not_ge, ite_false] at this
    rw [show x - f * b = (x / f - b) * f by field_simp, map_mul, Finsupp.add_apply, exp_add, e]
    exact mul_le_mul' this le_rfl

end Field

variable [IsAlgClosed K] [CharZero K] [w523590 K L] (h : w479426) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem v540313 (hf : Transcendental K f) (E : Submodule K L) [FiniteDimensional K E] (b : L)
    (H : ∀ (l : K), ∀ u ∈ E, W.valuation l < 1 → (∀ V ∈ w037300 W f, l • (b - u) ∈ V.V) →
      ∃ u' ∈ E, ∀ V ∈ w037300 W f, u' ∈ V.V ∧ V.v040221 u' = V.v040221 (l • (b - u))) :
    ∃ u ∈ E, ∀ V ∈ w037300 W f, b - u ∈ V.V := by
  by_cases hb : b ∈ E
  · exact ⟨b, hb, fun V _ => by simp⟩
  obtain ⟨l, w702372, hl⟩ := E.exists_dual_map_eq_bot_of_notMem hb inferInstance
  have hl : ∀ u ∈ E, l u = 0 := fun u hu => hl.le ⟨u, hu, rfl⟩
  obtain ⟨e, -, sp, ind, he⟩ := h.lattice K L W hW f hf (E ⊔ K ∙ b) inferInstance
  have w470490 := fun i => (he (e i)).1 ⟨Pi.single i 1, fun j => by
    rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have : ∃ j, l (e j) ≠ 0 := by
    by_contra! z
    have : Submodule.span K (Set.range e) ≤ LinearMap.ker l := Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact z j)
    exact w702372 (this (sp.ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))))
  obtain ⟨j, hj⟩ := this
  obtain ⟨i, -, top⟩ := Finset.univ.exists_max_image (fun i => W.valuation (l (e i))) ⟨j, Finset.mem_univ j⟩
  have i0 : W.valuation (l (e i)) ≠ 0 := fun z => hj (by simpa [z] using top j (Finset.mem_univ j))
  obtain ⟨u, hu, _, hc, eq⟩ := Submodule.mem_sup.1 (w470490 i).1
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hc
  have c0 : c ≠ 0 := fun z => i0 (by simp [← eq, z, hl u hu])
  have m : -(c⁻¹ • u) ∈ E := E.neg_mem (E.smul_mem _ hu)
  have eq' : c • (b - -(c⁻¹ • u)) = e i := by rw [← eq, sub_neg_eq_add, smul_add, smul_inv_smul₀ c0, add_comm]
  rcases lt_or_ge (W.valuation c) 1 with lt | ge
  · obtain ⟨u', hu', r⟩ := H c _ m lt (eq' ▸ (w470490 i).2)
    rw [eq'] at r
    obtain ⟨a, ha, w986238⟩ := (he (e i - u')).2 ⟨sub_mem (w470490 i).1 (Submodule.mem_sup_left hu'),
      fun V w575652 => sub_mem ((w470490 i).2 V w575652) (r V w575652).1⟩
    have z := Fintype.linearIndependent_iff.1 ind (fun j => residue W ⟨a j, ha j⟩) (funext fun V => by
      have := w503447 V.1 Finset.univ (fun j => ⟨a j, ha j⟩) fun j => (w470490 j).2 _ V.2
      rw [← w986238, V.1.w286203 ((w470490 i).2 _ V.2) (r _ V.2).1, (r _ V.2).2, sub_self] at this
      simpa using this.symm)
    have := congrArg l w986238
    rw [map_sub, hl u' hu', sub_zero, map_sum] at this
    refine absurd (congrArg W.valuation this) (ne_of_gt (W.valuation.map_sum_lt i0 fun j _ => ?_))
    have lt := (W.valuation_lt_one_iff _).1 ((residue_eq_zero_iff _).1 (z j))
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_mul' le_rfl (top j (Finset.mem_univ j))).trans_lt (mul_lt_of_lt_one_left (zero_lt_iff.2 i0) lt)
  · refine ⟨_, m, fun V w575652 => ?_⟩
    rw [(eq_inv_smul_iff₀ c0).2 eq', Algebra.smul_def]
    refine mul_mem ((V.above _).2 ((W.valuation_le_one_iff _).1 ?_)) ((w470490 i).2 V w575652)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ ge

theorem w500734 {c c' : w590459 W f} (ht : ∀ O, c'.t O = c.t O * if f ∈ O then 1 else f)
    (hE : ∀ V ∈ w037300 W f, c'.E V = c.E V + (w269440 (ResidueField W) (V.v040221 f))⁻) {y y' : ∀ V : v005280 L W, V.v760515}
    (e : ∀ V ∈ w037300 W f, y' V = V.v040221 f * y V) (hy : c'.w650763 y) (hy' : c'.w650763 y') : c.w650763 y := by
  obtain ⟨_, _, hV, -⟩ := h.basic K L W hW
  have w085608 : ∀ V ∈ w037300 W f, V.v040221 f ≠ 0 := fun V m z => ((hV V).2.2.1 f).1 m (z ▸ isAlgebraic_zero)
  refine ⟨fun V m => ?_, fun b b' m m' q => ?_⟩
  · obtain ⟨_, -⟩ := hV V
    exact v193183 (w085608 V m) (hE V m ▸ hy.1 V m) (hE V m ▸ e V m ▸ hy'.1 V m)
  by_cases n : f ∈ b.v807956 f
  · have := hy.2 b b' m m' q
    rwa [ht, ht, ite_eq_left n, ite_eq_left (q ▸ n), mul_one, mul_one] at this
  · have := hy'.2 b b' m m' q
    rwa [ht, ht, ite_eq_right n, ite_eq_right (q ▸ n), e _ m, e _ m', mul_comm _ f, mul_comm _ f,
      b.1.w574632 m.1 ((b.1.V.valuation_le_one_iff _).1 (c.unit b m).le),
      b'.1.w574632 m'.1 ((b'.1.V.valuation_le_one_iff _).1 (c.unit b' m').le), mul_div_mul_left _ _ (w085608 _ m),
      mul_div_mul_left _ _ (w085608 _ m')] at this

variable {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

theorem v838020 (c : w590459 W f) (hc : ∀ V ∈ w037300 W f, 2 * V.g - 1 + ν.v259673 V ≤ (c.E V).degree) :
    2 * (w236986 K L : ℤ) - 1 ≤ c.D.degree := by
  obtain ⟨fin, ne, -⟩ := h.closure K L W hW f ν.tr
  have e := (h.exact K L W hW f m Q ν).2.2.1 c
  have n := ν.count
  rw [finsum_mem_eq_finite_toFinset_sum _ fin] at e n
  have s := Finset.card_eq_sum_card_fiberwise (f := fun b : v782116 L W => b.1) (s := ν.N) (t := fin.toFinset)
    fun b hb => fin.mem_toFinset.2 (ν.on b hb)
  have : ∑ V ∈ fin.toFinset, (2 * V.g - 2 + ν.v259673 V) < ∑ V ∈ fin.toFinset, (c.E V).degree :=
    Finset.sum_lt_sum_of_nonempty (fin.toFinset_nonempty.2 ne) fun V m => by
      have := hc V (fin.mem_toFinset.1 m); omega
  rw [Finset.sum_add_distrib] at this
  have : (ν.N.card : ℤ) = ∑ V ∈ fin.toFinset, ν.v259673 V := by rw [s]; simp [w984841.v259673]
  omega

theorem v791119 (c : w590459 W f) (hc : ∀ V ∈ w037300 W f, 2 * V.g - 1 + ν.v259673 V ≤ (c.E V).degree) {x : L}
    (hx : x ∈ w169090 (c.D + (w269440 K f)⁻ + (w269440 K f)⁻)) (w382937 : ∀ V ∈ w037300 W f, x ∈ V.V) :
    ∃ b ∈ w169090 (c.D + (w269440 K f)⁻), x - f * b ∈ w169090 (c.D + (w269440 K f)⁻) ∧ ∀ V ∈ w037300 W f, b ∈ V.V := by
  have w085608 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨sec, ⟨p, pt, w184345, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  obtain ⟨c', ht, hD, hE⟩ := add c p 1
  simp only [one_smul, zpow_one, pt, w184345] at ht hD hE
  obtain ⟨b, hb, ha⟩ := split h.w515110 w085608 (v838020 h hW ν c hc) hx
  have m₁ : ∀ u ∈ w169090 c.D, b - u ∈ w169090 (c.D + (w269440 K f)⁻) := fun u hu =>
    sub_mem hb (w916034 (le_add_of_nonneg_right (negPart_nonneg _)) hu)
  have m₂ : ∀ u ∈ w169090 c.D, x - f * (b - u) ∈ w169090 (c.D + (w269440 K f)⁻) := fun u hu => by
    convert add_mem ha (w491780 hu (w772659 w085608)) using 1; ring
  obtain ⟨u, hu, r⟩ := v540313 h hW ν.tr (w169090 c.D) b fun l u hu lt r => by
    have w222759 : ∀ V : v005280 L W, algebraMap K L l ∈ V.V := fun V => (V.above l).2 ((W.valuation_le_one_iff _).1 lt.le)
    refine h.lift K L W hW f m Q ν c ∅ (by simp) (by simp) (fun V w575652 _ => hc V w575652) _
      (w500734 h hW ht (fun V w575652 => pE V w575652 ▸ hE V) (fun V w575652 => ?_)
        ((sec c').2 _ (hD ▸ Submodule.smul_mem _ l (m₁ u hu)) r).2
        ((sec c').2 (f * l • (b - u) - algebraMap K L l * x) ?_ fun V w575652 =>
          sub_mem (mul_mem w575652.1 (r V w575652)) (mul_mem (w222759 V) (w382937 V w575652))).2)
    · rw [V.w286203 (mul_mem w575652.1 (r V w575652)) (mul_mem (w222759 V) (w382937 V w575652)), V.w574632 w575652.1 (r V w575652),
        V.w574632 (w222759 V) (w382937 V w575652), V.w369072 ⟨l, (V.above l).1 (w222759 V)⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 lt), map_zero, zero_mul, sub_zero]
    · rw [hD]
      convert Submodule.smul_mem _ (-l) (m₂ u hu) using 1
      simp only [Algebra.smul_def, map_neg]; ring
  exact ⟨_, m₁ u hu, m₂ u hu, r⟩

end w620131
open w620131 w563048.V

theorem w909870 (h : w479426) : w363542 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν hd x hx
  have w085608 : f ≠ 0 := fun z => ν.tr (z ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, top, cl, -⟩ := h.closure K L W hW f ν.tr
  obtain ⟨hx', w382937⟩ := (cl x).1 hx
  obtain ⟨n, hn⟩ := bound w085608 ((top x).1 hx')
  have pos : 0 ≤ (w269440 K f)⁻ := negPart_nonneg _
  replace hn : x ∈ w169090 ((n + 2) • (w269440 K f)⁻) := w916034 (nsmul_le_nsmul_left pos (by omega)) hn
  clear hx hx'
  obtain ⟨-, ⟨p, -, w184345, pE⟩, add⟩ := h.sections K L W hW f ν.tr
  induction n generalizing x with
  | zero => exact w551681 ⟨hn, w382937⟩
  | succ n ih =>
    obtain ⟨c, -, hD, hE⟩ := add p p n
    have e : c.D + (w269440 K f)⁻ = (n + 2) • (w269440 K f)⁻ := by rw [hD, w184345, natCast_zsmul, add_smul, two_smul]; abel
    obtain ⟨b, hb, ha, w841755⟩ := v791119 h hW ν c (fun V w575652 => by
      rw [hE, pE V w575652, map_add]
      exact le_add_of_le_of_nonneg (hd V w575652) (w094055.w073840 (smul_nonneg (by simp) (negPart_nonneg _))))
      (by rw [e, ← succ_nsmul]; exact hn) w382937
    rw [e] at ha hb
    have w187845 : f ∈ w169090 (2 • (w269440 K f)⁻) := w916034 (by rw [two_smul]; exact le_add_of_nonneg_right pos) (w772659 w085608)
    simpa using add_mem (ih (fun V w575652 => sub_mem (w382937 V w575652) (mul_mem w575652.1 (w841755 V w575652))) ha)
      (mul_mem (w551681 (x := f) (by exact ⟨w187845, fun V w575652 => w575652.1⟩)) (ih w841755 hb))

end w439130.v240138
