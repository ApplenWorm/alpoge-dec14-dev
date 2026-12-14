import P.M28496

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : w719592 r} {s : Finset (w719592 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem v551004 {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]
theorem w570428 (a : ℤ) : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by rw [← mul_zpow]; simp
variable (A col) in
def w128421 (v u : w719592 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (A *ᵥ u) i
theorem w894071 : w128421 A col v u * w128421 A col v u = 1 := w570428 _
theorem w105046 : v458770 A ϖ col (u + v) m = v458770 A ϖ col u m * v458770 A ϖ col v m := by
  simp only [v458770, Pi.add_apply, add_mul, sum_add_distrib, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
theorem w816339.v480196 (h : w816339 A I v) : w816339 A I (-v) := ⟨by simpa [mulVec_neg] using h.1, fun i a => by simp [h.2 i a]⟩
theorem w816339.mono {I' : Finset (Fin r)} (h : w816339 A I v) (l : I ⊆ I') : w816339 A I' v := ⟨h.1, fun i a => h.2 i fun b => a (l b)⟩
theorem w816339.ex (h : w816339 A I v) : ∃ i ∈ I, 0 < v i * (A *ᵥ v) i := by
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (A *ᵥ v) i)
    (by rw [sum_const_zero]; exact two_pos.trans_eq h.1.symm)
  exact ⟨i, by_contra fun n => by simp [h.2 i n] at p, p⟩
theorem w816339.w875373 (h : w816339 A I v) : w875373 I v = 0 := sum_eq_zero fun i a => h.2 i (mem_compl.1 a)
theorem w225935 : w875373 I (u + v) = w875373 I u + w875373 I v := sum_add_distrib
theorem w598701 (h : w816339 A I v) : w248530 A ϖ s col v ∈ v817012 A ϖ s col I := Submodule.subset_span (.inl ⟨v, h, rfl⟩)
variable (A ϖ s) in
def w035300 (v : w719592 r) : w892880 s := v201174 fun p => v ⬝ᵥ wt A ϖ p
theorem w805358 : w035300 A ϖ s (Pi.single i 1) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by simp [w035300, v201174]
theorem w838024 (h : ∀ i ∉ I, v i = 0) : w035300 A ϖ s v ∈ v817012 A ϖ s col I := by
  rw [show w035300 A ϖ s v = ∑ i, (v i : ℂ) • diagonal fun p : s => (wt A ϖ p i : ℂ) from Matrix.ext fun p q => by
    by_cases e : p = q <;> simp [w035300, v201174, e, dotProduct, Matrix.sum_apply]]
  refine sum_mem fun i _ => ?_
  by_cases a : i ∈ I
  exacts [Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, a, rfl⟩)), by simp [h i a]]
theorem w757164 {P : Submodule ℂ (w892880 s)} (a : ∀ v, w816339 A I v → w248530 A ϖ s col v ∈ P) (b : ∀ i ∈ I, w035300 A ϖ s (Pi.single i 1) ∈ P) :
    v817012 A ϖ s col I ≤ P := Submodule.span_le.2 (by
  rintro _ (⟨v, h, rfl⟩ | ⟨i, h, rfl⟩)
  exacts [a v h, Set.mem_of_eq_of_mem w805358.symm (b i h)])
theorem v608009 {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d' q) :
    diagonal d * w248530 A ϖ s col v = w248530 A ϖ s col v * diagonal d' := Matrix.ext fun p q => by
  simp only [diagonal_mul, mul_diagonal, w248530, of_apply]
  split_ifs with e
  exacts [h p q e ▸ mul_comm _ _, by simp]
theorem w399664 {d : s → ℤ} {c : ℤ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d q + c) :
    v201174 d * w248530 A ϖ s col v - w248530 A ϖ s col v * v201174 d = (c : ℂ) • w248530 A ϖ s col v := by
  rw [v201174, v608009 (d' := fun q => d q + c) fun p q e => by rw [h p q e, Int.cast_add], ← mul_sub, diagonal_sub]
  simp [← smul_eq_mul_diagonal]

namespace w977970
variable (w : w977970 A ϖ s col)
include w
theorem w951490 (v : w719592 r) : v ᵥ* A = A *ᵥ v := by rw [← mulVec_transpose, w.sym]
theorem w685942 (u v : w719592 r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, w.w951490, dotProduct_comm]
theorem w354588 (m v : w719592 r) : wt A ϖ (m + v) = wt A ϖ m - A *ᵥ v := by rw [wt, wt, add_vecMul, w.w951490 v, sub_sub]
theorem v426578 (v : w719592 r) (i : Fin r) (c : ℤ) : v ⬝ᵥ A *ᵥ Pi.single i c = c * (A *ᵥ v) i := by rw [w.w685942, single_dotProduct]
theorem v751435 (i : Fin r) (c : ℤ) : (A *ᵥ Pi.single i c) i = 2 * c := by simp [w.two]
theorem v728589 (u v : w719592 r) : (u + v) ⬝ᵥ A *ᵥ (u + v) = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ v) + v ⬝ᵥ A *ᵥ v := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, w.w685942 v u]; ring
theorem w412464 (a : i ∈ I) {c : ℤ} (h : ∀ i ∉ I, v i = 0) (n : v ⬝ᵥ A *ᵥ v + 2 * (c * (A *ᵥ v) i) + c * (2 * c) = 2) :
    w816339 A I (v + Pi.single i c) := ⟨by rwa [w.v728589, w.v426578, w.v426578, w.v751435], fun j b => by simp [h j b, ne_of_mem_of_not_mem a b]⟩
theorem w093693 (a : i ∈ I) : w816339 A I (Pi.single i 1) := by simpa using w.w412464 (v := 0) (c := 1) a (by simp) (by simp)
theorem v777704 {P : w719592 r → Prop} (z : P 0) (h : ∀ m ∈ s, ∀ i, wt A ϖ m i = 1 → P m → P (m + Pi.single i 1)) : ∀ m ∈ s, P m := by
  classical
  by_contra! n
  obtain ⟨m, a, b⟩ := exists_min_image {m ∈ s | ¬ P m} (fun m => ∑ i, m i) (n.imp fun m => mem_filter.2)
  obtain ⟨a, c⟩ := mem_filter.1 a
  obtain ⟨i, e⟩ := w.w807418 m a fun e => c (e ▸ z)
  have k := e ▸ w.w785338 m a i
  have := b _ (mem_filter.2 ⟨k, fun q => c (by
    simpa [add_assoc, ← Pi.single_add] using h _ k i (by rw [w.w354588, Pi.sub_apply, w.v751435, e]; rfl) q)⟩)
  simp [sum_add_distrib] at this
theorem v029875 (a : m ∈ s) (b : m + v ∈ s) : 2 * (v ⬝ᵥ wt A ϖ m) = v ⬝ᵥ A *ᵥ v := by
  have k := w.v777704 (P := fun m => 2 * (m ⬝ᵥ ϖ) = m ⬝ᵥ A *ᵥ m) (by simp) fun m _ i e q => by
    rw [wt, w.w951490, Pi.sub_apply] at e
    rw [w.v728589, w.v426578, w.v426578, w.v751435, add_dotProduct, single_dotProduct]
    omega
  have := k _ b
  rw [w.v728589, add_dotProduct, w.w685942 m v] at this
  rw [wt, w.w951490, dotProduct_sub]
  linarith [k _ a]
theorem w697764 {P : w719592 r → Prop} (z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → P (Pi.single i c)) (h : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 →
    ∀ v, w816339 A I v → c * (A *ᵥ v) i = -1 → P v → P (v + Pi.single i c)) (a : w816339 A I v) : P v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, b, p⟩ := a.ex
  obtain ⟨c, c1, c2, w915672⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ 0 < c * (A *ᵥ v) i ∧ (v i + -c).natAbs < (v i).natAbs := by
    rcases mul_pos_iff.1 p with p | p
    exacts [⟨1, .inl rfl, by omega, by omega⟩, ⟨-1, .inr rfl, by omega, by omega⟩]
  have k : v = v + Pi.single i (-c) + Pi.single i c := by simp [add_assoc, ← Pi.single_add]
  rw [k]
  by_cases q : v + Pi.single i (-c) = 0
  · rw [q, zero_add]; exact z i b c c1
  have := w.pos _ q
  rw [w.v728589, w.v426578, w.v426578, w.v751435, a.1] at this
  have t := w.w412464 (c := -c) b a.2 (by rw [a.1]; rcases c1 with rfl | rfl <;> omega)
  refine h i b c c1 _ t ?_ (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, by simpa using w915672⟩) t rfl)
  · rw [mulVec_add, Pi.add_apply, w.v751435]
    rcases c1 with rfl | rfl <;> omega
  · by_cases q : j = i
    exacts [by simpa [q] using w915672.le, by simp [q]]
theorem w718892 (h : w816339 A I v) : ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s) := by
  have z : ∀ i c, c = 1 ∨ c = -1 → ∀ m ∈ s, c * wt A ϖ m i ≤ 1 ∧ (c * wt A ϖ m i = 1 → m + Pi.single i c ∈ s) := fun i c a m b => by
    have := abs_le.1 (w.w236842 m b i)
    exact ⟨by rcases a with rfl | rfl <;> omega, fun e => (by rcases a with rfl | rfl <;> omega : wt A ϖ m i = c) ▸ w.w785338 m b i⟩
  refine w.w697764 (P := fun v => ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s))
    (fun i _ c a => by simpa only [single_dotProduct] using z i c a) (fun i _ c a v _ e ih m b => ?_) h
  rw [add_dotProduct, single_dotProduct]
  have k := ih m b
  rcases (z i c a m b).1.eq_or_lt with q | q
  · have := ih _ ((z i c a m b).2 q)
    rw [w.w354588, dotProduct_sub, w.v426578, add_right_comm, add_assoc] at this
    exact ⟨by omega, fun t => this.2 (by omega)⟩
  · exact ⟨by omega, fun t => add_assoc m _ _ ▸ (z i c a _ (k.2 (by omega))).2 (by rw [w.w354588, Pi.sub_apply, mul_sub]; omega)⟩
theorem up (h : w816339 A I v) (a : m ∈ s) : (m + v ∈ s ↔ v ⬝ᵥ wt A ϖ m = 1) ∧ -1 ≤ v ⬝ᵥ wt A ϖ m ∧ v ⬝ᵥ wt A ϖ m ≤ 1 :=
  ⟨⟨fun b => by have := w.v029875 a b; rw [h.1] at this; omega, (w.w718892 h m a).2⟩,
    by have := (w.w718892 h.v480196 m a).1; rw [neg_dotProduct] at this; omega, (w.w718892 h m a).1⟩
theorem w768982 : v458770 A ϖ col v (m + u) = v458770 A ϖ col v m * w128421 A col v u := by
  rw [v458770, v458770, w128421, ← zpow_add₀ (by norm_num)]
  exact v551004 ⟨-∑ i ∈ col, v i * (A *ᵥ u) i, by simp only [w.w354588, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring⟩
theorem w508423 : w128421 A col u v = (-1) ^ (u ⬝ᵥ A *ᵥ v) * w128421 A col v u := by
  rw [w128421, w128421, ← zpow_add₀ (by norm_num)]
  refine v551004 ((congrArg Even (?_ : _ = ∑ i, ∑ j, u i * (A i j * v j) * ((if i ∈ col then 1 else 0) -
    (1 + if j ∈ col then 1 else 0)))).mpr (even_sum _ fun i _ => even_sum _ fun j _ => ?_))
  · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_one, mul_zero, mulVec, dotProduct, mul_sum,
      sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    congr 2
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← congrFun₂ w.sym j i, transpose_apply]; ring)
  by_cases e : i = j
  · rw [e, w.two]
    exact ((even_two.mul_right _).mul_left _).mul_right _
  by_cases z : A i j = 0
  · simp [z]
  · refine Even.mul_left ?_ _
    simp only [w.col i j e z]
    by_cases q : j ∈ col <;> simp [q]
theorem w689064 (p q : s) : (w248530 A ϖ s col u * w248530 A ϖ s col v) p q =
    if p.1 + u ∈ s then w128421 A col v u * w248530 A ϖ s col (u + v) p q else 0 := by
  rw [mul_apply]
  split_ifs with a
  · rw [sum_eq_single ⟨_, a⟩ (fun k _ n => by simp [w248530, mt Subtype.ext n]) (by simp)]
    simp only [w248530, of_apply, if_true, add_assoc, w.w768982, w105046]
    split_ifs <;> ring
  · exact sum_eq_zero fun k _ => by simp [w248530, ne_of_mem_of_not_mem k.2 a]
theorem w059037 (a : w816339 A I u) (b : w816339 A I v) (c : -1 ≤ u ⬝ᵥ A *ᵥ v) : w248530 A ϖ s col u * w248530 A ϖ s col v - w248530 A ϖ s col v * w248530 A ϖ s col u =
    (if u ⬝ᵥ A *ᵥ v = -1 then w128421 A col v u else 0) • w248530 A ϖ s col (u + v) := Matrix.ext fun p q => by
  by_cases e : q.1 = p.1 + (u + v)
  · have := w.v029875 p.2 (e ▸ q.2)
    obtain ⟨a1, a2, a3⟩ := w.up a p.2
    obtain ⟨w747348, w583709, w462446⟩ := w.up b p.2
    rw [w.v728589, a.1, b.1, add_dotProduct] at this
    simp only [Matrix.sub_apply, w.w689064, a1, w747348, add_comm v u, w.w508423 (u := u) (v := v), Matrix.smul_apply, smul_eq_mul]
    obtain h | h : u ⬝ᵥ A *ᵥ v = -1 ∨ u ⬝ᵥ A *ᵥ v = 0 := by omega
    all_goals simp only [h]; split_ifs <;> first | omega | contradiction | simp
  · simp only [Matrix.sub_apply, w.w689064, add_comm v u]
    simp [w248530, e]
theorem w060009 : (w248530 A ϖ s col v)ᵀ = w128421 A col (-v) v • w248530 A ϖ s col (-v) := Matrix.ext fun p q => by
  simp only [w248530, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, eq_add_neg_iff_add_eq, eq_comm (a := p.1)]
  split_ifs with e
  · rw [← e, w.w768982, mul_left_comm, w894071, mul_one]
    exact v551004 ⟨_, by simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, sub_neg_eq_add]; rfl⟩
  · simp
theorem w695273 (h : w816339 A I v) : w248530 A ϖ s col v * (w248530 A ϖ s col v)ᵀ = v424999 {p | v ⬝ᵥ wt A ϖ p.1 = 1} ∧
    (w248530 A ϖ s col v)ᵀ * w248530 A ϖ s col v = v424999 {p | v ⬝ᵥ wt A ϖ p.1 = -1} ∧ w248530 A ϖ s col v * w248530 A ϖ s col v = 0 := by
  have z : w248530 A ϖ s col 0 = 1 := Matrix.ext fun p q => by simp [w248530, v458770, one_apply, eq_comm]
  have k : w128421 A col v (-v) = w128421 A col (-v) v := by simp [w128421, mulVec_neg]
  refine ⟨Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_⟩
  · by_cases e : p = q <;> simp [w.w060009, w.w689064, z, (w.up h q.2).1, v424999, e, w894071]
  · by_cases e : p = q <;> simp [w.w060009, w.w689064, z, (w.up h.v480196 q.2).1, v424999, e, w894071, k, neg_eq_iff_eq_neg]
  · have : q.1 ≠ p.1 + (v + v) := fun e => by
      have := w.v029875 p.2 (e ▸ q.2)
      rw [w.v728589, h.1, add_dotProduct] at this
      have := (w.up h p.2).2.2
      omega
    rw [w.w689064]
    simp [w248530, this]
theorem w607346 (h : w816339 A I v) : w248530 A ϖ s col v * (w248530 A ϖ s col v)ᵀ - (w248530 A ϖ s col v)ᵀ * w248530 A ϖ s col v = w035300 A ϖ s v := by
  rw [(w.w695273 h).1, (w.w695273 h).2.1, v424999, v424999, diagonal_sub]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨-, a, b⟩ := w.up h p.2
  simp only [mem_filter, mem_univ, true_and]
  generalize v ⬝ᵥ wt A ϖ p.1 = x at a b
  interval_cases x <;> simp
theorem w679305 : w035300 A ϖ s u * w248530 A ϖ s col v - w248530 A ϖ s col v * w035300 A ϖ s u = ((u ⬝ᵥ A *ᵥ v : ℤ) : ℂ) • w248530 A ϖ s col v :=
  w399664 fun p q e => by rw [e, w.w354588, dotProduct_sub, sub_add_cancel]
theorem w764670 (h : w816339 A I v) : (w248530 A ϖ s col v)ᵀ ∈ v817012 A ϖ s col I := w.w060009 ▸ Submodule.smul_mem _ _ (w598701 h.v480196)
theorem w101976 (p q : s) : w248530 A ϖ s col (Pi.single i 1) p q = if q.1 = p.1 + Pi.single i 1 then 1 else 0 := by
  refine ite_congr rfl (fun e => ?_) fun _ => rfl
  have := (w.up (w.w093693 (mem_univ i)) p.2).1.1 (e ▸ q.2)
  rw [single_dotProduct, one_mul] at this
  rw [v458770, sum_eq_zero fun j _ => by by_cases q : j = i <;> simp [q, this], zpow_zero]
theorem w780557 (i : Fin r) : ∃ m ∈ s, wt A ϖ m i = 1 := by
  classical
  have := (w.con.2 {i | ∃ m ∈ s, wt A ϖ m i ≠ 0} (subset_univ _) ((Function.ne_iff.1 w.z.2).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, 0, w.z.1, by simpa [wt] using h⟩) fun i a j _ z => by
      obtain ⟨m, b, c⟩ := (mem_filter.1 a).2
      refine mem_filter.2 ⟨mem_univ _, by_contra fun n => ?_⟩
      push Not at n
      have := n _ (w.w785338 m b i)
      simp [w.w354588, n m b, c, ← congrFun₂ w.sym j i, z] at this).ge (mem_univ i)
  obtain ⟨m, a, b⟩ := (mem_filter.1 this).2
  have := abs_le.1 (w.w236842 m a i)
  by_cases e : wt A ϖ m i = 1
  exacts [⟨m, a, e⟩, ⟨_, w.w785338 m a i, by rw [w.w354588, Pi.sub_apply, w.v751435]; omega⟩]
theorem w205532 (i : Fin r) : w248530 A ϖ s col (Pi.single i 1) ≠ 0 := fun z => by
  obtain ⟨m, a, e⟩ := w.w780557 i
  exact one_ne_zero (((w.w101976 _ _).trans (if_pos rfl)).symm.trans (congrFun₂ z ⟨m, a⟩ ⟨_, e ▸ w.w785338 m a i⟩))
end w977970

end w581521.w441269
