module
public import P.M60514

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w946338

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

private theorem w976412 {k : Type} [Field k] (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], w912014 a N f g := by
  set S := {x | ∃ f g : k[X], IsCoprime f g ∧ w203314 a N f g = x}
  have w713276 : S.Nonempty := ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  have w700477 : BddAbove S := ⟨_, by rintro _ ⟨f, g, -, rfl⟩; exact w210428 a N f g⟩
  obtain ⟨f, g, hc, hfg⟩ := Int.csSup_mem w713276 w700477
  exact ⟨f, g, hc, fun f' g' h' => hfg ▸ le_csSup w700477 ⟨f', g', h', rfl⟩⟩

section w177257
theorem w064239 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : w203314 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * w203314 a N f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', mul_assoc, expand_mul, w100314, ih]

theorem w066640 (f g : (ZMod p)[X]) (j : ℕ) :
    w689577 (expand _ (p ^ j) f) (expand _ (p ^ j) g) = w689577 f g := by
  induction j with
  | zero => simp [expand_one]
  | succ j ih => simp [pow_succ', expand_mul, w023570, ih]

theorem w966025 (ha : ∀ v, Even (a v)) (h : w912014 a N f g) (j : ℕ) :
    w912014 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa [expand_one] using h
  | succ j ih => simpa [pow_succ', mul_assoc, expand_mul] using w736465 (fun v => (ha v).mul_left _) ih

theorem w079162 (ha : ∀ v, Even (a v)) (j : ℕ) : w017850 (fun v => p ^ j * a v) N = p ^ j * w017850 a N := by
  obtain ⟨f, g, h⟩ := w976412 a N
  rw [w746312 (w966025 ha h j), w746312 h, w064239]
end w177257

section w016305
theorem w654653 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e

theorem w736917 {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have hP := w654653 (p := p) (e + j)
  have key : ∀ u w : ℝ, u / p ^ (e + j) - w / p ^ e = (u - p ^ j * w) / p ^ (e + j) := fun u w => by
    rw [pow_add]; field_simp [(w654653 (p := p) e).ne', (w654653 (p := p) j).ne']
  simp_rw [key, abs_div, abs_of_pos hP, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) hP.le

theorem w359351 (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(w017850 a' N : ℝ) / p ^ (e + j) - w017850 a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply w736917
  rw [← w079162 ha j]
  exact w623273 ha' fun v => (ha v).mul_left _

theorem w811263 (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(w203314 a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - w203314 a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  apply w736917
  rw [← w064239]
  unfold w203314 w057002
  rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  unfold w161648
  split_ifs
  · exact le_rfl
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm (_ : ℤ), max_self]
end w016305

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem w464459 (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

omit [Fact p.Prime] in
private theorem w162518 (e : ℕ) (v : OnePoint (ZMod p)) :
    (wt p ω e v : ℝ) ≤ p ^ e * ω v ∧ (p : ℝ) ^ e * ω v < wt p ω e v + 2 := by
  have h1 := NNReal.coe_le_coe.mpr (Nat.floor_le (show (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2 from zero_le))
  have h2 := NNReal.coe_lt_coe.mpr (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  push_cast at h1 h2
  unfold wt; push_cast; constructor <;> linarith

theorem w569586 (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  rw [div_le_iff₀ (w654653 e)]; linarith [(w162518 ω e v).1]

theorem w937049 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  rw [le_div_iff₀ (w654653 e), sub_mul, div_mul_cancel₀ _ (w654653 e).ne']
  linarith [(w162518 ω e v).2]

theorem w705962 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem w730517 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub (w705962 (p := p) 2))
    tendsto_const_nhds (w937049 ω · v) (w569586 ω · v)

omit [Fact p.Prime] in
theorem w554654 (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v; simp only [wt, pow_succ, mul_assoc]

theorem w213975 (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem w847616 (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) :=
  tendsto_finsetSum N fun v _ => (((w730517 ω v).comp (w213975 e)).sub tendsto_const_nhds).abs

theorem w525971 (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum N fun v _ => ((w730517 ω v).sub (w730517 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

private theorem w342275 (N : Finset (OnePoint (ZMod p))) {e m : ℕ} (hm : e ≤ m) :
    dist ((w017850 (wt p ω m) N : ℝ) / p ^ m) (w017850 (wt p ω e) N / p ^ e) ≤ N.card * (2 / p ^ e) := by
  rw [Real.dist_eq]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine (w359351 (w464459 ω e) (w464459 ω _) e j).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ?_).trans_eq (nsmul_eq_mul _ _)
  have hle : 2 / (p : ℝ) ^ (e + j) ≤ 2 / p ^ e := by
    gcongr
    exacts [w654653 e, by exact_mod_cast (Fact.out : p.Prime).one_lt.le]
  constructor <;> linarith [w569586 ω (e + j) v, w937049 ω (e + j) v, w569586 ω e v, w937049 ω e v]

theorem w335076 (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (w017850 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (w017850 (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0 (fun e => 2 * (N.card * (2 / (p : ℝ) ^ e))) (fun n m e hn hm => ?_) ?_
    · rw [two_mul]
      exact (dist_triangle_right _ _ _).trans (add_le_add (w342275 ω N hn) (w342275 ω N hm))
    · simpa using ((w705962 (p := p) 2).const_mul (N.card : ℝ)).const_mul 2
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨⟨δ, ge_of_tendsto' hδ fun e => div_nonneg ?_ (w654653 e).le⟩, hδ⟩
  obtain ⟨f, g, h⟩ := w976412 (wt p ω e) N
  exact_mod_cast w746312 h ▸ w328103 (w464459 ω e) h

theorem w624278 (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < w203314 a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, w912014 (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, w689577 (F m) (G m) = w689577 f g := by
  obtain ⟨J, w513829⟩ := eventually_atTop.1 ((w847616 ω (fun v => (a v : ℝ) / p ^ e) e).eventually
    (gt_mem_nhds hlt))
  refine eventually_atTop.2 ⟨e + J, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ m by omega)
  have hd := (abs_le.1 (w811263 (N := N) a (wt p ω (e + j)) f g e j)).1
  have hpos := (div_pos_iff_of_pos_right (w654653 (e + j))).1 (by linarith [w513829 j (by omega)])
  rw [w006643 (w464459 ω _) (hFG _) (by simpa using h.map (expand (ZMod p) (p ^ j)).toRingHom)
    (by exact_mod_cast hpos), w066640]

theorem w441859 {δ : ℝ} (hδ : Tendsto (fun e => (w017850 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, w912014 (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, w689577 (F m) (G m) = φ := by
  obtain ⟨e, he1, w441559⟩ := ((hδ.eventually (lt_mem_nhds (half_lt_self h0))).and
    ((w705962 (p := p) (N.card * 2)).eventually (gt_mem_nhds (half_pos h0)))).exists
  obtain ⟨f, g, hb⟩ := w976412 (wt p ω e) N
  refine ⟨w689577 f g, fun F G hFG => w624278 (a := wt p ω e) (e := e) ω hb.1 ?_ hFG⟩
  rw [w746312 hb] at he1
  have : ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e| ≤ N.card * (2 / p ^ e) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_sub_le_iff.2 ⟨?_, ?_⟩).trans_eq (nsmul_eq_mul _ _) <;>
      linarith [w569586 ω e v, w937049 ω e v, div_pos two_pos (w654653 (p := p) e)]
  rw [mul_div_assoc] at w441559; linarith

theorem w831618 (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, w912014 (wt p ω m) N (F m) (G m) := by
  choose F G h using fun m => w976412 (wt p ω m) N
  exact ⟨F, G, h⟩
end Limit

end w357961.w080701.w946338
