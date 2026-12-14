module

public import P.M60514

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w946338

variable {p : ℕ} [Fact p.Prime] {N : Finset (OnePoint (ZMod p))} {a a' : OnePoint (ZMod p) → ℕ}
  {f g : (ZMod p)[X]}

section w177257
theorem w064239 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X])
    (j : ℕ) : w203314 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) =
      p ^ j * w203314 a N f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := w100314 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g)
    simp only [expand_expand, ← mul_assoc, ← pow_succ', ih] at h
    exact h

theorem w066640 (f g : (ZMod p)[X]) (j : ℕ) :
    w689577 (expand _ (p ^ j) f) (expand _ (p ^ j) g) = w689577 f g := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', ← expand_expand, ← expand_expand, w023570, ih]

theorem w966025 (ha : ∀ v, Even (a v)) (h : w912014 a N f g) (j : ℕ) :
    w912014 (fun v => p ^ j * a v) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have h := w736465 (fun v => (ha v).mul_left (p ^ j)) ih
    simp only [expand_expand, ← mul_assoc, ← pow_succ'] at h
    exact h

theorem w079162 (ha : ∀ v, Even (a v)) (j : ℕ) : w017850 (fun v => p ^ j * a v) N = p ^ j * w017850 a N := by
  obtain ⟨f, g, h, -⟩ := w686564 a ha N
  rw [w746312 (w966025 ha h j), w064239, w746312 h]
end w177257

section w016305
theorem w654653 (e : ℕ) : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) e

theorem w736917 {x y : ℤ} {e j : ℕ}
    (h : |x - p ^ j * y| ≤ ∑ v ∈ N, |(a' v : ℤ) - ((p ^ j * a v : ℕ) : ℤ)|) :
    |(x : ℝ) / p ^ (e + j) - y / p ^ e| ≤ ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  have he := w654653 (p := p) e
  have hj := w654653 (p := p) j
  have hs : ∀ s t : ℝ, |s / p ^ (e + j) - t / p ^ e| = |s - p ^ j * t| / p ^ (e + j) := fun s t => by
    rw [← abs_of_pos (w654653 (p := p) (e + j)), ← abs_div, abs_of_pos (w654653 (p := p) (e + j)), pow_add]
    congr 1
    field_simp
  simp only [hs, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (w654653 _).le
  exact_mod_cast h

theorem w359351 (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) (e j : ℕ) :
    |(w017850 a' N : ℝ) / p ^ (e + j) - w017850 a N / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine w736917 ?_
  rw [← w079162 ha j]
  exact w623273 ha' fun v => (ha v).mul_left _

theorem w811263 (a a' : OnePoint (ZMod p) → ℕ) (f g : (ZMod p)[X]) (e j : ℕ) :
    |(w203314 a' N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) - w203314 a N f g / p ^ e| ≤
      ∑ v ∈ N, |(a' v : ℝ) / p ^ (e + j) - a v / p ^ e| := by
  refine w736917 ?_
  rw [← w064239]
  exact w875228 _ _ N _ _
end w016305

section Weights
variable (ω : OnePoint (ZMod p) → ℝ≥0)

omit [Fact p.Prime] in
theorem w464459 (e : ℕ) (v : OnePoint (ZMod p)) : Even (wt p ω e v) := even_two_mul _

theorem w569586 (e : ℕ) (v : OnePoint (ZMod p)) : (wt p ω e v : ℝ) / p ^ e ≤ ω v := by
  have h : ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) ≤ ((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) :=
    NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  rw [div_le_iff₀ (w654653 e), wt]
  push_cast at h ⊢
  linarith

theorem w937049 (e : ℕ) (v : OnePoint (ZMod p)) : (ω v : ℝ) - 2 / p ^ e ≤ (wt p ω e v : ℝ) / p ^ e := by
  have h : (((p : ℝ≥0) ^ e * ω v / 2 : ℝ≥0) : ℝ) < ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (w654653 e), wt]
  push_cast at h ⊢
  linarith

theorem w705962 (c : ℝ) : Tendsto (fun e : ℕ => c / (p : ℝ) ^ e) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))

theorem w730517 (v : OnePoint (ZMod p)) : Tendsto (fun e => (wt p ω e v : ℝ) / p ^ e) atTop (𝓝 (ω v)) := by
  have h : Tendsto (fun e : ℕ => (ω v : ℝ) - 2 / p ^ e) atTop (𝓝 (ω v)) := by
    simpa using tendsto_const_nhds.sub (w705962 (p := p) 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun e => w937049 ω e v) fun e => w569586 ω e v

omit [Fact p.Prime] in
theorem w554654 (e : ℕ) : wt p (fun v => p * ω v) e = wt p ω (e + 1) := by
  funext v
  simp only [wt, pow_succ, mul_assoc]

theorem w213975 (e : ℕ) : Tendsto (fun j => e + j) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_add_left j e) tendsto_id

theorem w847616 (c : OnePoint (ZMod p) → ℝ) (e : ℕ) :
    Tendsto (fun j => ∑ v ∈ N, |(wt p ω (e + j) v : ℝ) / p ^ (e + j) - c v|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - c v|)) := by
  refine tendsto_finsetSum _ fun v _ => Tendsto.abs (Tendsto.sub_const ?_ _)
  exact (w730517 ω v).comp (w213975 e)

theorem w525971 (ω' : OnePoint (ZMod p) → ℝ≥0) :
    Tendsto (fun e => ∑ v ∈ N, |(wt p ω e v : ℝ) / p ^ e - (wt p ω' e v : ℝ) / p ^ e|) atTop
      (𝓝 (∑ v ∈ N, |(ω v : ℝ) - ω' v|)) :=
  tendsto_finsetSum _ fun v _ => ((w730517 ω v).sub (w730517 ω' v)).abs
end Weights

section Limit
variable (ω : OnePoint (ZMod p) → ℝ≥0)

theorem w335076 (N : Finset (OnePoint (ZMod p))) :
    ∃ δ : ℝ≥0, Tendsto (fun e => (w017850 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ) := by
  have hc : CauchySeq fun e => (w017850 (wt p ω e) N : ℝ) / p ^ e := by
    refine cauchySeq_of_le_tendsto_0' (fun e => (N.card * 2 : ℝ) / p ^ e) (fun e m hm => ?_) (w705962 _)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dist_comm, Real.dist_eq]
    refine (w359351 (w464459 ω e) (w464459 ω (e + j)) e j).trans ?_
    rw [mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => abs_le.2 ?_
    have h2 : (2 : ℝ) / p ^ (e + j) ≤ 2 / p ^ e :=
      div_le_div_of_nonneg_left zero_le_two (w654653 e)
        (pow_le_pow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) hm)
    constructor <;> linarith [w569586 ω e v, w937049 ω e v, w569586 ω (e + j) v, w937049 ω (e + j) v]
  obtain ⟨δ, hδ⟩ := cauchySeq_tendsto_of_complete hc
  have h0 : 0 ≤ δ := by
    refine ge_of_tendsto' hδ fun e => div_nonneg ?_ (w654653 e).le
    obtain ⟨f, g, h, h0⟩ := w686564 _ (w464459 ω e) N
    rw [w746312 h]
    exact_mod_cast h0
  exact ⟨⟨δ, h0⟩, hδ⟩

theorem w624278 (h : IsCoprime f g) {e : ℕ}
    (hlt : ∑ v ∈ N, |(ω v : ℝ) - a v / p ^ e| < w203314 a N f g / p ^ e) {F G : ℕ → (ZMod p)[X]}
    (hFG : ∀ m, w912014 (wt p ω m) N (F m) (G m)) : ∀ᶠ m in atTop, w689577 (F m) (G m) = w689577 f g := by
  obtain ⟨j₀, w095346⟩ := eventually_atTop.1 ((w847616 ω _ e).eventually_lt_const hlt)
  refine eventually_atTop.2 ⟨e + j₀, fun m hm => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_self_add.trans hm)
  have h1 := w095346 j (by omega)
  have h2 := (abs_le.1 (w811263 (N := N) a (wt p ω (e + j)) f g e j)).1
  have h3 : (0 : ℝ) < (w203314 (wt p ω (e + j)) N (expand _ (p ^ j) f) (expand _ (p ^ j) g) : ℝ) / p ^ (e + j) := by
    linarith
  rw [← w066640 f g j]
  refine w006643 (w464459 ω _) (hFG _) (h.map (expand (ZMod p) (p ^ j)).toRingHom) ?_
  exact_mod_cast (div_pos_iff_of_pos_right (w654653 _)).1 h3

theorem w441859 {δ : ℝ} (hδ : Tendsto (fun e => (w017850 (wt p ω e) N : ℝ) / p ^ e) atTop (𝓝 δ))
    (h0 : 0 < δ) : ∃ φ, ∀ F G : ℕ → (ZMod p)[X], (∀ m, w912014 (wt p ω m) N (F m) (G m)) →
      ∀ᶠ m in atTop, w689577 (F m) (G m) = φ := by
  have hz : Tendsto (fun e => ∑ v ∈ N, |(ω v : ℝ) - wt p ω e v / p ^ e|) atTop (𝓝 0) := by
    simpa [abs_sub_comm] using w847616 (N := N) ω (fun v => ω v) 0
  obtain ⟨e, he⟩ := (hz.eventually_lt hδ h0).exists
  obtain ⟨f, g, h, -⟩ := w686564 _ (w464459 ω e) N
  rw [w746312 h] at he
  exact ⟨w689577 f g, fun F G hFG => w624278 ω h.1 he hFG⟩

theorem w831618 (N : Finset (OnePoint (ZMod p))) :
    ∃ F G : ℕ → (ZMod p)[X], ∀ m, w912014 (wt p ω m) N (F m) (G m) := by
  choose F G h _ using fun m => w686564 _ (w464459 ω m) N
  exact ⟨F, G, h⟩
end Limit

end w357961.w080701.w946338
