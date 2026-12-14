module

public import P.M63189

@[expose] public section

open Filter Topology Finset
noncomputable section
namespace w357961.w226869
open w932335

variable {Ω Ω' α β ι : Type*} [Fintype Ω] [Fintype Ω']

theorem w005883 (p : Ω → Prop) [DecidablePred p] : v780494 p = #(univ.filter p) / Fintype.card Ω := by
  unfold v780494; congr

theorem w262259 {p q : Ω → Prop} (h : ∀ ω, p ω ↔ q ω) : v780494 p = v780494 q :=
  congrArg v780494 (funext fun ω => propext (h ω))

theorem w344807 {p q : Ω → Prop} (h : ∀ ω, p ω → q ω) : v780494 p ≤ v780494 q := by
  classical
  rw [w005883, w005883]
  gcongr
  exact h _

theorem w521121 (s : Finset ι) (p : ι → Ω → Prop) : v780494 (fun ω => ∃ i ∈ s, p i ω) ≤ ∑ i ∈ s, v780494 (p i) := by
  classical
  simp only [w005883, ← sum_div]
  have : (univ.filter fun ω => ∃ i ∈ s, p i ω) = s.biUnion fun i => univ.filter (p i) := by
    ext ω; simp
  rw [this]
  gcongr
  exact_mod_cast card_biUnion_le

theorem w653800 (e : Ω ≃ Ω') (p : Ω' → Prop) : v780494 (fun ω => p (e ω)) = v780494 p := by
  classical
  rw [w005883, w005883, Fintype.card_congr e]
  congr 2
  exact card_equiv e (by simp)

theorem w433964 [Fintype β] (A : Ω → β) (p : β → Prop) [DecidablePred p] :
    v780494 (fun ω => p (A ω)) = ∑ b with p b, v780494 fun ω => A ω = b := by
  classical
  simp only [w005883, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := A) (t := univ.filter p) (fun ω hω => by simpa using hω), Nat.cast_sum]
  refine sum_congr rfl fun b hb => ?_
  congr 2
  ext ω
  simpa using fun h : A ω = b => h ▸ (mem_filter.1 hb).2

theorem w286384 (w644953 : Ω) : v780494 (fun ω => ω = w644953) = 1 / Fintype.card Ω := by
  classical
  have : (univ.filter fun ω => ω = w644953) = {w644953} := by ext ω; simp
  rw [w005883, this, card_singleton, Nat.cast_one]

theorem w378202 {G G' : Type*} [AddGroup G] [AddGroup G'] [Fintype G] [Fintype G'] (f : G →+ G')
    (hf : Function.Surjective f) (p : G' → Prop) : v780494 (fun a => p (f a)) = v780494 p := by
  classical
  have fib : ∀ b, v780494 (fun a => f a = b) = v780494 fun a => f a = 0 := fun b => by
    rw [w005883, w005883, AddMonoidHom.card_fiber_eq_of_mem_range f (hf b) (hf 0)]
  have one : (1 : ℝ) = Fintype.card G' * v780494 fun a => f a = 0 := by
    have := w433964 f fun _ => True
    simp only [fib, filter_true, sum_const, card_univ, nsmul_eq_mul] at this
    rw [← this, w005883]
    simp
  have pos : (Fintype.card G' : ℝ) ≠ 0 := by simp
  rw [w433964, w005883 p]
  simp only [fib, sum_const, nsmul_eq_mul]
  rw [eq_div_iff pos, mul_assoc, mul_comm _ (Fintype.card G' : ℝ), ← one, mul_one]

theorem w022257 [Fintype ι] [DecidableEq ι] [Fintype α] (p : ι → α → Prop) :
    v780494 (fun a : ι → α => ∀ i, p i (a i)) = ∏ i, v780494 (p i) := by
  classical
  have : (univ.filter fun a : ι → α => ∀ i, p i (a i)) = Fintype.piFinset fun i => univ.filter (p i) := by
    ext a; simp
  simp only [w005883, this, Fintype.card_piFinset, prod_div_distrib]
  simp

theorem w536886 (Y : Ω → α) (s : Finset α) (hs : ∀ ω, Y ω ∈ s) :
    H Y = ∑ a ∈ s, Real.negMulLog (v780494 fun ω => Y ω = a) := by
  classical
  unfold H
  refine sum_subset (fun a ha => ?_) fun a _ ha => ?_
  · obtain ⟨ω, -, rfl⟩ := mem_image.1 (by convert ha)
    exact hs ω
  · have : (univ.filter fun ω => Y ω = a) = ∅ := filter_eq_empty_iff.2 fun ω _ e => ha (by simp [← e])
    simp [w005883, this]

theorem w689912 [Fintype β] {Θ : ℕ → Type*} [∀ k, Fintype (Θ k)] (A : ∀ k, Θ k → β)
    (h : ∀ b, Tendsto (fun k => v780494 fun ω => A k ω = b) atTop (𝓝 (1 / Fintype.card β))) (φ : β → α) :
    Tendsto (fun k => H fun ω => φ (A k ω)) atTop (𝓝 (H φ)) := by
  classical
  have mem : ∀ b, φ b ∈ univ.image φ := fun b => mem_image_of_mem _ (mem_univ b)
  simp only [w536886 φ _ mem, fun k => w536886 (fun ω => φ (A k ω)) _ fun ω => mem _]
  refine tendsto_finsetSum _ fun a _ => (Real.continuous_negMulLog.tendsto _).comp ?_
  simp only [fun k => w433964 (A k) fun b => φ b = a]
  rw [w433964 (fun b : β => b) fun b => φ b = a]
  simp only [w286384]
  exact tendsto_finsetSum _ fun b _ => h b

theorem w220230 [Fintype β] (f f' : Ω → β) : ∃ e : Equiv.Perm Ω,
    v780494 (fun ω => f' (e ω) ≠ f ω) ≤ ∑ b, |v780494 (fun ω => f ω = b) - v780494 fun ω => f' ω = b| := by
  classical
  have sub : ∀ (g : Ω → β) (b : β) (n : ℕ), n ≤ #(univ.filter fun ω => g ω = b) →
      ∃ s : Finset Ω, (∀ ω ∈ s, g ω = b) ∧ #s = n := fun g b n hn =>
    let ⟨s, hs, hc⟩ := exists_subset_card_eq hn
    ⟨s, fun ω hω => (mem_filter.1 (hs hω)).2, hc⟩
  set c : β → ℕ := fun b => #(univ.filter fun ω => f ω = b)
  set c' : β → ℕ := fun b => #(univ.filter fun ω => f' ω = b)
  choose s hs hc using fun b => sub f b (min (c b) (c' b)) (min_le_left _ _)
  choose s' hs' hc' using fun b => sub f' b (min (c b) (c' b)) (min_le_right _ _)
  have fib : ∀ (g : Ω → β) (s : β → Finset Ω), (∀ b, ∀ ω ∈ s b, g ω = b) → ∀ b,
      Fintype.card {x : {ω // ω ∈ s (g ω)} // g x = b} = #(s b) := fun g s hs b => by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun x => ⟨x.1.1, by have := x.1.2; rwa [x.2] at this⟩,
      fun y => ⟨⟨y.1, by rw [hs b y.1 y.2]; exact y.2⟩, hs b y.1 y.2⟩, fun _ => rfl, fun _ => rfl⟩
  let e₀ : {ω // ω ∈ s (f ω)} ≃ {ω // ω ∈ s' (f' ω)} :=
    Equiv.ofFiberEquiv (f := fun x => f x) (g := fun x => f' x) fun b =>
      Fintype.equivOfCardEq (by rw [fib f s hs, fib f' s' hs', hc, hc'])
  refine ⟨e₀.extendSubtype, (w344807 (q := fun ω => ∃ b ∈ univ, f ω = b ∧ ω ∉ s b) fun ω hω => ?_).trans
    ((w521121 _ _).trans (sum_le_sum fun b _ => ?_))⟩
  · refine ⟨f ω, mem_univ _, rfl, fun mem => hω ?_⟩
    rw [e₀.extendSubtype_apply_of_mem ω mem]
    exact Equiv.ofFiberEquiv_map (f := fun x : {ω // ω ∈ s (f ω)} => f x)
      (g := fun x : {ω // ω ∈ s' (f' ω)} => f' x) _ ⟨ω, mem⟩
  · have : (univ.filter fun ω => f ω = b ∧ ω ∉ s b) = (univ.filter fun ω => f ω = b) \ s b := by
      ext ω; simp
    rw [w005883, w005883, w005883, this, card_sdiff_of_subset fun ω hω => by simpa using hs b ω hω, hc, ← sub_div,
      abs_div, Nat.abs_cast, Nat.cast_sub (min_le_left _ _), Nat.cast_min]
    gcongr
    change (c b : ℝ) - min (c b : ℝ) (c' b) ≤ |(c b : ℝ) - c' b|
    rcases le_total (c b : ℝ) (c' b) with h | h
    · simp [h]
    · rw [min_eq_right h]; exact le_abs_self _

theorem w455721 (n : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ {Ω α : Type} [Fintype Ω] (Y Z : Ω → α)
    (s : Finset α), #s ≤ n → (∀ ω, Y ω ∈ s) → v780494 (fun ω => Y ω ≠ Z ω) ≤ δ → w589353 Y Z ≤ ε := by
  have cont : Continuous fun p : ℝ => Real.binEntropy p + p * Real.log n := by
    have := Real.binEntropy_continuous
    fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 cont 0 ε hε
  refine ⟨δ / 2, half_pos hδ, fun Y Z s hn hs hp => (w376791 Y Z id s hs).trans ?_⟩
  have h₀ := w814336 fun ω => Y ω ≠ Z ω
  have := h (v780494 fun ω => Y ω ≠ Z ω) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h₀]; linarith)
  simp only [Real.binEntropy_zero, zero_mul, add_zero, Real.dist_eq, sub_zero] at this
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ h₀)) ((le_abs_self _).trans this.le)
  rcases (#s).eq_zero_or_pos with h0 | pos
  · simpa [h0] using Real.log_natCast_nonneg n
  · exact Real.log_le_log (by exact_mod_cast pos) (by exact_mod_cast hn)

end w357961.w226869
