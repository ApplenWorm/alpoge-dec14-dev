module

public import P.M29304

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : w838692 P B G)

theorem w549759 {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P} {y : V → P} (h : w671985 S y' T y)
    (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  obtain ⟨f, κ, c, K, hK, rfl⟩ := h.resolve_left h0
  have h1 : w532251 f κ c T ≠ 0 := fun h => h0 (by rw [h, w570612])
  obtain ⟨-, -, x₀, -⟩ := w198727.1 h1
  obtain ⟨s, α, β, L, rfl, rfl, H⟩ := hK.w300280 x₀
  refine le_trans ?_ (ψ.step _ (w552745 f κ c T) h1)
  rw [← ψ.push α _ h0, ← ψ.push β _ h1]
  refine ψ.res _ ⟨L, fun z w x => H _ x⟩ ?_
  obtain ⟨z, w, x, hx⟩ := w198727.1 h0
  exact w198727.2 ⟨z, w, fun _ => x, hx⟩

def w443571 (B : Type) (c : ℚ) : w889322 B Unit Unit Empty fun _ => Unit := w889322.w842520 B fun _ => c

theorem w986279 (c : ℚ) (y : Empty → P) : ψ.val (w443571 B c) y = 0 := ψ.w995867 _ _ fun u => u.elim

theorem w555434 (T : w889322 B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    w671985 (w443571 B (T z w x)) y₀ T y := by
  classical
  refine w671985.trans ?_ (w671985.v038025 (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  refine w671985.w030617 (.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl) fun _ _ _ => ?_
  simp only [w443571, w889322.w842520, w889322.v038025, prod_ite_zero, prod_const_one, mem_univ, forall_const, ← funext_iff]
  simp

open Classical in
def v493246 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : w889322 B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem w478610 (T : w889322 B Z W V X) : T = ∑ i, v493246 i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [v493246, Finset.sum_apply]

theorem w512539 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    w671985 (v493246 i c) y (w443571 B c) y₀ := by
  classical
  obtain ⟨z, w, x⟩ := i
  refine Or.inr ⟨fun b _ => z b, fun _ _ _ => (), fun b _ a => if a = w b then 1 else 0,
    fun a _ => ∏ v, if a v = x v then 1 else 0,
    Loc.v227210 _ fun v _ => w509897.v807956 (p := y v) fun a a' _ _ h _ => by rw [h v rfl], ?_⟩
  funext z' w' x'
  simp only [v493246, w384863, w142603, w532251, w443571, w889322.w842520, prod_ite_zero, prod_const_one, mem_univ, forall_const,
    ← funext_iff, Fintype.sum_unique, Prod.ext_iff, eq_comm (a := z)]
  by_cases hz : z' = z <;> by_cases hw : w' = w <;> by_cases hx : x' = x <;> simp [hz, hw, hx]

theorem v479103 (T : w889322 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]
  obtain ⟨z, w, x, h⟩ := w198727.1 h0
  rw [← w986279 ψ (T z w x) Empty.elim]
  exact w549759 ψ (w555434 T y _ z w x) (w198727.2 ⟨default, default, default, h⟩)

theorem w743379 {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P} {y : V → P} (h : w671985 S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases h0 : S = 0
  · rw [h0, ψ.zero]; exact v479103 ψ T y
  · exact w549759 ψ h h0

theorem w715016 {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P} {y : V → P} (h : w671985 S y' T y)
    (h' : w671985 T y S y') : ψ.val S y' = ψ.val T y := le_antisymm (w743379 ψ h) (w743379 ψ h')

theorem w178956 (T : w889322 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (w889322.w842520 B (T.v038025 u θ)) y ≤ ψ.val T y := w743379 ψ (w671985.v038025 u θ)

theorem w530107 {ι : Type} (t : Finset ι) (T : ι → w889322 B Z W V X) (y : V → P) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert i t hi ih =>
    rw [sum_insert hi] at h0 ⊢
    rw [card_insert_of_notMem hi]
    push_cast
    have ih' := ih fun j hj => h j (mem_insert_of_mem hj)
    have hi' := h i (mem_insert_self ..)
    have ht : 0 ≤ (t.card : ℝ) * e := by positivity
    by_cases h1 : T i = 0
    · rw [h1, zero_add] at h0 ⊢; linarith [ih' h0]
    by_cases h2 : ∑ i ∈ t, T i = 0
    · rw [h2, add_zero]; linarith [hi' h1]
    linarith [ψ.add y h1 h2 h0, ih' h2, hi' h1]

theorem v812981 (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → w889322 B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  have key := w530107 ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  have hc : (0 : ℝ) < Fintype.card ι := by
    rcases isEmpty_or_nonempty ι with _ | _
    · simp at h0
    · exact_mod_cast Fintype.card_pos
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ _ hG.ne'] at key
  linarith

theorem v570682 (hG : 0 < G) (T : w889322 B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases h0 : T = 0
  · rw [h0, ψ.zero]; exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  have := v812981 ψ hG (fun i => v493246 i (T i.1 i.2.1 i.2.2)) y (s := 0)
    (fun i _ => (w743379 ψ (w512539 i _ y Empty.elim)).trans (w986279 ψ _ _).le) (by rwa [← w478610])
  rwa [← w478610, zero_add] at this

theorem w085598 {Y : V → Type} {S : w889322 B Z W V X} {T : w889322 B Z' W' V Y} (hS : S ≠ 0) (hT : T ≠ 0) :
    S.w595371 T ≠ 0 := by
  obtain ⟨z, w, a, ha⟩ := w198727.1 hS
  obtain ⟨z', w', b, hb⟩ := w198727.1 hT
  exact w198727.2 ⟨fun n => (z n, z' n), fun n => (w n, w' n), fun v => (a v, b v), mul_ne_zero ha hb⟩

theorem w197305 {Y : V → Type} [∀ v, Fintype (Y v)] (S : w889322 B Z W V X) (T : w889322 B Z' W' V Y) (y : V → P) :
    w671985 (S.w595371 T) y (w661838 S T) (Sum.elim y y) :=
  w671985.w030617 (.refl _) id (g := fun a => v569708 (fun v => (a v).1) fun v => (a v).2)
    (fun v a a' H => by rcases v with v | v <;> simp [H v rfl]) fun _ _ _ => rfl

theorem w685236 {Y : V → Type} [∀ v, Fintype (Y v)] (S : w889322 B Z W V X) (T : w889322 B Z' W' V Y) (y : V → P) :
    w671985 (w661838 S T) (Sum.elim y y) (S.w595371 T) y :=
  w671985.w030617 (.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v a a' H => by simp only [H (.inl v) rfl, H (.inr v) rfl]) fun _ _ _ => rfl

theorem w039871 (h : V → V') (T : w889322 B Z W V X) (y : V' → P) : w671985 (T.push h) y T (y ∘ h) :=
  w671985.w030617 (.refl _) id (w163708.v074346 (h := h) (fun _ => rfl) fun v (a : ∀ v, X v) => a v) fun _ _ _ => rfl

theorem w037592 (h : V → V') (T : w889322 B Z W V X) (y : V' → P) : w671985 T (y ∘ h) (T.push h) y := by
  by_cases h0 : T = 0
  · exact Or.inl h0
  obtain ⟨-, -, x₀, -⟩ := w198727.1 h0
  refine w671985.w030617 (.refl _) id (g := fun a => w946033 h x₀ a) (fun v' a a' H => funext fun v => ?_) fun _ _ _ => ?_
  · by_cases w573381 : h v = v'
    · simp only [w946033, w573381, ite_true]; exact H v (congrArg y w573381)
    · simp only [w946033, w573381, ite_false]
  · simp [w889322.push, w357961.push, w946033]

theorem w621277 {S : w889322 B Z W V X} {T : w889322 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P) (y' : V' → P) :
    ψ.val (w661838 S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have l := w037592 (Sum.inl : V → V ⊕ V') S (Sum.elim y y')
  have r := w037592 (Sum.inr : V' → V ⊕ V') T (Sum.elim y y')
  have := ψ.mul (Sum.elim y y') (l.v915263 hS) (r.v915263 hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  refine Eq.trans (w715016 ψ ?_ ?_) this
  · exact (l.w159772.trans r.w368135).trans (w685236 ..)
  · exact (w197305 ..).trans ((w039871 ..).w159772.trans (w039871 ..).w368135)

def w265711 {n : ℕ} (T : Fin n → w889322 B Z W V X) : w889322 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem w006447 {n : ℕ} {T : Fin n → w889322 B Z W V X} (h : ∀ i, T i ≠ 0) : w265711 T ≠ 0 := by
  choose z w x hx using fun i => w198727.1 (h i)
  exact w198727.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v, prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem w649481 {n : ℕ} (T : Fin n → w889322 B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (w265711 T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    refine le_antisymm ?_ (v479103 ..)
    refine (w743379 ψ ?_).trans (w986279 ψ 1 Empty.elim).le
    exact w671985.w030617 (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
      simp [w265711, w443571, w889322.w842520]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h i.succ, ← ψ.mul y (h 0) (w006447 fun i => h i.succ)]
    refine w715016 ψ ?_ ?_
    · refine w671985.w030617 (Fin.consEquiv fun _ => Z).symm (fun w => (w 0, Fin.tail w))
        (w163708.v074346 (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a)) fun _ _ _ => ?_
      simp only [w265711, Fin.prod_univ_succ]; rfl
    · refine w671985.w030617 (Fin.consEquiv fun _ => Z) (fun w => Fin.cons w.1 w.2)
        (w163708.v074346 (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) => Fin.cons a.1 a.2)
        fun _ _ _ => ?_
      simp only [w265711, Fin.prod_univ_succ]; rfl

theorem pow (T : w889322 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.w857491 n) y = n * ψ.val T y := by
  by_cases h0 : T = 0
  · rcases n with _ | n
    · exact (w649481 ψ (fun _ : Fin 0 => T) Fin.elim0 y).trans (by simp)
    · have : T.w857491 (n + 1) = 0 := by funext z w x; simp [h0, w889322.w857491]
      rw [this, h0, ψ.zero, ψ.zero, mul_zero]
  · exact (w649481 ψ (fun _ : Fin n => T) (fun _ => h0) y).trans (by simp)

theorem w645728 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → w838692 P B G) : ∃ ψ : w838692 P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : w889322 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have lim : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : w889322 B Z W V X) (y : V → P),
      ∃ a, Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 a) := fun T y => by
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map fun i => (Ψ i).val T y)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun i => ⟨v479103 (Ψ i) T y, v570682 (Ψ i) hG T y⟩)))
    exact ⟨a, ha⟩
  choose val lim using @lim
  have ex : ∀ {f : ι → ℝ} {a}, Tendsto f 𝒰 (𝓝 a) →
      Tendsto (fun i => Real.exp (f i / G)) 𝒰 (𝓝 (Real.exp (a / G))) := fun h => (h.div_const G).rexp
  refine ⟨⟨@val, fun y => ?_, fun y h h0 => ?_, fun y h h0 => ?_, fun y hS hT => ?_, fun h _ y h0 => ?_,
    fun T y h => ?_, fun y hS hT h => ?_⟩, @lim⟩
  · exact tendsto_nhds_unique (lim _ y) (by simp only [w838692.zero]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).res y h h0
  · exact le_of_tendsto_of_tendsto' (lim _ y) (lim _ y) fun i => (Ψ i).step y h h0
  · exact tendsto_nhds_unique (lim _ y) (by simp only [w838692.mul _ y hS hT]; exact (lim _ y).add (lim _ y))
  · exact tendsto_nhds_unique (lim _ y) (by simp only [w838692.push _ h y h0]; exact lim _ _)
  · exact tendsto_nhds_unique (lim _ y) (by simp only [w838692.w995867 _ T y h]; exact tendsto_const_nhds)
  · exact le_of_tendsto_of_tendsto' (ex (lim _ y)) ((ex (lim _ y)).add (ex (lim _ y)))
      fun i => (Ψ i).add y hS hT h

end w357961.v174784.w918413
