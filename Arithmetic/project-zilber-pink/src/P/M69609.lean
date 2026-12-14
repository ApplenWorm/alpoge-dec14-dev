module

public import P.M29304

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable (ψ : w838692 P B G)


private theorem w107644 {T : w889322 B Z W V X} (h : V → V') (hT : T ≠ 0) : T.push h ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := w198727.1 hT
  exact w198727.2 ⟨z, w, fun _ => x, hx⟩

theorem w549759 {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P} {y : V → P}
    (h : w671985 S y' T y) (h0 : S ≠ 0) : ψ.val S y' ≤ ψ.val T y := by
  classical
  rcases h with h | ⟨f, κ, c, K, hK, rfl⟩
  · exact absurd h h0
  have hs : w532251 f κ c T ≠ 0 := fun e => h0 (by rw [e, w570612])
  obtain ⟨-, -, x₀, -⟩ := w198727.1 hs
  obtain ⟨s, α, β, L, hα, hβ, hL⟩ := hK.w300280 x₀
  subst hα hβ
  exact (ψ.push α _ h0).symm.trans_le
    ((ψ.res _ (by exact ⟨L, fun _ _ x => hL _ x⟩) (w107644 α h0)).trans
    ((ψ.push β _ hs).trans_le (ψ.step _ (w552745 f κ c T) hs)))

def w443571 (B : Type) (c : ℚ) : w889322 B Unit Unit Empty fun _ => Unit := w889322.w842520 B fun _ => c

theorem w986279 (c : ℚ) (y : Empty → P) : ψ.val (w443571 B c) y = 0 :=
  ψ.w995867 _ y fun u => u.elim

theorem w555434 (T : w889322 B Z W V X) (y : V → P) (y₀ : Empty → P) (z w x) :
    w671985 (w443571 B (T z w x)) y₀ T y := by
  classical
  refine w671985.trans (w671985.w030617 (Equiv.refl _) id (g := fun _ => x) (fun _ _ _ _ => rfl)
    fun _ _ _ => ?_)
    (w671985.v038025 (fun b _ => w b) fun b a => if a = z b then 1 else 0)
  simp [w443571, w889322.w842520, w889322.v038025, prod_ite_zero, ← funext_iff]

open Classical in
def v493246 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) : w889322 B Z W V X :=
  fun z w x => if (z, w, x) = i then c else 0

theorem w478610 (T : w889322 B Z W V X) : T = ∑ i, v493246 i (T i.1 i.2.1 i.2.2) := by
  funext z w x
  simp [v493246, Finset.sum_apply]

theorem w512539 (i : (B → Z) × (B → W) × ∀ v, X v) (c : ℚ) (y : V → P) (y₀ : Empty → P) :
    w671985 (v493246 i c) y (w443571 B c) y₀ := by
  classical
  refine Or.inr ⟨fun b _ => i.1 b, fun _ _ _ => (), fun b _ a => if a = i.2.1 b then 1 else 0,
    fun a _ => ∏ v, if a v = i.2.2 v then 1 else 0,
    Loc.v227210 univ fun v _ => w509897.v807956 (p := y v) fun a a' _ _ ha _ => by simp only [ha v rfl], ?_⟩
  funext z w x
  obtain ⟨z₀, w₀, x₀⟩ := i
  simp only [v493246, w384863, w142603, w532251, w443571, w889322.w842520, Fintype.sum_unique,
    prod_ite_zero, prod_const_one,
    mem_univ, forall_const, Prod.mk.injEq]
  simp only [← funext_iff]
  split_ifs <;> simp_all [eq_comm]

theorem v479103 (T : w889322 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
  obtain ⟨z, w, x, hx⟩ := w198727.1 hT
  simpa [w986279] using w549759 ψ (w555434 T y (fun e => e.elim) z w x)
    (w450974.2 (Function.ne_iff.2 ⟨fun e => e.elim, hx⟩))

theorem w743379 {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P} {y : V → P}
    (h : w671985 S y' T y) :
    ψ.val S y' ≤ ψ.val T y := by
  by_cases hS : S = 0
  · rw [hS, ψ.zero]
    exact v479103 ψ T y
  · exact w549759 ψ h hS

theorem w715016 {S : w889322 B Z' W' V' X'} {T : w889322 B Z W V X} {y' : V' → P} {y : V → P}
    (h : w671985 S y' T y) (h' : w671985 T y S y') : ψ.val S y' = ψ.val T y :=
  le_antisymm (w743379 ψ h) (w743379 ψ h')

theorem w178956 (T : w889322 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (w889322.w842520 B (T.v038025 u θ)) y ≤ ψ.val T y :=
  w743379 ψ (w671985.v038025 u θ)

theorem w530107 {ι : Type} (t : Finset ι) (T : ι → w889322 B Z W V X) (y : V → P) {e : ℝ}
    (he : 0 ≤ e)
    (h : ∀ i ∈ t, T i ≠ 0 → Real.exp (ψ.val (T i) y / G) ≤ e) (h0 : ∑ i ∈ t, T i ≠ 0) :
    Real.exp (ψ.val (∑ i ∈ t, T i) y / G) ≤ t.card * e := by
  classical
  induction t using Finset.induction_on with
  | empty => simp at h0
  | insert a s ha ih =>
    have ih := fun h0 => ih (fun i hi => h i (mem_insert_of_mem hi)) h0
    rw [sum_insert ha] at h0 ⊢
    rw [card_insert_of_notMem ha, Nat.cast_succ]
    by_cases hA : T a = 0
    · rw [hA, zero_add] at h0 ⊢
      linarith [ih h0]
    by_cases hR : ∑ i ∈ s, T i = 0
    · rw [hR, add_zero]
      linarith [h a (mem_insert_self a s) hA, mul_nonneg s.card.cast_nonneg he]
    linarith [ψ.add y hA hR h0, h a (mem_insert_self a s) hA, ih hR]

theorem v812981 (hG : 0 < G) {ι : Type} [Fintype ι] (T : ι → w889322 B Z W V X) (y : V → P) {s : ℝ}
    (h : ∀ i, T i ≠ 0 → ψ.val (T i) y ≤ s) (h0 : ∑ i, T i ≠ 0) :
    ψ.val (∑ i, T i) y ≤ s + G * Real.log (Fintype.card ι) := by
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have := w530107 ψ univ T y (Real.exp_pos (s / G)).le
    (fun i _ hi => Real.exp_le_exp.2 (div_le_div_of_nonneg_right (h i hi) hG.le)) h0
  rw [card_univ, ← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, div_le_iff₀ hG, add_mul,
    div_mul_cancel₀ s hG.ne'] at this
  linarith

theorem v570682 (hG : 0 < G) (T : w889322 B Z W V X) (y : V → P) :
    ψ.val T y ≤ G * Real.log (Fintype.card ((B → Z) × (B → W) × (∀ v, X v))) := by
  by_cases hT : T = 0
  · rw [hT, ψ.zero]
    exact mul_nonneg hG.le (Real.log_natCast_nonneg _)
  rw [w478610 T] at hT ⊢
  simpa using v812981 ψ hG _ y (s := 0)
    (fun i _ => (w743379 ψ (w512539 i _ y fun e => e.elim)).trans (w986279 ψ _ _).le) hT

theorem w085598 {Y : V → Type} {S : w889322 B Z W V X} {T : w889322 B Z' W' V Y}
    (hS : S ≠ 0) (hT : T ≠ 0) : S.w595371 T ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := w198727.1 hS
  obtain ⟨z', w', x', hx'⟩ := w198727.1 hT
  exact w198727.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), fun v => (x v, x' v),
    mul_ne_zero hx hx'⟩

theorem w197305 {Y : V → Type} [∀ v, Fintype (Y v)] (S : w889322 B Z W V X) (T : w889322 B Z' W' V Y)
    (y : V → P) :
    w671985 (S.w595371 T) y (w661838 S T) (Sum.elim y y) :=
  w671985.w030617 (Equiv.refl _) id (g := fun a => v569708 (fun v => (a v).1) fun v => (a v).2)
    (by rintro (v | v) a a' H <;> simp only [v569708, H v rfl]) fun _ _ _ => rfl

theorem w685236 {Y : V → Type} [∀ v, Fintype (Y v)] (S : w889322 B Z W V X) (T : w889322 B Z' W' V Y)
    (y : V → P) :
    w671985 (w661838 S T) (Sum.elim y y) (S.w595371 T) y :=
  w671985.w030617 (Equiv.refl _) id (g := fun a v => (a (.inl v), a (.inr v)))
    (fun v _ _ H => Prod.ext (H (.inl v) rfl) (H (.inr v) rfl)) fun _ _ _ => rfl

theorem w039871 (h : V → V') (T : w889322 B Z W V X) (y : V' → P) : w671985 (T.push h) y T (y ∘ h) :=
  w671985.w030617 (Equiv.refl _) id (w163708.v074346 (fun _ => rfl) fun v (a : ∀ v, X v) => a v)
    fun _ _ _ => rfl

theorem w037592 (h : V → V') (T : w889322 B Z W V X) (y : V' → P) : w671985 T (y ∘ h) (T.push h) y := by
  by_cases hT : T = 0
  · exact Or.inl hT
  obtain ⟨-, -, x₀, -⟩ := w198727.1 hT
  refine w671985.w030617 (Equiv.refl _) id (g := w946033 h x₀) (fun v a a' H => funext fun u => ?_)
    fun _ _ x => ?_
  · unfold w946033
    split_ifs with e
    exacts [H u (by simp [e]), rfl]
  · simp [w889322.push, w357961.push, w946033]

theorem w621277 {S : w889322 B Z W V X} {T : w889322 B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) : ψ.val (w661838 S T) (Sum.elim y y') = ψ.val S y + ψ.val T y' := by
  have := ψ.mul (Sum.elim y y') (w107644 Sum.inl hS) (w107644 Sum.inr hT)
  rw [ψ.push _ _ hS, ψ.push _ _ hT] at this
  exact (w715016 ψ (((w037592 Sum.inl S _).w159772.trans
    (w037592 Sum.inr T _).w368135).trans
    (w685236 _ _ _)) ((w197305 _ _ _).trans ((w039871 Sum.inr T _).w368135.trans
    (w039871 Sum.inl S _).w159772))).trans this

def w265711 {n : ℕ} (T : Fin n → w889322 B Z W V X) :
    w889322 B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
  fun z w x => ∏ i, T i (fun b => z b i) (fun b => w b i) fun v => x v i

theorem w006447 {n : ℕ} {T : Fin n → w889322 B Z W V X} (h : ∀ i, T i ≠ 0) : w265711 T ≠ 0 := by
  choose z w x hx using fun i => w198727.1 (h i)
  exact w198727.2 ⟨fun b i => z i b, fun b i => w i b, fun v i => x i v,
    prod_ne_zero_iff.2 fun i _ => hx i⟩

theorem w649481 {n : ℕ} (T : Fin n → w889322 B Z W V X) (h : ∀ i, T i ≠ 0) (y : V → P) :
    ψ.val (w265711 T) y = ∑ i, ψ.val (T i) y := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_zero]
    refine le_antisymm ((w743379 ψ (w671985.w030617 (Equiv.ofUnique _ Unit) (fun _ => ())
      (g := fun _ e => e.elim) (fun v => v.elim) fun _ _ _ => ?_
      : w671985 _ _ (w443571 B 1) fun e => e.elim)).trans
      (w986279 ψ 1 _).le) (v479103 ψ _ y)
    simp [w265711, w443571, w889322.w842520]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih _ fun i => h _, ← ψ.mul y (h 0) (w006447 fun i => h _)]
    refine w715016 ψ (w671985.w030617 (Fin.consEquiv fun _ => Z).symm (fun a => (a 0, Fin.tail a))
      (w163708.v074346 (h := id) (fun _ => rfl) fun v (a : Fin (n + 1) → X v) => (a 0, Fin.tail a))
      fun _ _ _ => ?_)
      (w671985.w030617 (Fin.consEquiv fun _ => Z) (fun a => Fin.cons a.1 a.2)
      (w163708.v074346 (h := id) (fun _ => rfl) fun v (a : X v × (Fin n → X v)) =>
        (Fin.cons a.1 a.2 : Fin (n + 1) → X v)) fun _ _ _ => ?_) <;>
    simp [w265711, w889322.w595371, w357961.w595371, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]

theorem pow (T : w889322 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.w857491 n) y = n * ψ.val T y := by
  by_cases hT : T = 0
  · subst hT
    rcases n with _ | n
    · exact (w649481 ψ (fun _ => (0 : w889322 B Z W V X)) Fin.elim0 y).trans (by simp)
    · have : (0 : w889322 B Z W V X).w857491 (n + 1) = 0 := by
        funext z w x
        simp [w889322.w857491, Fin.prod_univ_succ]
      simp [this, ψ.zero]
  · rw [show T.w857491 n = w265711 fun _ => T from rfl, w649481 ψ _ fun _ => hT]
    simp

theorem w645728 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → w838692 P B G) :
    ∃ ψ : w838692 P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : w889322 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) := by
  have key : ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
      [∀ v, Fintype (X v)] (T : w889322 B Z W V X) (y : V → P),
      Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (limUnder 𝒰 fun i => (Ψ i).val T y)) := fun T y => by
    obtain ⟨L, -, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun i => (Ψ i).val T y)
      (Ultrafilter.mem_map.2 (Filter.univ_mem' fun i => ⟨v479103 (Ψ i) T y, v570682 (Ψ i) hG T y⟩))
    exact tendsto_nhds_limUnder ⟨L, by rwa [Ultrafilter.coe_map] at hL⟩
  refine ⟨⟨fun T y => limUnder 𝒰 fun i => (Ψ i).val T y, fun y => ?_, fun y hr h0 => ?_,
    fun y hr h0 => ?_, fun y hS hT => ?_, fun h T y hT => ?_, fun T y hy => ?_,
    fun y hS hT h0 => ?_⟩, key⟩
  · exact tendsto_nhds_unique (key 0 y) (tendsto_const_nhds.congr fun i => ((Ψ i).zero y).symm)
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).res y hr h0
  · exact le_of_tendsto_of_tendsto' (key _ y) (key _ y) fun i => (Ψ i).step y hr h0
  · exact tendsto_nhds_unique (key _ y)
      (((key _ y).add (key _ y)).congr fun i => ((Ψ i).mul y hS hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      ((key _ (y ∘ h)).congr fun i => ((Ψ i).push h y hT).symm)
  · exact tendsto_nhds_unique (key _ y)
      (tendsto_const_nhds.congr fun i => ((Ψ i).w995867 T y hy).symm)
  · exact le_of_tendsto_of_tendsto' ((key _ y).div_const G).rexp
      (((key _ y).div_const G).rexp.add ((key _ y).div_const G).rexp)
      fun i => (Ψ i).add y hS hT h0

end w357961.v174784.w918413
