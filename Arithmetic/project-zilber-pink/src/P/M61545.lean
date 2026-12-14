import P.M38515
import P.M32929
import P.M18852

set_option autoImplicit false
noncomputable section
namespace w175273.Sc
section
open Set Filter Topology w581521 w581521.v783488
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E} (o : IsOpen Ω) (c : IsPreconnected Ω)
include o c
theorem v224196 {f g : E → ℂ} (a : AnalyticOnNhd ℂ f Ω) (b : AnalyticOnNhd ℂ g Ω) (x : ∃ v ∈ Ω, f v ≠ 0) (y : ∃ v ∈ Ω, g v ≠ 0) :
    ∃ v ∈ Ω, f v * g v ≠ 0 := by
  obtain ⟨v, m, x⟩ := x
  obtain ⟨w, m', y⟩ := y
  by_contra n
  exact y (b.eqOn_zero_of_preconnected_of_eventuallyEq_zero c m (((o.eventually_mem m).and
    ((a v m).continuousAt.eventually_ne x)).mono fun u t => by_contra fun z => n ⟨u, t.1, mul_ne_zero t.2 z⟩) m')
theorem v896483 {ι : Type} (s : Finset ι) {f : ι → E → ℂ} (ne : Ω.Nonempty) (a : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) Ω)
    (x : ∀ i ∈ s, ∃ v ∈ Ω, f i v ≠ 0) : ∃ v ∈ Ω, ∏ i ∈ s, f i v ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ne.imp fun v m => ⟨m, by simp⟩
  | insert i s n ih =>
    rw [Finset.forall_mem_insert] at a x
    simpa only [Finset.prod_insert n] using
      v224196 o c a.1 (fun v m => Finset.analyticAt_fun_prod s fun j t => a.2 j t v m) x.1 (ih a.2 x.2)
end
variable {A : Type} {R : Subalgebra ℂ (A → ℂ)} {O : Set A} {φ : A → ℂ}
theorem w047497 {d : Type} {a : A → d → ℂ} (h : ∀ i, (fun u => a u i) ∈ R) (P : MvPolynomial d ℂ) :
    (fun u => MvPolynomial.eval (a u) P) ∈ R := by
  induction P using MvPolynomial.induction_on with
  | C t => simp only [MvPolynomial.eval_C]; exact R.algebraMap_mem t
  | add P Q a b => simp only [map_add]; exact R.add_mem a b
  | mul_X P i a => simp only [map_mul, MvPolynomial.eval_X]; exact R.mul_mem a (h i)
def Q (R : Subalgebra ℂ (A → ℂ)) (O : Set A) : Subalgebra ℂ (A → ℂ) where
  carrier := {φ | ∃ d ∈ R, ∃ F ∈ R, ∀ x ∈ O, d x ≠ 0 ∧ φ x * d x = F x}
  mul_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, mul_mem b b', fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  add_mem' := fun ⟨_, a, _, b, h⟩ ⟨_, a', _, b', h'⟩ => ⟨_, mul_mem a a', _, add_mem (mul_mem b a') (mul_mem b' a), fun x m =>
    ⟨mul_ne_zero (h x m).1 (h' x m).1, by simp only [Pi.mul_apply, Pi.add_apply, ← (h x m).2, ← (h' x m).2]; ring⟩⟩
  algebraMap_mem' := fun c => ⟨1, one_mem _, _, R.algebraMap_mem c, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem w908427 (h : φ ∈ R) : φ ∈ Q R O := ⟨1, one_mem _, _, h, fun _ _ => ⟨one_ne_zero, mul_one _⟩⟩
theorem w048207 (h : φ ∈ R) (n : ∀ x ∈ O, φ x ≠ 0) : (fun x => (φ x)⁻¹) ∈ Q R O :=
  ⟨_, h, 1, one_mem _, fun x m => ⟨n x m, inv_mul_cancel₀ (n x m)⟩⟩
theorem w826529 {φ' : A → ℂ} (h : φ ∈ Q R O) (e : ∀ x ∈ O, φ' x = φ x) : φ' ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨d, a, F, b, fun x m => e x m ▸ h x m⟩
theorem w870480 {t : A → A} (h : φ ∈ Q R O) (r : ∀ F ∈ R, (fun x => F (t x)) ∈ R) (m : MapsTo t O O) : (fun x => φ (t x)) ∈ Q R O :=
  let ⟨d, a, F, b, h⟩ := h; ⟨_, r d a, _, r F b, fun _ u => h _ (m u)⟩

variable (w341874 : w447751) {G : w207321} {m : Type} [Fintype m] (U : w369767 G m) {P : Ideal (MvPolynomial m ℂ)} (z : w067645 U P)
  (c : IsPreconnected U.Ω) (ne : U.Ω.Nonempty)
include w341874 z c ne
theorem w743974 {φ : w541248 G → ℂ} (a : AnalyticOnNhd ℂ φ U.Ω) (t : w733139 U φ) {ι : Type} (s : Finset ι) {f : ι → w541248 G → ℂ}
    (b : ∀ i ∈ s, AnalyticOnNhd ℂ (f i) U.Ω) (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (w177209 γ v) = f i v) :
    ∃ P' : Ideal (MvPolynomial (Option m) ℂ), MvPolynomial.zeroLocus ℂ P' = (fun v o => Option.elim o (φ v) (U.x v)) '' U.Ω := by
  have mu : ∀ γ', ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, w177209 (γ' * γ) v = w177209 γ' (w177209 γ v) := fun γ' γ u v m =>
    (((w345179 G v).2 γ (U.w795163 γ u v m)).2.2.2 γ').2
  let Λ : Subgroup (w467740 G) :=
    { carrier := {γ | γ ∈ U.Γ ∧ ∀ v ∈ U.Ω, φ (w177209 γ v) = φ v}
      one_mem' := ⟨one_mem _, fun v _ => congrArg φ (w345179 G v).1⟩
      mul_mem' := fun x y => ⟨mul_mem x.1 y.1, fun v m => by rw [mu _ _ y.1 v m, x.2 _ (U.w050415 _ y.1 v m).1, y.2 v m]⟩
      inv_mem' := fun x => ⟨inv_mem x.1, fun v m => by
        rw [← x.2 _ (U.w050415 _ (inv_mem x.1) v m).1, ← mu _ _ (inv_mem x.1) v m, mul_inv_cancel, (w345179 G v).1]⟩ }
  have k : ∀ γ : U.Γ, ∃ i : s, ∀ v ∈ U.Ω, φ (w177209 γ.1⁻¹ v) = f i v := fun γ => by_contra fun n => by
    obtain ⟨v, m, e⟩ := v896483 U.isOpen c s (f := fun i v => φ (w177209 γ.1⁻¹ v) - f i v) ne (fun i u v m =>
      ((a _ (U.w050415 _ (inv_mem γ.2) v m).1).comp ((w345179 G v).2 _ (U.w795163 _ (inv_mem γ.2) v m)).1).sub (b i u v m))
      fun i u => by_contra fun y => n ⟨⟨i, u⟩, fun v m => by_contra fun w => y ⟨v, m, sub_ne_zero.2 w⟩⟩
    obtain ⟨i, u, w⟩ := h _ (inv_mem γ.2) v m
    exact Finset.prod_ne_zero_iff.1 e i u (sub_eq_zero.2 w)
  choose k hk using k
  have : Finite (U.Γ ⧸ Λ.subgroupOf U.Γ) := .of_injective (fun q => k q.out) fun q q' (e : k _ = k _) =>
    (QuotientGroup.out_eq' q).symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 <| show (q.out⁻¹ * q'.out).1 ∈ Λ from ⟨(q.out⁻¹ * q'.out).2, fun v m => by
      have s := (U.w050415 _ q'.out.2 v m).1
      refine (congrArg φ (mu q.out.1⁻¹ _ q'.out.2 v m)).trans ?_
      rw [hk _ _ s, e, ← hk _ _ s, ← mu _ _ q'.out.2 v m, inv_mul_cancel, (w345179 G v).1]⟩)).trans (QuotientGroup.out_eq' q'))
  obtain ⟨U', -, e1, e2, P', -, w694113⟩ := w341874 G m U P Λ φ z c (fun _ u => u.1) Subgroup.finiteIndex_of_finite_quotient a (fun _ u => u.2) t
  exact ⟨P', by rw [w694113, e1, e2]⟩
theorem v036057 {ν : w541248 G → A} {x : A → m → ℂ} (w464246 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) U.Ω) (no : MapsTo ν U.Ω O)
    (w093729 : ∀ v ∈ U.Ω, U.x v = x (ν v)) (w959722 : ∀ i, (fun p => x p i) ∈ Q R O) (w733864 : φ ∈ Q R O) (t : w733139 U fun v => φ (ν v))
    {ι : Type} (s : Finset ι) {f : ι → A → ℂ} (b : ∀ i ∈ s, f i ∈ Q R O)
    (h : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, ∃ i ∈ s, φ (ν (w177209 γ v)) = f i (ν v)) {q} (hq : q ∈ O)
    (n : ∀ v ∈ U.Ω, x (ν v) = x q → φ (ν v) ≠ φ q) :
    ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ O, ∀ v ∈ U.Ω, x p = x (ν v) → φ p = φ (ν v) → F p = 0 := by
  have w564880 : ∀ φ ∈ Q R O, AnalyticOnNhd ℂ (fun v => φ (ν v)) U.Ω := fun φ ⟨d, a, F, b, h⟩ v m =>
    ((w464246 F b v m).div (w464246 d a v m) (h _ (no m)).1).congr ((U.isOpen.eventually_mem m).mono fun w u =>
      (div_eq_iff (h _ (no u)).1).2 (h _ (no u)).2.symm)
  obtain ⟨P', e⟩ := w743974 w341874 U z c ne (w564880 φ w733864) t s (fun i u => w564880 _ (b i u)) h
  obtain ⟨T, t1, t2⟩ : ∃ T ∈ P', MvPolynomial.eval (fun o => Option.elim o (φ q) (x q)) T ≠ 0 := by_contra fun y =>
    let ⟨v, m, w⟩ := e.subset (show (fun o => Option.elim o (φ q) (x q)) ∈ _ from fun T u => by_contra fun w => y ⟨T, u, w⟩)
    n v m ((w093729 v m).symm.trans (funext fun i => congrFun w (some i))) (congrFun w none)
  obtain ⟨d, -, F, b, k⟩ := w047497 (R := Q R O) (a := fun p o => Option.elim o (φ p) (x p)) (Option.rec w733864 w959722) T
  refine ⟨F, b, (k q hq).2 ▸ mul_ne_zero t2 (k q hq).1, fun p u v m e1 e2 => (k p u).2 ▸ mul_eq_zero_of_left ?_ _⟩
  simp only [e1, e2, ← w093729 v m]
  exact e.ge ⟨v, m, rfl⟩ T t1
end

open Matrix Complex w581521 w581521.L Set
variable {n : ℕ} {D : w194980 n} {μ₀ μ μ' : w295602 n ℂ} {Γ Λ : Subgroup (w473129 n)} {A W : Set (w295602 n ℂ)} {R : Subalgebra ℂ (w295602 n ℂ → ℂ)}
def w557745 (Γ : Subgroup (w473129 n)) (A : Set (w295602 n ℂ)) : Set (w295602 n ℂ) := {q | ∃ γ ∈ Γ, ∃ p ∈ A, q = w656176 ℂ γ *ᵥ p}
def w032288 (D : w194980 n) (W : Set (w295602 n ℂ)) : Prop := ∀ s ∈ w228282.w534672 ℂ (D.u : Set (w295602 n ℚ)), ∀ μ ∈ W, (1 + ad D.L ℂ s) *ᵥ μ ∈ W
theorem w337757 (γ δ : w473129 n) (μ : w295602 n ℂ) : w656176 ℂ (γ * δ) *ᵥ μ = w656176 ℂ γ *ᵥ w656176 ℂ δ *ᵥ μ := by rw [w283727, mulVec_mulVec]
theorem w542260 (μ : w295602 n ℂ) : w656176 ℂ (1 : w473129 n) *ᵥ μ = μ := by rw [w533388, one_mulVec]
theorem w919389 : W ⊆ w557745 Γ W := fun p u => ⟨1, one_mem _, p, u, (w542260 p).symm⟩
theorem w349744 : w557745 Γ (w557745 Γ W) = w557745 Γ W := Subset.antisymm
  (fun _ ⟨γ, u, _, ⟨δ, v, p, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u v, p, w, by rw [w337757, ← e, e']⟩) w919389
theorem v500819 (h : w032288 D W) : w228282.v954721 (Eqv D Γ) W = w557745 Γ W := Subset.antisymm
  (fun _ ⟨p, u, γ, v, s, w, e⟩ => ⟨γ, v, _, h s w p u, e.trans (mulVec_mulVec _ _ _).symm⟩)
  fun _ ⟨γ, v, p, u, e⟩ => ⟨p, u, γ, v, 0, zero_mem _, by rw [w611040, add_zero, mul_one, e]⟩
theorem w365696 : w032288 D.v906890 W := fun s u μ m => by
  rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
    rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) u, w611040, add_zero, one_mulVec]
theorem w413230 : Eqv D.v906890 Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = w656176 ℂ γ *ᵥ μ := by
  simpa [w228282.v954721, w557745] using Set.ext_iff.1 (v500819 (Γ := Γ) (w365696 (D := D) (W := {μ}))) μ'
theorem w176342 (a : v724242 D μ₀ Γ) {γ} (u : γ ∈ Γ) (m : μ ∈ v202846 D μ₀) : w656176 ℂ γ *ᵥ μ ∈ v202846 D μ₀ :=
  (a.1 γ u).2.2.2.le ⟨μ, m, congrArg (· *ᵥ μ) (Matrix.ext fun _ _ => ofReal_intCast _)⟩
theorem v302180 (a : v724242 D μ₀ Γ) (a' : v724242 D μ₀ Λ) (le : Λ ≤ Γ) :
    ∃ s : Finset (w473129 n), (∀ t ∈ s, t ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ t ∈ s, t * γ ∈ Λ := by
  obtain ⟨T, f, h⟩ := a'.2
  refine ⟨((f.preimage inv_injective.injOn).inter_of_left Γ).toFinset, fun t u => ((Finite.mem_toFinset _).1 u).2, fun γ u => ?_⟩
  obtain ⟨t, v, w⟩ := h γ (a.1 γ u)
  exact ⟨t⁻¹, (Finite.mem_toFinset _).2 ⟨by simpa using v, (Γ.mul_mem_cancel_right u).1 (le w)⟩, w⟩
def v468098 (D : w194980 n) (μ₀ : w295602 n ℂ) (R : Subalgebra ℂ (w295602 n ℂ → ℂ)) (W : Set (w295602 n ℂ)) : Prop := ∀ q ∈ v202846 D μ₀, q ∉ W → ∃ F ∈ R, F q ≠ 0 ∧ ∀ p ∈ W, F p = 0
variable (D μ₀ Γ R) in
structure w151962 {G : v783488.w207321} (ν : v783488.w541248 G → w295602 n ℂ) {m : Type} [Fintype m] (U : v783488.w369767 G m) (O : Set (w295602 n ℂ)) (x : w295602 n ℂ → m → ℂ) : Prop where
  op : ∃ h ∈ R, O = {μ ∈ v202846 D μ₀ | h μ ≠ 0}
  zc : (U.Ω.Nonempty → ∃ P, v783488.w067645 U P) ∧ IsPreconnected U.Ω ∧ U.Ω = G.X ∩ ν ⁻¹' O
  w093729 : (∀ v ∈ U.Ω, U.x v = x (ν v)) ∧ ∀ i, (fun p => x p i) ∈ Q R O
  st : ∀ γ ∈ Γ, ∀ μ ∈ O, w656176 ℂ γ *ᵥ μ ∈ O ∧ x (w656176 ℂ γ *ᵥ μ) = x μ
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → ∃ γ ∈ Γ, ν v' = w656176 ℂ γ *ᵥ ν v
  w353116 : ∀ Λ ≤ Γ, ∀ F ∈ w382262 D.v906890 μ₀ Λ, ∃ φ ∈ Q R O, (∀ μ ∈ O, φ μ = 0 ↔ F μ = 0) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ v202846 D μ₀, φ (w656176 ℂ γ *ᵥ μ) = φ μ) ∧ v783488.w733139 U fun v => φ (ν v)
variable (D μ₀ Γ A R) in
structure w642604 {G : v783488.w207321} (ν : v783488.w541248 G → w295602 n ℂ) : Prop where
  ar : v724242 D μ₀ Γ
  im : Convex ℝ G.X ∧ ν '' G.X = A ∧ A ⊆ v202846 D μ₀
  w464246 : ∀ F ∈ R, AnalyticOnNhd ℂ (fun v => F (ν v)) G.X
  cl : v468098 D μ₀ R (w557745 Γ A)
  ch : ∀ p ∈ A, ∃ (m : Type) (_ : Fintype m) (U : v783488.w369767 G m), ∃ O x, p ∈ O ∧ w151962 D μ₀ Γ R ν U O x
variable (c : ∀ γ ∈ Γ, ∀ F ∈ R, (fun μ => F (w656176 ℂ γ *ᵥ μ)) ∈ R)
include c
theorem up (a : v724242 D μ₀ Γ) (a' : v724242 D μ₀ Λ) (le : Λ ≤ Γ) (h : v468098 D μ₀ R (w557745 Λ A)) : v468098 D μ₀ R (w557745 Γ A) := fun q m y => by
  obtain ⟨s, s1, s2⟩ := v302180 a a' le
  choose! F f1 f2 w207706 using fun t (u : t ∈ s) => h _ (w176342 a (s1 t u) m) fun ⟨l, v, p, w, e⟩ =>
    y ⟨t⁻¹ * l, mul_mem (inv_mem (s1 t u)) (le v), p, w, by rw [w337757, ← e, ← w337757, inv_mul_cancel, w542260]⟩
  refine ⟨_, prod_mem fun t u => c t (s1 t u) _ (f1 t u), ?_, fun _ ⟨γ, u, p, w, e⟩ => ?_⟩ <;> rw [Finset.prod_apply]
  · exact Finset.prod_ne_zero_iff.2 f2
  · obtain ⟨t, v, z⟩ := s2 γ u
    exact Finset.prod_eq_zero v (w207706 t v _ ⟨_, z, p, w, by rw [w337757, e]⟩)
variable (w341874 : w447751) (w603763 : w594480) (h₀ : μ₀ ∈ w715738 D) {G : v783488.w207321} {ν : v783488.w541248 G → w295602 n ℂ} (k : w642604 D μ₀ Γ A R ν)
include w341874 w603763 h₀ k
theorem v105279 (a' : v724242 D μ₀ Λ) (le : Λ ≤ Γ) : v468098 D μ₀ R (w557745 Λ A) := fun q m y => by
  by_cases z : q ∈ w557745 Γ A
  swap
  · exact (k.cl q m z).imp fun F u => ⟨u.1, u.2.1, fun _ ⟨γ, v, w⟩ => u.2.2 _ ⟨γ, le v, w⟩⟩
  obtain ⟨γ₀, u₀, p, w₀, e₀⟩ := z
  obtain ⟨ι, _, U, O, x, w613781, ⟨h, h1, w228463⟩, ⟨z, cn, om⟩, w093729, st, sep, w353116⟩ := k.ch p w₀
  obtain ⟨s, s1, s2⟩ := v302180 k.ar a' le
  replace s2 : ∀ γ ∈ Γ, ∃ t ∈ s, ∃ l ∈ Λ, ∀ μ, w656176 ℂ t *ᵥ μ = w656176 ℂ l *ᵥ w656176 ℂ γ *ᵥ μ := fun γ u =>
    let ⟨t, v, w⟩ := s2 _ (inv_mem u); ⟨t, v, _, w, fun μ => by rw [← w337757, inv_mul_cancel_right]⟩
  obtain ⟨F, f1, f2, w207706⟩ := (w603763 n D.v906890 μ₀ h₀ Λ a').2 q m ((fun t => w656176 ℂ t *ᵥ q) '' s ∩ {p | ¬ Eqv D.v906890 Λ p q})
    (fun _ ⟨⟨t, u, e⟩, _⟩ => e ▸ w176342 k.ar (s1 t u) m) ((s.finite_toSet.image _).inter_of_left _) fun ⟨_, u, v⟩ => u.2 v
  obtain ⟨φ, g1, g2, w731638, w969539⟩ := w353116 Λ le F f1
  have n746359 : ∀ v ∈ U.Ω, ν v ∈ A := fun v u => k.im.2.1.le ⟨v, (om.le u).1, rfl⟩
  have w523663 : ∀ p ∈ A, p ∈ O → ∃ v ∈ U.Ω, ν v = p := fun p u o =>
    let ⟨v, a, b⟩ := k.im.2.1.ge u; ⟨v, om.ge ⟨a, b.symm.subst (motive := (· ∈ O)) o⟩, b⟩
  obtain ⟨v₀, m₀, rfl⟩ := w523663 p w₀ w613781
  obtain ⟨P, z⟩ := z ⟨v₀, m₀⟩
  have w397086 := st _ u₀ _ w613781
  rw [← e₀] at w397086
  obtain ⟨T, t1, t2, w823203⟩ := v036057 w341874 U z cn ⟨v₀, m₀⟩ (fun F u => (k.w464246 F u).mono fun _ v => (om.le v).1) (fun _ v => (om.le v).2) w093729.1 w093729.2 g1 w969539
    s (f := fun t μ => φ (w656176 ℂ t *ᵥ μ)) (fun t u => w870480 g1 (c t (s1 t u)) fun μ o => (st t (s1 t u) μ o).1)
    (fun g u v o => by
      obtain ⟨γ, a, b⟩ := sep v o _ (U.w050415 g u v o).1 (U.w050415 g u v o).2.symm
      obtain ⟨t, i, l, j, e⟩ := s2 γ a
      exact ⟨t, i, by rw [b, e, w731638 l j _ (w176342 k.ar a (k.im.2.2 (n746359 v o)))]⟩) w397086.1 fun v o e1 e2 => by
      obtain ⟨γ, a, b⟩ := sep v₀ m₀ v o (by rw [w093729.1 v o, w093729.1 v₀ m₀, e1, w397086.2])
      obtain ⟨t, i, l, j, e⟩ := s2 _ (mul_mem a (inv_mem u₀))
      replace e : w656176 ℂ t *ᵥ q = w656176 ℂ l *ᵥ ν v := by rw [e, e₀, ← w337757 _ γ₀, inv_mul_cancel_right, b]
      refine f2 ((g2 q w397086.1).1 ?_)
      rw [← e2, ← w731638 l j _ (k.im.2.2 (n746359 v o)), ← e]
      refine (g2 _ (st t (s1 t i) q w397086.1).1).2 (w207706 _ ⟨⟨t, i, rfl⟩, fun r => ?_⟩)
      obtain ⟨l', j', e'⟩ := w413230.1 r
      exact y ⟨l' * l, mul_mem j' j, _, n746359 v o, by rw [w337757, ← e, ← e']⟩
  refine ⟨_, mul_mem t1 h1, mul_ne_zero t2 (w228463.le w397086.1).2, fun p' ⟨l, j, p, w, e⟩ => mul_eq_zero.2 (or_iff_not_imp_right.2 fun r => ?_)⟩
  have o' : p' ∈ O := w228463.ge ⟨e ▸ w176342 a' j (k.im.2.2 w), r⟩
  have o := (st _ (le (inv_mem j)) _ o').1
  rw [e, ← w337757, inv_mul_cancel, w542260] at o
  obtain ⟨v, m', rfl⟩ := w523663 p w o
  exact w823203 _ o' v m' (e ▸ (st l (le j) _ o).2) (e ▸ w731638 l j _ (k.im.2.2 w))
end w175273.Sc
