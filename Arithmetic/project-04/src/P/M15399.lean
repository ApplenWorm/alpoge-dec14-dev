import P.M04073
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

structure w816080 : Type 1 where
  I : Type
  U : Ultrafilter I
  J : I → ℝ
  w578772 : Tendsto J U atTop

namespace w816080
variable (σ : w816080) {ι : Type} [Fintype ι]
abbrev Q : Type := Germ (σ.U : Filter σ.I) w687479
instance : Algebra w687479 σ.Q := ((Germ.coeRingHom (σ.U : Filter σ.I)).comp (Pi.constRingHom σ.I w687479)).toAlgebra
instance : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap w687479 σ.Q).injective
instance : IsAlgClosed σ.Q := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Germ.coeRingHom (σ.U : Filter σ.I)) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => w687479) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨Germ.coeRingHom _ x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => w687479) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
def rep (a : σ.Q) : σ.I → w687479 := Quotient.out a
def v054060 (f : σ.I → ℝ) : ℝ≥0∞ := limsup (fun i => ENNReal.ofReal (f i / σ.J i)) σ.U
def w868153 (a : ι → σ.Q) : ℝ≥0∞ := σ.v054060 fun i => v818239 fun j => σ.rep (a j) i
def w444202 (a : σ.Q) : ℝ≥0∞ := σ.v054060 fun i => w618774 (σ.rep a i)
def w047238 (a : σ.Q) (D : ℕ) : Prop := ∀ᶠ i in σ.U, (minpoly ℚ (σ.rep a i)).natDegree ≤ D
def v721114 (a : σ.Q) : Prop := (∃ D, σ.w047238 a D) ∧ σ.w444202 a = 0 ∧ σ.w868153 ![1, a] ≠ ⊤

structure w300491 (Ω : Type) [Field Ω] [Algebra w687479 Ω] where
  O : ValuationSubring Ω
  φ : O →+* σ.Q
  w700363 : Over w687479 O
  const : ∀ c, φ ⟨_, w700363 c⟩ = algebraMap _ _ c
  ker : ∀ a : O, φ a = 0 ↔ O.valuation a < 1
open Classical in
def w300491.val {σ : w816080} {Ω : Type} [Field Ω] [Algebra w687479 Ω] (e : σ.w300491 Ω) (a : Ω) : σ.Q :=
  if h : a ∈ e.O then e.φ ⟨a, h⟩ else 0

theorem w940832 (a : σ.Q) : ((σ.rep a : σ.I → w687479) : σ.Q) = a := Quotient.out_eq' a
theorem w992459 (f : σ.I → w687479) : ∀ᶠ i in σ.U, σ.rep (f : σ.Q) i = f i := Germ.coe_eq.1 (σ.w940832 _)
theorem w803784 {a b : σ.Q} : a = b ↔ ∀ᶠ i in σ.U, σ.rep a i = σ.rep b i := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  (σ.w940832 a).symm.trans ((Germ.coe_eq.2 h).trans (σ.w940832 b))⟩
theorem w041691 {a : σ.Q} {f : σ.I → w687479} (h : a = f) : ∀ᶠ i in σ.U, σ.rep a i = f i := h ▸ σ.w992459 f
theorem w628979 : ∀ᶠ i in σ.U, σ.rep 1 i = 1 := σ.w992459 fun _ => 1
theorem w647756 : ∀ᶠ i in σ.U, σ.rep 0 i = 0 := σ.w992459 fun _ => 0
theorem w704601 (c : w687479) : ∀ᶠ i in σ.U, σ.rep (algebraMap w687479 σ.Q c) i = c := σ.w992459 fun _ => c
theorem w296842 (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i :=
  σ.w041691 (f := σ.rep a + σ.rep b) (by rw [Germ.coe_add, w940832, w940832])
theorem w554532 (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a * b) i = σ.rep a i * σ.rep b i :=
  σ.w041691 (f := σ.rep a * σ.rep b) (by rw [Germ.coe_mul, w940832, w940832])
theorem w250863 (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a⁻¹ i = (σ.rep a i)⁻¹ :=
  σ.w041691 (f := (σ.rep a)⁻¹) (by rw [Germ.coe_inv, w940832])
theorem w244435 (a : σ.Q) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a ^ n) i = σ.rep a i ^ n :=
  σ.w041691 (f := σ.rep a ^ n) (by rw [Germ.coe_pow, w940832])
theorem w075572 (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a i = 0 ↔ a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · exact σ.w647756.mono fun i h => by simp [h]
  · exact (Ultrafilter.eventually_not.2 fun e => h ((σ.w940832 a).symm.trans (Germ.coe_eq.2 e))).mono fun i e =>
      iff_of_false e h
theorem w940078 {a : ι → σ.Q} (h : a ≠ 0) : ∀ᶠ i in σ.U, (fun j => σ.rep (a j) i) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact (σ.w075572 (a j)).mono fun i h e => hj (h.1 (congrFun e j))
theorem w529034 {τ : Type} (y : τ → σ.Q)
    (P : MvPolynomial τ w687479) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (fun j => σ.rep (y j) i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact σ.w704601 c
  | add p q hp hq => filter_upwards [hp, hq, σ.w296842 (aeval y p) (aeval y q)] with i a b c; rw [map_add, map_add, c, a, b]
  | mul_X p j hp => filter_upwards [hp, σ.w554532 (aeval y p) (y j)] with i a c; rw [map_mul, map_mul, aeval_X, aeval_X, c, a]
theorem w081756 (a b : σ.Q) (c : w687479) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i ∧
    σ.rep (a * b) i = σ.rep a i * σ.rep b i ∧ σ.rep a⁻¹ i = (σ.rep a i)⁻¹ ∧ σ.rep (a ^ n) i = σ.rep a i ^ n ∧
    σ.rep (algebraMap w687479 σ.Q c) i = c ∧ (σ.rep a i = 0 ↔ a = 0) := (σ.w296842 a b).and ((σ.w554532 a b).and ((σ.w250863 a).and
    ((σ.w244435 a n).and ((σ.w704601 c).and (σ.w075572 a)))))
theorem w483560 (χ : Polynomial σ.Q) : ∃ p : σ.I → Polynomial w687479, (∀ᶠ i in σ.U, (p i).natDegree = χ.natDegree ∧
    ∀ n, (p i).coeff n = 0 ∧ χ.coeff n = 0 ∨ n ∈ χ.support ∧ (p i).coeff n = σ.rep (χ.coeff n) i) ∧
    ∀ a, ∀ᶠ i in σ.U, σ.rep (χ.eval a) i = (p i).eval (σ.rep a i) ∧
      σ.rep (χ.derivative.eval a) i = (p i).derivative.eval (σ.rep a i) := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (σ.I → w687479), ∀ n, P.coeff n = if n ∈ χ.support then σ.rep (χ.coeff n) else 0 :=
    ⟨∑ n ∈ χ.support, Polynomial.monomial n (σ.rep (χ.coeff n)), fun n => by
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']⟩
  have e : P.map (Germ.coeRingHom (σ.U : Filter σ.I)) = χ := Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, hP]
    split_ifs with h
    exacts [σ.w940832 _, (map_zero _).trans (Polynomial.notMem_support_iff.1 h).symm]
  have ev : ∀ (P : Polynomial (σ.I → w687479)) (a : σ.Q), ∀ᶠ i in σ.U, σ.rep ((P.map (Germ.coeRingHom (σ.U : Filter σ.I))).eval a) i =
      (P.map (Pi.evalRingHom (fun _ => w687479) i)).eval (σ.rep a i) := fun P a =>
    (σ.w041691 (f := P.eval (σ.rep a)) (by
      rw [Polynomial.eval_map]
      exact (congrArg (P.eval₂ _) (σ.w940832 a).symm).trans (Polynomial.eval₂_at_apply _ (σ.rep a)))).mono fun i h =>
      h.trans ((Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => w687479) i) _).symm.trans (Polynomial.eval_map _ _).symm)
  refine ⟨fun i => P.map (Pi.evalRingHom (fun _ => w687479) i), ?_, fun a => ?_⟩
  · filter_upwards [(eventually_all_finset χ.support).2 fun n _ => σ.w075572 (χ.coeff n)] with i h
    have c : ∀ n, (P.map (Pi.evalRingHom (fun _ => w687479) i)).coeff n = 0 ∧ χ.coeff n = 0 ∨
        n ∈ χ.support ∧ (P.map (Pi.evalRingHom (fun _ => w687479) i)).coeff n = σ.rep (χ.coeff n) i := fun n => by
      rw [Polynomial.coeff_map, hP]
      split_ifs with h
      exacts [.inr ⟨h, rfl⟩, .inl ⟨rfl, Polynomial.notMem_support_iff.1 h⟩]
    refine ⟨Polynomial.natDegree_eq_of_degree_eq (congrArg Finset.max (Finset.ext fun n => ?_)), c⟩
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    rcases c n with q | q
    exacts [by simp only [q.1, q.2, ne_eq, not_true], by rw [q.2, Ne, h n q.1]]
  · simpa only [← Polynomial.derivative_map, e] using (ev P a).and (ev P.derivative a)
theorem v930599 {X : Type} (Φ : ℕ → σ.I → X → Prop) (hm : ∀ n n' i x, n ≤ n' → Φ n' i x → Φ n i x)
    (h : ∀ n, ∀ᶠ i in σ.U, ∃ x, Φ n i x) : ∃ x : σ.I → X, ∀ n, ∀ᶠ i in σ.U, Φ n i (x i) := by
  classical
  obtain ⟨x, hx⟩ := ((h 0).mono fun i h =>
    Nat.findGreatest_spec (P := fun n => ∃ x, Φ n i x) (Nat.zero_le ⌊σ.J i⌋₊) h).choice
  refine ⟨x, fun n => ?_⟩
  filter_upwards [hx, h n, σ.w578772.eventually_ge_atTop n] with i a b c
  exact hm _ _ _ _ (Nat.le_findGreatest (Nat.le_floor c) b) a

def w573097 (f : σ.I → ℝ≥0∞) : ℝ≥0∞ := limsup (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U
theorem w311807 (f : σ.I → ℝ≥0∞) : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds (σ.w573097 f)) := by
  have h : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds _) :=
    (σ.U.map fun i => f i / ENNReal.ofReal (σ.J i)).le_nhds_lim
  rwa [w573097, h.limsup_eq]
theorem v999886 (f : σ.I → ℝ) : σ.v054060 f = σ.w573097 fun i => ENNReal.ofReal (f i) := limsup_congr ((σ.w578772.eventually_gt_atTop 0).mono fun _ h => ofReal_div_of_pos h)
theorem w721350 {f g : σ.I → ℝ≥0∞} (h : ∀ᶠ i in σ.U, f i ≤ g i) : σ.w573097 f ≤ σ.w573097 g := le_of_tendsto_of_tendsto (σ.w311807 f) (σ.w311807 g)
  (h.mono fun _ h => ENNReal.div_le_div_right h _)
theorem w815948 (f g : σ.I → ℝ≥0∞) : σ.w573097 (fun i => f i + g i) = σ.w573097 f + σ.w573097 g := tendsto_nhds_unique (σ.w311807 _)
  (by simpa only [ENNReal.add_div] using (σ.w311807 f).add (σ.w311807 g))
theorem w690343 {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : σ.I → ℝ≥0∞) : σ.w573097 (fun i => c * f i) = c * σ.w573097 f := tendsto_nhds_unique (σ.w311807 _)
  (by simpa only [mul_div_assoc] using ENNReal.Tendsto.const_mul (σ.w311807 f) (.inr hc))
theorem w452297 {c : ℝ≥0∞} (hc : c ≠ ⊤) : σ.w573097 (fun _ => c) = 0 := tendsto_nhds_unique (σ.w311807 _)
  (ENNReal.div_top (a := c) ▸ ENNReal.Tendsto.const_div (tendsto_ofReal_atTop.comp σ.w578772) (.inr hc))
theorem v277031 {f g : σ.I → ℝ} {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ∀ᶠ i in σ.U, p * f i ≤ q * g i + C) :
    ENNReal.ofReal p * σ.v054060 f ≤ ENNReal.ofReal q * σ.v054060 g := by
  rw [v999886, v999886, ← σ.w690343 ofReal_ne_top, ← σ.w690343 ofReal_ne_top, ← add_zero (σ.w573097 fun i => .ofReal q * _),
    ← σ.w452297 (c := .ofReal C) ofReal_ne_top, ← w815948]
  refine σ.w721350 (h.mono fun i h => ?_)
  rw [← ofReal_mul hp, ← ofReal_mul hq]
  exact (ofReal_le_ofReal h).trans ofReal_add_le
theorem w278068 (f g : σ.I → ℝ) : σ.v054060 (fun i => f i + g i) ≤ σ.v054060 f + σ.v054060 g := by
  rw [v999886, v999886, v999886, ← w815948]
  exact σ.w721350 (.of_forall fun i => ofReal_add_le)
theorem w625267 : σ.v054060 σ.J = 1 := (limsup_congr ((σ.w578772.eventually_gt_atTop 0).mono fun _ h => by
  rw [div_self h.ne', ofReal_one])).trans (limsup_const 1)
theorem v338749 {f : σ.I → ℝ} {c : ℝ} (h : σ.v054060 f < ENNReal.ofReal c) : ∀ᶠ i in σ.U, f i ≤ c * σ.J i := ((eventually_lt_of_limsup_lt h).and (σ.w578772.eventually_gt_atTop 0)).mono
  fun _ h => (div_le_iff₀ h.2).1 (ofReal_lt_ofReal_iff'.1 h.1).1.le
theorem w369019 {f g : σ.I → ℝ} (h : ∀ᶠ i in σ.U, f i = g i) : σ.v054060 f = σ.v054060 g :=
  limsup_congr (h.mono fun _ h => by rw [h])
theorem w166751 (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) :
    ∀ᶠ i in σ.U, v818239 (fun j => σ.rep ((c • a) j) i) = v818239 fun j => σ.rep (a j) i :=
  ((eventually_all.2 fun j => σ.w554532 c (a j)).and (σ.w075572 c)).mono fun _ h =>
    (congrArg v818239 (funext h.1)).trans (w148100 _ (mt h.2.1 hc))
theorem w056427 (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) : σ.w868153 (c • a) = σ.w868153 a := σ.w369019 (σ.w166751 a hc)
theorem w048989 {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0) (hb : b ≠ 0) :
    σ.w868153 (fun p : ι × ι' => a p.1 * b p.2) = σ.w868153 a + σ.w868153 b := by
  rw [w868153, σ.w369019 (((eventually_all.2 fun p : ι × ι' => σ.w554532 (a p.1) (b p.2)).and ((σ.w940078 ha).and
    (σ.w940078 hb))).mono fun _ h => (congrArg v818239 (funext h.1)).trans (w839882 h.2.1 h.2.2)), w868153, w868153, v999886, v999886, v999886,
    ← w815948]
  simp only [ofReal_add (w663510 _) (w663510 _)]
theorem w130340 (c : σ.Q) : σ.w868153 (fun _ : ι => c) = 0 := by simp [w868153, v054060, w980487]
section
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : ι → Ω)
theorem w277953 (i : ι) : O.valuation (a i) ≤ w874281 O a := Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
theorem w918058 : ∃ o : Option ι, w874281 O a = O.valuation (o.elim 0 a) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨none, by simp [w874281]; rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (a i)
  exact ⟨some j, hj⟩
theorem w432499 (f : O.ValueGroup → O.ValueGroup) (w085608 : f 0 = 0) {d} (h : ∀ i, f (O.valuation (a i)) ≤ d) :
    f (w874281 O a) ≤ d := by
  obtain ⟨_ | j, e⟩ := w918058 O a <;> rw [e]
  exacts [by simp [w085608], h j]
theorem w698969 (g : Ω) (a : ι → Ω) : w874281 O (g • a) = O.valuation g * w874281 O a :=
  le_antisymm (Finset.sup_le fun i _ => (map_mul _ g (a i)).trans_le (mul_le_mul_right (w277953 O a i) _))
    (w432499 O a _ (mul_zero _) fun i => (map_mul _ g (a i)).ge.trans (w277953 O (g • a) i))
end
theorem w141509 (b : ι → σ.Q) (n : ℕ) : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → σ.Q), (∀ O, w874281 O b' = w874281 O b ^ n) ∧
    (b ≠ 0 → b' ≠ 0) ∧ ∀ᶠ i in σ.U, v818239 (fun j => σ.rep (b' j) i) = n * v818239 fun j => σ.rep (b j) i := by
  rcases eq_or_ne n 0 with rfl | h
  · exact ⟨Unit, inferInstance, fun _ => 1, fun O => by simp [w874281], fun _ e => one_ne_zero (congrFun e ()),
      .of_forall fun i => by simp [w980487]⟩
  refine ⟨ι, inferInstance, fun j => b j ^ n, fun O => le_antisymm (Finset.sup_le fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (w277953 O b i) n)) (w432499 O b (· ^ n) (zero_pow h) fun i => (map_pow _ _ _).ge.trans
      (w277953 O (fun j => b j ^ n) i)), fun h0 e => h0 (funext fun j => eq_zero_of_pow_eq_zero (congrFun e j)),
    (eventually_all.2 fun j => σ.w244435 (b j) n).mono fun i e => (congrArg v818239 (funext e)).trans (w956927 _ n)⟩

theorem w825005 (B : ℕ → σ.I → w687479 → Prop) (h1 : ∀ N N', ∃ M, ∀ i a b, B N i a → B N' i b → B M i (a * b) ∧ B M i (a + b))
    (h2 : ∀ i a, B 1 i a ∨ B 1 i a⁻¹) (h3 : ∀ c, ∃ N, ∀ i, B N i c) : ∃ O : ValuationSubring σ.Q, Over w687479 O ∧ ∀ x y, y ≠ 0 →
      (O.valuation x ≤ O.valuation y ↔ ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep x i / σ.rep y i)) := by
  let A : Subalgebra w687479 σ.Q :=
    { carrier := {a | ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep a i)}
      mul_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.w554532 a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).1
      add_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.w296842 a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).2
      algebraMap_mem' := fun c => (h3 c).imp fun N e => (σ.w704601 c).mono fun i h => h.symm ▸ e i }
  refine ⟨.ofSubring A.toSubring fun a => (Ultrafilter.eventually_or.1 ((σ.w250863 a).mono fun i h =>
    (h ▸ h2 i _ : B 1 i (σ.rep a i) ∨ B 1 i (σ.rep a⁻¹ i)))).imp (fun h => ⟨1, h⟩) fun h => ⟨1, h⟩, A.algebraMap_mem,
    fun x y hy => ?_⟩
  rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy)), ← map_div₀, ValuationSubring.valuation_le_one_iff]
  refine exists_congr fun N => eventually_congr (((σ.w554532 x y⁻¹).and (σ.w250863 y)).mono fun i h => ?_)
  rw [div_eq_mul_inv, h.1, h.2, div_eq_mul_inv]
theorem w571674 (q : σ.I → v286093) : ∃ O : ValuationSubring σ.Q, Over w687479 O ∧ ∀ x y, O.valuation x ≤ O.valuation y ↔
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (q i).v N * (q i).v (σ.rep x i) ≤ (q i).v (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.w825005 (fun N i a => 0 < N ∧ (N : w687479) * a ∈ (q i).1) (fun N N' => ⟨N * N', fun i a b h h' =>
    ⟨⟨mul_pos h.1 h'.1, by convert mul_mem h.2 h'.2 using 1; push_cast; ring⟩, mul_pos h.1 h'.1, by
      convert add_mem (mul_mem (_root_.natCast_mem _ N') h.2) (mul_mem (_root_.natCast_mem _ N) h'.2) using 1; push_cast; ring⟩⟩)
    (fun i a => by simpa using (q i).1.mem_or_inv_mem a) fun c => (w876982 c).imp fun N h i => ⟨h.1, h.2 _⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, one_pos, by simp [e]⟩, fun ⟨N, hN, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.w647756.and (σ.w075572 x))).exists
    exact c.1 (by simpa [b, hN.ne'] using a)
  refine (h2 x y hy).trans (exists_congr fun N => ?_)
  rw [eventually_and, eventually_const]
  refine and_congr_right' (eventually_congr ((σ.w075572 y).mono fun i h => ?_))
  rw [← ValuationSubring.valuation_le_one_iff, ← mul_div_assoc, map_div₀, map_mul,
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mt h.1 hy)))]
theorem w101566 (v : σ.I → NumberField.InfinitePlace w687479) : ∃ O : ValuationSubring σ.Q, Over w687479 O ∧ ∀ x y,
    O.valuation x ≤ O.valuation y ↔ ∃ N : ℕ, ∀ᶠ i in σ.U, v i (σ.rep x i) ≤ N * v i (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.w825005 (fun N i a => v i a ≤ N) (fun N N' => ⟨N * N' + (N + N'), fun i a b h h' => by
      push_cast
      exact ⟨(map_mul _ _ _).trans_le ((mul_le_mul h h' (apply_nonneg _ _) N.cast_nonneg).trans
        (le_add_of_nonneg_right (by positivity))), ((v i).1.add_le a b).trans ((add_le_add h h').trans
          (le_add_of_nonneg_left (by positivity)))⟩⟩)
    (fun i a => by
      rw [map_inv₀, Nat.cast_one]
      exact (le_total _ _).imp_right inv_le_one_of_one_le₀) fun c => by
      obtain ⟨C, hC⟩ := (Set.finite_range fun w : NumberField.InfinitePlace (v896959.gen fun _ : Unit => c).F =>
        w ⟨c, v896959.w551681 (fun _ => c) ()⟩).bddAbove
      exact ⟨⌈C⌉₊, fun i => (hC ⟨(v i).comap (algebraMap _ w687479), rfl⟩).trans (Nat.le_ceil C)⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, by simp [e]⟩, fun ⟨N, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.w647756.and (σ.w075572 x))).exists
    rw [b, map_zero, mul_zero] at a
    exact c.1 (not_not.1 fun e => (NumberField.InfinitePlace.pos_iff.2 e).not_ge a)
  refine (h2 x y hy).trans (exists_congr fun N => eventually_congr ((σ.w075572 y).mono fun i h => ?_))
  rw [map_div₀, div_le_iff₀ (NumberField.InfinitePlace.pos_iff.2 (mt h.1 hy))]
theorem w119976 {X : Type} (Ψ : ℕ → σ.I → X → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ x : σ.I → X, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i (x i)) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  by_contra e
  obtain ⟨x, hx⟩ := σ.v930599 (fun n i x => ¬ Ψ n.factorial i x) (fun n n' i x l => mt (hm _ _ i x
    (Nat.factorial_dvd_factorial l) n'.factorial_pos)) fun n =>
      (Ultrafilter.eventually_not.2 fun h => e ⟨_, n.factorial_pos, h⟩).mono fun i => not_forall.1
  obtain ⟨N, hN, h⟩ := h x
  obtain ⟨i, a, b⟩ := (h.and (hx N)).exists
  exact b (hm _ _ _ _ (Nat.dvd_factorial hN le_rfl) N.factorial_pos a)
theorem w508798 (Ψ : ℕ → σ.I → ι → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ j, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i j) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  choose N h0 h using h
  have p := Finset.prod_pos (s := Finset.univ) fun j _ => h0 j
  exact ⟨_, p, eventually_all.2 fun j => (h j).mono fun i => hm _ _ _ _ (Finset.dvd_prod_of_mem N (Finset.mem_univ j)) p⟩
theorem transfer {ι' B : Type} [Fintype ι'] [Fintype B] (a : ι → σ.Q) (b : ι' → σ.Q) (x : B → σ.Q)
    (h : ∀ O : ValuationSubring σ.Q, Over w687479 O → ∃ β, w874281 O a ≤ O.valuation (x β) * w874281 O b) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (∀ v : NumberField.InfinitePlace w687479, ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i))) ∧ ∀ O : v286093, ∃ β,
        O.v N * w874281 O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * w874281 O.1 fun j => σ.rep (b j) i := by
  have w187845 : ∀ (O : v286093) {N N' : ℕ} {s t}, N ∣ N' → O.v N * s ≤ t → O.v N' * s ≤ t := fun O N _ s t ⟨k, e⟩ l => by
    rw [e, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_right' ((O.1.valuation_le_one_iff _).2 (natCast_mem _ k))).trans l
  have m768693 : ∀ {N N' : ℕ} {s t : ℝ}, N ≤ N' → 0 ≤ t → s ≤ N * t → s ≤ N' * t := fun d p l =>
    l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) p)
  have nn : ∀ (v : NumberField.InfinitePlace w687479) c (y : ι' → w687479), 0 ≤ v c * ⨆ j, v (y j) := fun v c y =>
    mul_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have h' : ∀ O, Over w687479 O → ∃ (β : B) (o : Option ι'), ∀ j, O.valuation (a j) ≤ O.valuation (x β * o.elim 0 b) :=
    fun O hO => (h O hO).imp fun β l => (w918058 O b).imp fun o e j => (w277953 O a j).trans (by rwa [map_mul, ← e])
  obtain ⟨N, hN, h1⟩ := σ.w119976 (fun N i (v : NumberField.InfinitePlace w687479) => ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i)))
    (fun N N' i v d p => Exists.imp fun β => m768693 (Nat.le_of_dvd p d) (nn _ _ _)) fun v => by
      obtain ⟨O, hO, e⟩ := σ.w101566 v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.w508798 (fun N i j => v i (σ.rep (a j) i) ≤ N * v i (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i v d p => m768693 (Nat.le_of_dvd p d) (apply_nonneg _ _)) fun j => ((e _ _).1 (l j)).elim fun N q =>
          ⟨N + 1, N.succ_pos, q.mono fun i => m768693 N.le_succ (apply_nonneg _ _)⟩).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.w554532 (x β) (o.elim 0 b), σ.w647756] with i q e1 e0
      refine ⟨β, Real.iSup_le (fun j => (q j).trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (nn _ _ _))⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simpa [e0] using nn _ _ _
      · exact mul_le_mul_of_nonneg_left (le_ciSup (f := fun j => v i (σ.rep (b j) i)) (Finite.bddAbove_range _) j)
          (apply_nonneg _ _)
  obtain ⟨N', hN', h2⟩ := σ.w119976 (fun N i (O : v286093) => ∃ β,
      O.v N * w874281 O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * w874281 O.1 fun j => σ.rep (b j) i)
    (fun N N' i O d _ => Exists.imp fun β => w187845 O d) fun v => by
      obtain ⟨O, hO, e⟩ := σ.w571674 v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.w508798 (fun N i j => (v i).v N * (v i).v (σ.rep (a j) i) ≤ (v i).v (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i _ d _ => w187845 _ d) fun j => (e _ _).1 (l j)).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.w554532 (x β) (o.elim 0 b), σ.w647756] with i q e1 e0
      refine ⟨β, w432499 _ _ _ (mul_zero _) fun j => (q j).trans ?_⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simp [e0]
      · exact mul_le_mul_right (w277953 _ (fun j => σ.rep (b j) i) j) _
  exact ⟨N * N', mul_pos hN hN', (h1.and h2).mono fun i q => ⟨fun v => (q.1 v).imp fun β =>
    m768693 (Nat.le_mul_of_pos_right N hN') (nn _ _ _), fun O => (q.2 O).imp fun β => w187845 O (dvd_mul_left N' N)⟩⟩
theorem w634901 {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over w687479 O → O.valuation g * w874281 O a ^ p ≤ w874281 O b ^ q) :
    ∃ C : ℝ, ∀ᶠ i in σ.U, p * v818239 (fun j => σ.rep (a j) i) ≤ q * v818239 (fun j => σ.rep (b j) i) + C := by
  obtain ⟨τ, _, a', a1, a2, a3⟩ := σ.w141509 a p
  obtain ⟨τ', _, b', w747348, -, w462446⟩ := σ.w141509 b q
  obtain ⟨N, hN, ht⟩ := σ.transfer (g • a') b' (fun _ : Unit => 1) fun O hO =>
    ⟨(), by rw [w698969, a1, w747348, map_one, one_mul]; exact h O hO⟩
  refine ⟨2 * Real.log N, ?_⟩
  filter_upwards [ht, a3, w462446, σ.w166751 a' hg, σ.w940078 (smul_ne_zero hg (a2 ha)), σ.w628979] with i t e1 e2 w694113 n w033666
  have := w200416 (b := fun j => σ.rep (b' j) i) n w192581 0 0 N hN (by simpa only [w033666, pow_zero] using t.1)
    (by simpa only [w033666, pow_zero] using t.2)
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rwa [ofReal_le_ofReal_iff (add_nonneg (w663510 _) (by positivity)), w694113, e1, e2] at this
theorem w159508 {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over w687479 O → O.valuation g * w874281 O a ^ p ≤ w874281 O b ^ q) :
    p * σ.w868153 a ≤ q * σ.w868153 b := (σ.w634901 a b ha p q hg h).elim fun _ h => by
  have := σ.v277031 p.cast_nonneg q.cast_nonneg h
  rwa [ofReal_natCast, ofReal_natCast] at this

section
variable {σ} {Ω : Type} [Field Ω] [Algebra w687479 Ω] (e : σ.w300491 Ω)
theorem w300491.v013988 (a : e.O) : e.val a = e.φ a := dif_pos a.2
theorem w300491.v939105 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a * b) = e.val a * e.val b :=
  (e.v013988 (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← e.v013988, ← e.v013988]))
theorem w300491.v854966 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a + b) = e.val a + e.val b :=
  (e.v013988 (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← e.v013988, ← e.v013988]))
theorem w300491.v855644 {a : Ω} (ha : a ∈ e.O) (n : ℕ) : e.val (a ^ n) = e.val a ^ n :=
  (e.v013988 (⟨a, ha⟩ ^ n)).trans ((map_pow _ _ _).trans (by rw [← e.v013988]))
theorem w300491.w154774 (c : w687479) : e.val (algebraMap w687479 Ω c) = algebraMap w687479 σ.Q c :=
  (e.v013988 ⟨_, e.w700363 c⟩).trans (e.const c)
theorem w300491.w060751 {a : Ω} (ha : a ∈ e.O) : e.val a ≠ 0 ↔ e.O.valuation a = 1 := by
  rw [e.v013988 ⟨a, ha⟩, Ne, e.ker, not_lt]
  exact ⟨((e.O.valuation_le_one_iff a).2 ha).antisymm, Eq.ge⟩
theorem w300491.v122144 {b : Ω} (h : e.O.valuation b = 1) : b⁻¹ ∈ e.O ∧ e.val b⁻¹ = (e.val b)⁻¹ := by
  have m : b⁻¹ ∈ e.O := (e.O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← e.v939105 m ((e.O.valuation_le_one_iff _).1 h.le), inv_mul_cancel₀ ((map_ne_zero _).1 (h.trans_ne one_ne_zero))]
  exact (e.v013988 1).trans (map_one _)
theorem w300491.w519663 {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) (c : w687479) : e.val (a + b) = e.val a + e.val b ∧
    e.val (a * b) = e.val a * e.val b ∧ e.val (c • a) = algebraMap w687479 σ.Q c * e.val a ∧ (e.val a ≠ 0 ↔ e.O.valuation a = 1) ∧
    ∀ n : ℤ, e.O.valuation b = 1 → a * b ^ n ∈ e.O ∧ e.val (a * b ^ n) = e.val a * e.val b ^ n := by
  refine ⟨e.v854966 ha hb, e.v939105 ha hb, by rw [Algebra.smul_def, e.v939105 (e.w700363 c) ha, e.w154774], e.w060751 ha,
    fun n h => ?_⟩
  obtain ⟨m, q⟩ := e.v122144 h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, e.v939105 ha (pow_mem hb n), e.v855644 hb]
    exact ⟨mul_mem ha (pow_mem hb n), rfl⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, e.v939105 ha (pow_mem m n), e.v855644 m, q]
    exact ⟨mul_mem ha (pow_mem m n), rfl⟩
theorem w300491.w921950 {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) (P : MvPolynomial τ w687479) :
    aeval y P ∈ e.O ∧ e.val (aeval y P) = aeval (e.val ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨e.w700363 c, e.w154774 c⟩
  | add p q hp hq => rw [map_add, map_add, e.v854966 hp.1 hq.1, hp.2, hq.2]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X, aeval_X, e.v939105 hp.1 (hy j), hp.2]; exact ⟨mul_mem hp.1 (hy j), rfl⟩
theorem w300491.v134199 (E : IntermediateField w687479 Ω) (h : ∀ a ∈ E, a ∈ e.O) :
    ∃ ψ : E →ₐ[w687479] σ.Q, ∀ a : E, ψ a = e.val a := ⟨⟨e.φ.comp ((algebraMap E Ω).codRestrict e.O fun a => h a a.2), e.const⟩,
    fun a => (e.v013988 ⟨a, h a a.2⟩).symm⟩
theorem w300491.comp (O : ValuationSubring σ.Q) (hO : Over w687479 O) : ∃ O' : ValuationSubring Ω, Over w687479 O' ∧
    ∀ a b, a ∈ e.O → e.O.valuation b = 1 →
      (O'.valuation a ≤ O'.valuation b ↔ O.valuation (e.val a) ≤ O.valuation (e.val b)) := by
  have m : ∀ a, a ∈ (O.toSubring.comap e.φ).map e.O.subtype ↔ a ∈ e.O ∧ e.val a ∈ O := fun a =>
    ⟨fun ⟨b, h1, h2⟩ => h2 ▸ ⟨b.2, (e.v013988 b).symm ▸ h1⟩, fun h => ⟨⟨a, h.1⟩, (e.v013988 ⟨a, h.1⟩ ▸ h.2 :), rfl⟩⟩
  have t : ∀ a ∈ e.O, (a ∈ e.O ∧ e.val a ∈ O) ∨ (a⁻¹ ∈ e.O ∧ e.val a⁻¹ ∈ O) := fun a ha => by
    by_cases h : e.val a = 0
    · exact .inl ⟨ha, h ▸ zero_mem O⟩
    obtain ⟨h1, h2⟩ := e.v122144 ((e.w060751 ha).1 h)
    exact (O.mem_or_inv_mem _).imp (And.intro ha) fun q => ⟨h1, h2 ▸ q⟩
  refine ⟨.ofSubring ((O.toSubring.comap e.φ).map e.O.subtype) fun a => ?_, fun c => (m _).2 ⟨e.w700363 c, e.w154774 c ▸ hO c⟩,
    fun a b ha hb => ?_⟩
  · rw [m, m]
    exact (e.O.mem_or_inv_mem a).elim (t a) fun h => by simpa only [inv_inv] using (t _ h).symm
  · obtain ⟨h1, h2⟩ := e.v122144 hb
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).1 (hb.trans_ne one_ne_zero)))), ← map_div₀,
      ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((e.w060751 ((e.O.valuation_le_one_iff _).1 hb.le)).2 hb))), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, div_eq_mul_inv, ← h2,
      ← e.v939105 ha h1]
    exact (m _).trans (and_iff_right (mul_mem ha h1))
end
end w816080

end
end w955610
