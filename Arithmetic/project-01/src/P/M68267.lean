import P.M21129
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open w341306 w341306.w776185
namespace w675311.w776185.w938472
theorem w387345 {N d : ℕ} {P : MvPolynomial (Fin N) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : Fin N → ℂ) :
    eval (c • x) P = c ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have e : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum]
    exact by_contra fun n => mem_support_iff.1 m (h.coeff_eq_zero n)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

theorem w967247 {B : Type} [TopologicalSpace B] {N d : ℕ} {G : B → MvPolynomial (Fin N) ℂ} {s : B}
    (h : ∀ᶠ t in 𝓝 s, (G t).IsHomogeneous d) (c : ∀ α, ContinuousAt (fun t => (G t).coeff α) s) (x : Fin N → ℂ) :
    ContinuousAt (fun q : B × (Fin N → ℂ) => eval q.2 (G q.1)) (s, x) := by
  have : ContinuousAt (fun q : B × (Fin N → ℂ) => ∑ α ∈ (Finsupp.finite_of_degree_le (σ := Fin N) d).toFinset,
      (G q.1).coeff α * ∏ i, q.2 i ^ α i) (s, x) := tendsto_finsetSum _ fun α _ =>
    ((c α).comp_of_eq continuousAt_fst rfl).mul (Continuous.continuousAt (f := fun q : B × (Fin N → ℂ) => ∏ i, q.2 i ^ α i)
      (by fun_prop))
  refine this.congr ((continuousAt_fst.eventually (p := fun t => (G t).IsHomogeneous d) h).mono fun q k => ?_)
  refine ((eval_eq' _ _).trans (Finset.sum_subset (fun α m => ?_) fun α _ m => ?_)).symm
  · exact (Finite.mem_toFinset _).2 (le_of_eq (by_contra fun n => mem_support_iff.1 m (k.coeff_eq_zero n)))
  · rw [notMem_support_iff.1 m, zero_mul]

variable {n N k d : ℕ} {J : Type} {x x' z : E N}

theorem w991100 (h : x ≠ 0) : w530770 x x ≠ 0 := fun e => h (dotProduct_star_self_eq_zero.1 e)
theorem w507307 (c : ℂ) (x y : E N) : w530770 (c • x) y = star c * w530770 x y := by rw [w530770, star_smul, smul_dotProduct]; rfl
theorem w944757 (c : ℂ) (x y : E N) : w530770 x (c • y) = c * w530770 x y := by rw [w530770, dotProduct_smul]; rfl
theorem w920869 (x x' y : E N) : w530770 (x + x') y = w530770 x y + w530770 x' y := by rw [w530770, star_add, add_dotProduct]; rfl
theorem w985479 (x y y' : E N) : w530770 x (y + y') = w530770 x y + w530770 x y' := by rw [w530770, dotProduct_add]; rfl
theorem w106321 (x z : E N) : w314679 x *ᵥ z = (w530770 x z / w530770 x x) • x := by
  ext i
  show ∑ j, x i * star (x j) / w530770 x x * z j = (∑ j, star (x j) * z j) / w530770 x x * x i
  rw [Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem v532100 (h : x' ≠ 0) (e : w314679 x' = w314679 x) : ∃ c : ℂ, c ≠ 0 ∧ x' = c • x := by
  have := w106321 x' x'
  rw [div_self (w991100 h), one_smul, e, w106321] at this
  exact ⟨_, fun c => h (by rw [← this, c, zero_smul]), this.symm⟩
theorem w762259 (h : x ≠ 0) {c : ℂ} (hc : c ≠ 0) : w314679 (c • x) = w314679 x := by
  ext i j
  have := w991100 h
  have : star c ≠ 0 := star_ne_zero.2 hc
  show c * x i * star (c * x j) / w530770 (c • x) (c • x) = x i * star (x j) / w530770 x x
  rw [w507307, w944757, star_mul']
  field_simp
theorem w851336 {T : Type} [TopologicalSpace T] {a b : T → E N} {q : T} (ha : ContinuousAt a q) (hb : ContinuousAt b q) :
    ContinuousAt (fun q => w530770 (a q) (b q)) q :=
  tendsto_finsetSum (f := fun j q => star (a q j) * b q j) Finset.univ fun j _ =>
    (continuousAt_pi.1 ha j).star.mul (continuousAt_pi.1 hb j)
def v780494 (x : E N) : Fin N → Fin N → ℂ := w314679 x
theorem w116433 (h : x ≠ 0) : ContinuousAt v780494 x :=
  continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ((continuous_apply i).continuousAt.mul
    (continuous_apply j).continuousAt.star).div (w851336 continuousAt_id continuousAt_id) (w991100 h)
theorem w956450 {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {a b : T → E N} {q : T} (ha : ContDiffAt ℝ ∞ a q)
    (hb : ContDiffAt ℝ ∞ b q) : ContDiffAt ℝ ∞ (fun q => w530770 (a q) (b q)) q :=
  ContDiffAt.sum (f := fun j q => star (a q j) * b q j) (s := Finset.univ) fun j _ =>
    (Complex.conjCLE.contDiff.contDiffAt.comp q (contDiffAt_pi.1 ha j)).mul (contDiffAt_pi.1 hb j)
theorem w108743 (x z w w' : E N) (c : ℂ) : w815918 x z (c • w + w') = star c * w815918 x z w + w815918 x z w' := by
  simp only [w815918, w920869, w507307]
  ring
theorem w331479 {p : E n → E N} {y : E n} (h : ∀ l, w815918 x z (v078156 p y l) = 0) (u : E n) : w815918 x z (fderiv ℂ p y u) = 0 := by
  rw [pi_eq_sum_univ' u, map_sum]
  refine Finset.sum_induction _ (fun w => w815918 x z w = 0) (fun a b ha hb => ?_) (by simp [w815918, w530770]) fun l _ => ?_
  · rw [← one_smul ℂ a, w108743, ha, hb, mul_zero, add_zero]
  · have := w108743 x z (v078156 p y l) 0 (u l)
    rw [add_zero, h l, mul_zero, zero_add] at this
    rw [map_smul]
    exact this.trans (by simp [w815918, w530770])
theorem lam (x : E N) (W : Fin n → E N) : ∃ Λ : E N →L[ℂ] E n, ∀ z, (fun l => w815918 x z (W l)) = Λ z :=
  ⟨LinearMap.toContinuousLinearMap ⟨⟨fun z l => w815918 x z (W l), fun a b => funext fun l => by
    simp only [w815918, w985479, Pi.add_apply]; ring⟩, fun c a => funext fun l => by
    simp only [w815918, w944757, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩, fun _ => rfl⟩

def v667774 (G : J → w704041 N) (a b : Fin N → Fin N → ℂ) : Prop :=
  ∀ x z : E N, x ≠ 0 → z ≠ 0 → w314679 x = a → w314679 z = b → ∀ w, w327731 G x w = 0 → w815918 x z w = 0
theorem w243459 {G : J → w704041 N} (hom : ∀ j, (G j).IsHomogeneous d) (x0 : x ≠ 0) (z0 : z ≠ 0) :
    v667774 G (w314679 x) (w314679 z) ↔ ∀ w, w327731 G x w = 0 → w815918 x z w = 0 := by
  refine ⟨fun h => h x z x0 z0 rfl rfl, fun h x' z' a b e e' w hw => ?_⟩
  obtain ⟨c, c0, rfl⟩ := v532100 a e
  obtain ⟨c', -, rfl⟩ := v532100 b e'
  have h1 := h w (funext fun j => by
    have := congrFun hw j
    simp only [w327731, w387345 (hom j).pderiv, mul_assoc, ← Finset.mul_sum] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0))
  have := w991100 x0
  have : star c ≠ 0 := star_ne_zero.2 c0
  rw [← mul_zero (c' / (star c * c)), ← h1]
  simp only [w815918, w507307, w944757]
  field_simp

theorem v807956 (fl : w313805) (w553964 : w366316) {G : E k → J → w704041 N} {Ω D O l L P} (g : w127666 (n := n) G Ω D O l L P) {s : E k}
    (hom : ∀ j, (G s j).IsHomogeneous d) {y₀ : E n} (hy : y₀ ∈ D) (hs : s ∈ O) (im : w566318 (fun y => P (y, s)) y₀) :
    ∃ (D₁ : Set (E n × E k)) (D' : Set (E n)) (φ : E n × E k → E n), IsOpen D₁ ∧ D' ∈ 𝓝 y₀ ∧ (y₀, s) ∈ D₁ ∧ φ (y₀, s) = y₀ ∧
      ContDiffOn ℝ ∞ φ D₁ ∧ (∀ q ∈ D₁, DifferentiableAt ℂ (fun t => φ (q.1, t)) q.2 ∧
        0 < (fderiv ℝ (fun y => φ (y, q.2)) q.1).det ∧ φ q ∈ D') ∧
      (∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, v667774 (G s) (w314679 (P (q.1, s))) (w314679 (P (y', q.2))) ↔ y' = φ q) ∧
      InjOn (fun q => (φ q, q.2)) D₁ ∧ 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s)) := by
  have ne : ∀ y ∈ D, ∀ t ∈ O, P (y, t) ≠ 0 := fun y a t b => (g.mem y a t b).1.1.1
  have w354734 := g.w187987.2.1.mem_nhds hy
  have ap : ∀ y ∈ D, AnalyticAt ℂ (fun y => P (y, s)) y := fun y a =>
    (g.w464246 (y, s) ⟨a, hs⟩).comp (f := fun y => (y, s)) (analyticAt_id.prod analyticAt_const)
  have w351761 : ∀ x z : E N, x ≠ 0 → w815918 x z x = 0 ∧ w815918 x x z = 0 := fun x z h => by
    have := w991100 h
    constructor <;> rw [w815918] <;> field_simp <;> ring
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, w911673, h7⟩ := w553964 n k
    (fun q l => w815918 (P (q.1, s)) (P (q.2.2, q.2.1)) (v078156 (fun y => P (y, s)) q.1 l)) y₀ s
    (mem_of_superset (prod_mem_nhds w354734 (prod_mem_nhds (g.w187987.2.2.mem_nhds hs) w354734)) fun q hq => by
      have a2 := g.w464246 (q.2.2, q.2.1) ⟨hq.2.2, hq.2.1⟩
      constructor
      · have c1 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.1, s)) q :=
          ((ap _ hq.1).contDiffAt.restrict_scalars ℝ).comp q contDiffAt_fst
        have c2 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => P (q.2.2, q.2.1)) q :=
          (a2.contDiffAt.restrict_scalars ℝ).comp q (f := fun q : E n × E k × E n => (q.2.2, q.2.1)) (by fun_prop)
        refine contDiffAt_pi.2 fun l => ?_
        have w915672 : ContDiffAt ℝ ∞ (fun q : E n × E k × E n => v078156 (fun y => P (y, s)) q.1 l) q :=
          (((ap _ hq.1).fderiv.contDiffAt.clm_apply contDiffAt_const).restrict_scalars ℝ).comp q contDiffAt_fst
        have i0 := w991100 (ne _ hq.1 s hs)
        simp only [w815918, div_eq_mul_inv]
        exact ((w956450 w915672 c2).mul ((w956450 c1 c1).inv i0)).sub
          (((w956450 c1 c2).mul (w956450 w915672 c1)).mul (((w956450 c1 c1).pow 2).inv (pow_ne_zero 2 i0)))
      · obtain ⟨Λ, hΛ⟩ := lam (P (q.1, s)) (v078156 (fun y => P (y, s)) q.1)
        exact (Λ.differentiableAt.comp q.2 (a2.differentiableAt.comp q.2 (f := fun r : E k × E n => (r.2, r.1))
          (by fun_prop))).congr_of_eventuallyEq (Eventually.of_forall fun r => hΛ _))
    (mem_of_superset w354734 fun y a => funext fun l => (w351761 _ _ (ne y a s hs)).2) (by
      obtain ⟨Λ, hΛ⟩ := lam (P (y₀, s)) (v078156 (fun y => P (y, s)) y₀)
      have hd : HasFDerivAt (fun y' l => w815918 (P (y₀, s)) (P (y', s)) (v078156 (fun y => P (y, s)) y₀ l)) _ y₀ :=
        ((Λ.hasFDerivAt.comp y₀ im.1.differentiableAt.hasFDerivAt).restrictScalars ℝ).congr_of_eventuallyEq
          (Eventually.of_forall fun r => hΛ _)
      rw [hd.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have t := (fl n N _ (fun _ => 0) y₀ im).2.2.2.2.1
      have t1 := (t (-u)).2 fun v => by
        rw [map_neg, zero_sub, neg_neg]
        exact w331479 (congrFun ((hΛ _).trans hu)) v
      exact neg_eq_zero.1 (t1.symm.trans ((t 0).2 fun v => by simp [w815918, w530770])))
  refine ⟨D₁, D', φ, h1, h2.mem_nhds (h4 ▸ (w911673 _ h3).2.2.1), h3, h4, h5, fun q a => ⟨(w911673 q a).1, (w911673 q a).2.1, (w911673 q a).2.2.1⟩,
    fun q a y' b => ?_, h7⟩
  rw [w243459 hom (ne _ a.2.1 s hs) (ne _ b.2 _ a.2.2), ← (w911673 q a.1).2.2.2 y' b.1]
  have m := (g.mem _ a.2.1 s hs).2.2.2
  refine ⟨fun h => funext fun l => h _ ((m _).2 ⟨0, Pi.single l 1, by rw [zero_smul, zero_add]; rfl⟩), fun h w hw => ?_⟩
  obtain ⟨c, u, rfl⟩ := (m w).1 hw
  rw [w108743, (w351761 _ _ (ne _ a.2.1 s hs)).1, w331479 (congrFun h), mul_zero, add_zero]

theorem w873438 {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → w704041 N} (w002935 : w675311.w505523 n d a b U G) {s : E k} (hs : s ∈ U)
    (A : Set (Fin N → Fin N → ℂ)) (hA : IsOpen A) (h : ∀ x ∈ v439092 (G s), w314679 x ∈ A) : ∀ᶠ t in 𝓝 s, ∀ x ∈ v439092 (G t), w314679 x ∈ A := by
  have w535036 := w002935.isOpen.mem_nhds hs
  filter_upwards [w535036, (isCompact_sphere (0 : E N) 1).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => (∀ j, eval x (G t j) = 0) → w314679 x ∈ A) fun x hx => by
      have x0 : x ≠ 0 := Metric.ne_of_mem_sphere hx one_ne_zero
      by_cases c : ∀ j, eval x (G s j) = 0
      · exact (((w116433 x0).comp_of_eq (continuousAt_snd (p := (s, x))) rfl).eventually (hA.mem_nhds (h x ⟨x0, c⟩))).mono
          fun _ k _ => k
      · obtain ⟨j, c⟩ := not_forall.1 c
        exact ((w967247 (mem_of_superset w535036 fun t a => w002935.form t a j) (fun α => (w002935.holo j α s hs).continuousAt) x).eventually_ne c).mono
          fun _ k m => absurd (m j) k] with t w410407 ht x hx
  have n0 := norm_ne_zero_iff.2 hx.1
  rw [← w762259 hx.1 (inv_ne_zero (Complex.ofReal_ne_zero.2 n0))]
  exact ht _ (by simp [norm_smul, n0]) fun j => by rw [w387345 (w002935.form t w410407 j), hx.2 j, mul_zero]

section
theorem v831783 {A B : Type} (ρ : A → B → Prop) (h : ∀ x, ∃! z, ρ x z) (h' : ∀ z, ∃! x, ρ x z) :
    ∃ e : A ≃ B, ∀ x z, ρ x z → e x = z := by
  choose f f1 f2 using h
  choose g g1 g2 using h'
  exact ⟨⟨f, g, fun x => (g2 _ _ (f1 x)).symm, fun z => (f2 _ _ (g1 z)).symm⟩, fun x z k => (f2 x z k).symm⟩

theorem pull {A B X : Type} {ε : A → X} {ε' : B → X} (i : Function.Injective ε') {ρ : X → X → Prop}
    (h : ∀ x ∈ range ε, ∃! z, z ∈ range ε' ∧ ρ x z) (x : A) : ∃! z, ρ (ε x) (ε' z) := by
  obtain ⟨_, ⟨⟨z, rfl⟩, k⟩, u⟩ := h _ ⟨x, rfl⟩
  exact ⟨z, k, fun z' k' => i (u _ ⟨⟨z', rfl⟩, k'⟩)⟩

variable {X B Y : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
theorem w305471 {M : B → Set X} {R : X → X → Prop} {s : B} {y₀ : Y} {A : Set X} {f : X → Y} {D D' : Set Y} {O : Set B}
    {Q : Y × B → X} {D₁ : Set (Y × B)} {φ : Y × B → Y} (hA : IsOpen A) (hf : ContinuousOn f A) (hD : D ∈ 𝓝 y₀) (hO : O ∈ 𝓝 s)
    (hD' : D' ∈ 𝓝 y₀) (w731726 : D₁ ∈ 𝓝 (y₀, s)) (hQ : ContinuousAt Q (y₀, s)) (hφ : ContinuousAt φ (y₀, s)) (w425015 : φ (y₀, s) = y₀)
    (al : ∀ t ∈ O, ∀ a ∈ M t ∩ A, f a ∈ D ∧ Q (f a, t) = a) (be : ∀ t ∈ O, ∀ y ∈ D, Q (y, t) ∈ M t ∩ A ∧ f (Q (y, t)) = y)
    (rel : ∀ q ∈ D₁ ∩ D ×ˢ O, ∀ y' ∈ D' ∩ D, R (Q (q.1, s)) (Q (y', q.2)) ↔ y' = φ q) (inj : InjOn (fun q => (φ q, q.2)) D₁)
    (w955998 : 𝓝 (y₀, s) ≤ Filter.map (fun q => (φ q, q.2)) (𝓝 (y₀, s))) :
    (∃ A ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s, ∀ x ∈ M s ∩ A, ∀ x' ∈ M s ∩ A, ∀ z ∈ M t ∩ A, ∀ z' ∈ M t ∩ A,
      R x z → R x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (Q (y₀, s)), ∃ A' ∈ 𝓝 (Q (y₀, s)), ∀ᶠ t in 𝓝 s,
    (∀ x ∈ M s ∩ A', ∃ z ∈ M t ∩ A, R x z) ∧ ∀ z ∈ M t ∩ A', ∃ x ∈ M s ∩ A, R x z := by
  have w232236 := mem_of_mem_nhds hO
  obtain ⟨⟨-, a1⟩, a2⟩ := be s w232236 y₀ (mem_of_mem_nhds hD)
  have nb : ∀ V ∈ 𝓝 y₀, A ∩ f ⁻¹' V ∈ 𝓝 (Q (y₀, s)) := fun V hV =>
    inter_mem (hA.mem_nhds a1) ((hf.continuousAt (hA.mem_nhds a1)).preimage_mem_nhds (a2.symm ▸ hV))
  refine ⟨?_, fun A₂ h₂ => ?_⟩
  · obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 w731726
    refine ⟨_, nb _ (inter_mem hV hD'), mem_of_superset (inter_mem hW hO) fun t ht => ?_⟩
    have k : ∀ x ∈ M s ∩ (A ∩ f ⁻¹' (V ∩ D')), ∀ z ∈ M t ∩ (A ∩ f ⁻¹' (V ∩ D')), R x z → f z = φ (f x, t) := fun x hx z hz r => by
      obtain ⟨x1, w838305⟩ := al s w232236 x ⟨hx.1, hx.2.1⟩
      obtain ⟨w617143, w020316⟩ := al t ht.2 z ⟨hz.1, hz.2.1⟩
      exact (rel (f x, t) ⟨sub ⟨hx.2.2.1, ht.1⟩, x1, ht.2⟩ _ ⟨hz.2.2.2, w617143⟩).1 (by rwa [w838305, w020316])
    intro x hx x' hx' z hz z' hz' r r'
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [← (al t ht.2 z ⟨hz.1, hz.2.1⟩).2, ← (al t ht.2 z' ⟨hz'.1, hz'.2.1⟩).2, k x hx z hz r, k x' hx' z' hz' r', e]
    · have := inj (x₁ := (f x, t)) (x₂ := (f x', t)) (sub ⟨hx.2.2.1, ht.1⟩) (sub ⟨hx'.2.2.1, ht.1⟩)
        (Prod.ext (by rw [← k x hx z hz r, ← k x' hx' z' hz' r', e] : φ (f x, t) = φ (f x', t)) rfl)
      rw [← (al s w232236 x ⟨hx.1, hx.2.1⟩).2, ← (al s w232236 x' ⟨hx'.1, hx'.2.1⟩).2, (Prod.mk.inj this).1]
  have t1 : Tendsto φ (𝓝 (y₀, s)) (𝓝 y₀) := by have := hφ.tendsto; rwa [w425015] at this
  have E₁ : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D' ∩ D ∧ Q (φ q, q.2) ∈ A₂ ∧ Q (q.1, s) ∈ A₂} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem w731726 (prod_mem_nhds hD hO)) (inter_mem (t1 (inter_mem hD' hD)) (inter_mem
      ((hQ.tendsto.comp (t1.prodMk_nhds continuousAt_snd)) h₂) ((hQ.tendsto.comp (continuousAt_fst.prodMk_nhds tendsto_const_nhds)) h₂)))
  obtain ⟨V, hV, W, hW, sub⟩ := mem_nhds_prod_iff.1 (inter_mem E₁ (w955998 (image_mem_map E₁)))
  refine ⟨_, nb V hV, mem_of_superset hW fun t ht => ⟨fun x hx => ?_, fun z hz => ?_⟩⟩
  · obtain ⟨w087246, w105579, w358612, -⟩ := (sub (show (f x, t) ∈ V ×ˢ W from ⟨hx.2.2, ht⟩)).1
    exact ⟨_, ⟨(be t w087246.2.2 _ w105579.2).1.1, w358612⟩, by have := (rel _ w087246 _ w105579).2 rfl; rwa [(al s w232236 x ⟨hx.1, hx.2.1⟩).2] at this⟩
  · obtain ⟨⟨y, t'⟩, ⟨w087246, w105579, -, w862949⟩, e⟩ := (sub (show (f z, t) ∈ V ×ˢ W from ⟨hz.2.2, ht⟩)).2
    obtain rfl : t' = t := (Prod.ext_iff.1 e).2
    refine ⟨_, ⟨(be s w232236 _ w087246.2.1).1.1, w862949⟩, ?_⟩
    have := (rel _ w087246 _ w105579).2 rfl
    rwa [show φ (y, t') = f z from (Prod.ext_iff.1 e).1, (al t' w087246.2.2 z ⟨hz.1, hz.2.1⟩).2] at this

end

variable {a b : ℕ} [Fintype J] {U : Set (E k)} {G : E k → J → w704041 N} {Z : E k → w990568 n}
  {ε : ∀ t, (Z t).M → Fin N → Fin N → ℂ} {s : E k}

theorem w996675 (fl : w313805) (ge : w170231) (gc : w960306) (w553964 : w366316) (w002935 : w675311.w505523 n d a b U G)
    (pj : ∀ t ∈ U, v547096 d (G t) (Z t) (ε t)) (hs : s ∈ U) (x : (Z s).M) :
    ((∃ A ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s, ∀ x ∈ range (ε s) ∩ A, ∀ x' ∈ range (ε s) ∩ A, ∀ z ∈ range (ε t) ∩ A, ∀ z' ∈ range (ε t) ∩ A,
      v667774 (G s) x z → v667774 (G s) x' z' → (x = x' ↔ z = z')) ∧ ∀ A ∈ 𝓝 (ε s x), ∃ A' ∈ 𝓝 (ε s x), ∀ᶠ t in 𝓝 s,
      (∀ x ∈ range (ε s) ∩ A', ∃ z ∈ range (ε t) ∩ A, v667774 (G s) x z) ∧ ∀ z ∈ range (ε t) ∩ A', ∃ x ∈ range (ε s) ∩ A, v667774 (G s) x z) ∧
    ∀ δ > (0 : ℝ), ∃ (D : Set (E n × E k)) (O : Set (E k)) (c₀ : w289150 n (Z s).M) (c : ∀ t ∈ O, w289150 n (Z t).M)
      (φ : E n × E k → E n) (P : E n × E k → E N), IsOpen D ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ D ∧ w660551 c₀ ∧ (∀ t h, w660551 (c t h)) ∧
      ContDiffOn ℝ ∞ φ D ∧ ∀ y t, (y, t) ∈ D → ∃ h : t ∈ O, (y ∈ c₀.target ∧ φ (y, t) ∈ (c t h).target ∧
        DifferentiableAt ℂ (fun t => φ (y, t)) t ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det) ∧
        (dist (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t)))) < δ ∧ v667774 (G s) (ε s (c₀.symm y)) (ε t ((c t h).symm (φ (y, t))))) ∧
        w478944 (G t) (ε t) (c t h) (fun y' => P (y', t)) ((c t h).symm (φ (y, t))) ∧ w478944 (G s) (ε s) c₀ (fun y' => P (y', s)) (c₀.symm y) ∧
        AnalyticAt ℂ P (φ (y, t), t) ∧ (∀ᶠ q in 𝓝 (φ (y, t), t), P q ∈ v439092 (G q.2)) ∧ w530770 (P (y, s)) (P (φ (y, t), t)) ≠ 0 := by
  obtain ⟨x₀, h₀, e₀⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, g, g1, w232236, w182991, g2⟩ := ge n N k d a b J U G w002935 s hs x₀ h₀
  obtain ⟨w261256, w917920⟩ := g.w069986 s w232236 x₀ ⟨h₀, g1⟩ g2
  generalize L x₀ = y₀ at w261256 w917920
  obtain ⟨A, w657810, f, cf, ch⟩ := gc n N k d J G Ω D O l L P g ⟨y₀, w261256⟩
  choose c c1 c2 w915672 using fun t (h : t ∈ O) => ch t h (w002935.form t (w182991 h)) _ (ε t) (pj t (w182991 h)).lines
  have w419095 : ∀ t h, ∀ y ∈ D, (c t h).symm y ∈ (c t h).source ∧ c t h ((c t h).symm y) = y ∧ ε t ((c t h).symm y) = v780494 (P (y, t)) :=
    fun t h y m => by
      have m' := (c1 t h).ge m
      have := (w915672 t h _ ((c t h).map_target m')).2.1
      rw [(c t h).right_inv m'] at this
      exact ⟨(c t h).map_target m', (c t h).right_inv m', this⟩
  obtain ⟨s1, s2, w624511⟩ := w419095 s w232236 y₀ w261256
  obtain rfl : x = (c s w232236).symm y₀ := (pj s hs).lines.1.injective (e₀.symm.trans (by rw [w624511, w917920]; rfl))
  obtain ⟨D₁, D', φ, h1, h2, h3, h4, h5, w911673, h7, w376869, w004267⟩ := v807956 fl w553964 g (w002935.form s hs) w261256 w232236
    (by have := (w915672 s w232236 _ s1).2.2.2.self_of_nhds.1; rwa [s2] at this)
  have w354734 := g.w187987.2.1.mem_nhds w261256
  have w846961 := g.w187987.2.2.mem_nhds w232236
  have w593578 := (g.w464246 (y₀, s) ⟨w261256, w232236⟩).continuousAt
  have P0 : P (y₀, s) ≠ 0 := (g.mem y₀ w261256 s w232236).1.1.1
  have w430135 : ContinuousAt (fun q => v780494 (P q)) (y₀, s) := (w116433 P0).comp w593578
  have w162877 := h5.continuousOn.continuousAt (h1.mem_nhds h3)
  refine ⟨?_, fun δ δ0 => ?_⟩
  · rw [w624511]
    refine w305471 (M := fun t => range (ε t)) (Q := fun q => v780494 (P q)) (A := A) (f := f) w657810 cf w354734 w846961 h2
      (h1.mem_nhds h3) w430135 w162877 h4 ?_ (fun t h y m => ?_) h7 w376869 w004267
    · rintro t h _ ⟨⟨z, rfl⟩, m⟩
      have m' := (c2 t h).ge m
      obtain ⟨e1, e2, -⟩ := w915672 t h z m'
      exact ⟨e1 ▸ (c1 t h).le ((c t h).map_source m'), (congrArg (fun y => w314679 (P (y, t))) e1).symm.trans e2.symm⟩
    · obtain ⟨t1, t2, w823203⟩ := w419095 t h y m
      exact ⟨⟨⟨_, w823203⟩, w823203 ▸ (c2 t h).le t1⟩, (congrArg f w823203).symm.trans ((w915672 t h _ t1).1.symm.trans t2)⟩
  have u1 : ContinuousAt (fun q : E n × E k => (q.1, s)) (y₀, s) := continuousAt_fst.prodMk continuousAt_const
  have w780697 : ContinuousAt (fun q : E n × E k => (φ q, q.2)) (y₀, s) := w162877.prodMk continuousAt_snd
  have w991243 : (φ (y₀, s), s) = (y₀, s) := by rw [h4]
  have nb : {q | q ∈ D₁ ∩ D ×ˢ O ∧ φ q ∈ D ∧ dist (v780494 (P (q.1, s))) (v780494 (P (φ q, q.2))) < δ ∧
      w530770 (P (q.1, s)) (P (φ q, q.2)) ≠ 0} ∈ 𝓝 (y₀, s) :=
    inter_mem (inter_mem (h1.mem_nhds h3) (prod_mem_nhds w354734 w846961)) (inter_mem (w162877.preimage_mem_nhds (h4.symm ▸ w354734)) (inter_mem
      (((w430135.comp_of_eq u1 rfl).dist (w430135.comp_of_eq w780697 w991243)).eventually_lt_const (by simpa [h4] using δ0))
      ((w851336 (w593578.comp_of_eq u1 rfl) (w593578.comp_of_eq w780697 w991243)).eventually_ne (by simpa [h4] using w991100 P0))))
  have hc := fun t h => ((pj t (w182991 h)).w499379 (c t h)).2 fun x m => ⟨_, (w915672 t h x m).2.2⟩
  refine ⟨_, O, c s w232236, c, φ, P, isOpen_interior, s1, s2.symm ▸ mem_interior_iff_mem_nhds.2 nb, hc s w232236, hc,
    h5.mono fun q m => (interior_subset m).1.1, fun y t m => ?_⟩
  obtain ⟨⟨w087246, w105579, w358612⟩, w862949, w343697, w330112⟩ := interior_subset m
  obtain ⟨t1, -, w823203⟩ := w419095 t w358612 _ w862949
  obtain ⟨r1, -, w080042⟩ := w419095 s w232236 y w105579
  refine ⟨w358612, ⟨(c1 s w232236).ge w105579, (c1 t w358612).ge w862949, (w911673 _ w087246).1, (w911673 _ w087246).2.1⟩, ?_, (w915672 t w358612 _ t1).2.2, (w915672 s w232236 _ r1).2.2,
    g.w464246 _ ⟨w862949, w358612⟩, mem_of_superset ((g.w187987.2.1.prod g.w187987.2.2).mem_nhds ⟨w862949, w358612⟩) fun q m => (g.mem _ m.1 _ m.2).1.1, w330112⟩
  rw [w823203, w080042]
  exact ⟨w343697, (h7 _ ⟨w087246, w105579, w358612⟩ _ ⟨(w911673 _ w087246).2.2, w862949⟩).2 rfl⟩
end w675311.w776185.w938472
namespace w675311.w776185

open w938472 in
theorem w522331 : w313805 → w736837 → w170231 → w960306 → w366316 → w869441 → w255824 := by
  intro fl _ ge gc w553964 nb n N k d a b J _ U G Z ε w002935 pj s hs
  classical
  have key := w996675 fl ge gc w553964 w002935 pj hs
  have w535036 := w002935.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (v667774 (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A w657810 h => by
      filter_upwards [w535036, w873438 w002935 hs A w657810 fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t w410407 ht z m
      obtain ⟨x, m', rfl⟩ := (pj t w410407).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 w911673 h7 using fun x => (key x).2 δ δ0
  have w962180 : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, w807116, w785121⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (w962180 x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and w535036))
  choose e he using fun t : W => w938472.v831783 _ (w938472.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (w938472.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ v667774 (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have w130284 : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((w911673 x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (w962180 x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  refine ⟨W, w807116, w785121, fun t m => (hW m).2.2, fun t => (w130284 t).homeoOfEquivCompactToT2, fun x t w714283 => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW w714283).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod w807116), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (w911673 x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, w714283⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).w499379 _]
  · obtain ⟨ht, w087246, w105579, w358612⟩ := h7 x₀ _ _ r.1
    have q : (w130284 t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ w105579
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv w087246.2.1, w358612⟩

end w675311.w776185
