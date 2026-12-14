import Mathlib
import P.M82902

set_option autoImplicit false
noncomputable section
namespace w581521.v169275
open Matrix w581521.w397618 w581521.w397618.w534253

section w290419
variable (T : w534253)

theorem w900992 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn w340002 id ({f} : Set T.R) := (linearIndepOn_singleton_iff w340002).2 hf
  have h2 := T.ind {f} h1
  have h3 := (linearIndepOn_singleton_iff ℂ).1 h2
  apply h3
  funext x
  exact h x

theorem w918960 (g : ℕ → T.R) (L : ℕ) (hg : ∀ j, T.v593690 j (g j))
    (hs : ∑ j ∈ Finset.range L, g j = 0) (j : ℕ) (hj : j < L) : g j = 0 := by
  apply w900992
  intro x
  let P : Polynomial ℂ := ∑ i ∈ Finset.range L, Polynomial.C (T.ev x (g i)) * Polynomial.X ^ i
  have w432456 : ∀ s : ℂ, s ≠ 0 → P.eval s = 0 := by
    intro s hs0
    have e : ∀ i, T.ev (Units.mk0 s hs0 • x) (g i) = s ^ i * T.ev x (g i) := fun i => hg i _ x
    have h0 : T.ev (Units.mk0 s hs0 • x) (∑ i ∈ Finset.range L, g i) = 0 := by rw [hs, map_zero]
    rw [map_sum] at h0
    simp only [e] at h0
    simp only [P, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hP : P = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    exact w432456 s hs
  have hc := congrArg (fun q => Polynomial.coeff q j) hP
  simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  simpa [Finset.sum_ite_eq, hj] using hc

theorem w954284 (j : ℕ) : T.v593690 j 0 := fun s x => by simp

theorem w591213 {j : ℕ} {f g : T.R} (hf : T.v593690 j f) (hg : T.v593690 j g) : T.v593690 j (f + g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ j * T.ev x g := hg s x
    show T.ev (s • x) (f + g) = s.1 ^ j * T.ev x (f + g)
    rw [map_add, map_add, h1, h2]; ring

theorem w985836 {j : ℕ} {f : T.R} (hf : T.v593690 j f) : T.v593690 j (-f) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    show T.ev (s • x) (-f) = s.1 ^ j * T.ev x (-f)
    rw [map_neg, map_neg, h1]; ring

theorem w226100 {j : ℕ} {f g : T.R} (hf : T.v593690 j f) (hg : T.v593690 j g) : T.v593690 j (f - g) := by
  rw [sub_eq_add_neg]; exact w591213 T hf (w985836 T hg)

theorem w225040 {j l : ℕ} {f g : T.R} (hf : T.v593690 j f) (hg : T.v593690 l g) : T.v593690 (j + l) (f * g) :=
  fun s x => by
    have h1 : T.ev (s • x) f = s.1 ^ j * T.ev x f := hf s x
    have h2 : T.ev (s • x) g = s.1 ^ l * T.ev x g := hg s x
    show T.ev (s • x) (f * g) = s.1 ^ (j + l) * T.ev x (f * g)
    rw [map_mul, map_mul, h1, h2]; ring

theorem w708451 : T.v593690 0 1 := fun s x => by simp

theorem w117453 (b : w340002) : T.v593690 0 (algebraMap w340002 T.R b) := fun s x => by simp

noncomputable def w111943 (f : T.R) : ℕ := Classical.choose (T.w779923 f)
noncomputable def w207881 (f : T.R) : ℕ → T.R := Classical.choose (Classical.choose_spec (T.w779923 f))
noncomputable def w656667 (j : ℕ) (f : T.R) : T.R := if j < w111943 T f then w207881 T f j else 0

theorem w955473 (f : T.R) (j : ℕ) : T.v593690 j (w207881 T f j) :=
  (Classical.choose_spec (Classical.choose_spec (T.w779923 f))).1 j

theorem w658533 (f : T.R) : f = ∑ j ∈ Finset.range (w111943 T f), w207881 T f j :=
  (Classical.choose_spec (Classical.choose_spec (T.w779923 f))).2

theorem w987316 (j : ℕ) (f : T.R) : T.v593690 j (w656667 T j f) := by
  unfold w656667; split_ifs
  · exact w955473 T f j
  · exact w954284 T j

theorem w325745 (j : ℕ) (f : T.R) (h : w111943 T f ≤ j) : w656667 T j f = 0 := by
  unfold w656667; rw [if_neg (by omega)]

theorem w356234 (u : ℕ → T.R) (n L : ℕ) (w607361 : n ≤ L) (hu : ∀ j, n ≤ j → u j = 0) :
    ∑ j ∈ Finset.range L, u j = ∑ j ∈ Finset.range n, u j := by
  symm
  apply Finset.sum_subset (Finset.range_subset_range.2 w607361)
  intro j _ hj
  exact hu j (by simpa using hj)

theorem w201269 (f : T.R) : f = ∑ j ∈ Finset.range (w111943 T f), w656667 T j f := by
  conv_lhs => rw [w658533 T f]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  unfold w656667; rw [if_pos (Finset.mem_range.1 hj)]

theorem w533132 (f : T.R) (h : ℕ → T.R) (M : ℕ) (hh : ∀ j, T.v593690 j (h j))
    (hM : ∀ j, M ≤ j → h j = 0) (hf : f = ∑ j ∈ Finset.range M, h j) (j : ℕ) :
    w656667 T j f = h j := by
  by_cases hj : j < w111943 T f + M
  · have hs : ∑ i ∈ Finset.range (w111943 T f + M), (w656667 T i f - h i) = 0 := by
      rw [Finset.sum_sub_distrib,
        w356234 T _ (w111943 T f) _ (by omega) (fun i hi => w325745 T i f hi),
        w356234 T _ M _ (by omega) hM, ← w201269 T f, ← hf, sub_self]
    exact sub_eq_zero.1 (w918960 T (fun i => w656667 T i f - h i) _
      (fun i => w226100 T (w987316 T i f) (hh i)) hs j hj)
  · rw [w325745 T j f (by omega), hM j (by omega)]

theorem w665840 (d : ℕ) (e : T.R) (he : T.v593690 d e) (j : ℕ) :
    w656667 T j e = if j = d then e else 0 := by
  refine w533132 T e (fun j => if j = d then e else 0) (d + 1) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · subst h; exact he
    · exact w954284 T j
  · rw [if_neg (by omega)]
  · rw [Finset.sum_ite_eq' (Finset.range (d + 1)) d, if_pos (Finset.mem_range.2 (by omega))]

theorem w141294 (j : ℕ) : w656667 T j 0 = 0 := by
  rw [w665840 T 0 0 (w954284 T 0) j]; split_ifs <;> rfl

theorem w152106 (f g : T.R) (j : ℕ) : w656667 T j (f + g) = w656667 T j f + w656667 T j g := by
  refine w533132 T (f + g) (fun j => w656667 T j f + w656667 T j g) (w111943 T f + w111943 T g)
    (fun j => w591213 T (w987316 T j f) (w987316 T j g)) (fun j hj => ?_) ?_ j
  · rw [w325745 T j f (by omega), w325745 T j g (by omega), add_zero]
  · rw [Finset.sum_add_distrib,
      w356234 T _ (w111943 T f) _ (by omega) (fun i hi => w325745 T i f hi),
      w356234 T _ (w111943 T g) _ (by omega) (fun i hi => w325745 T i g hi),
      ← w201269 T f, ← w201269 T g]

theorem w118600 (f : T.R) (j : ℕ) : w656667 T j (-f) = -w656667 T j f := by
  have h := w152106 T f (-f) j
  rw [add_neg_cancel, w141294] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem w325388 (f g : T.R) (j : ℕ) : w656667 T j (f - g) = w656667 T j f - w656667 T j g := by
  rw [sub_eq_add_neg, w152106, w118600, ← sub_eq_add_neg]

theorem w863356 (d : ℕ) (e : T.R) (he : T.v593690 d e) (f : T.R) (j : ℕ) :
    w656667 T j (e * f) = if d ≤ j then e * w656667 T (j - d) f else 0 := by
  refine w533132 T (e * f) (fun j => if d ≤ j then e * w656667 T (j - d) f else 0)
    (d + w111943 T f) (fun j => ?_) (fun j hj => ?_) ?_ j
  · split_ifs with h
    · have := w225040 T he (w987316 T (j - d) f)
      rwa [Nat.add_sub_cancel' h] at this
    · exact w954284 T j
  · split_ifs with h
    · rw [w325745 T (j - d) f (by omega), mul_zero]
    · rfl
  · rw [Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range d, (if d ≤ x then e * w656667 T (x - d) f else 0) = 0 :=
      Finset.sum_eq_zero (fun x hx => if_neg (by simp at hx; omega))
    have h2 : ∀ x, (if d ≤ d + x then e * w656667 T (d + x - d) f else 0) = e * w656667 T x f :=
      fun x => by rw [if_pos (by omega), Nat.add_sub_cancel_left]
    rw [h1, zero_add, Finset.sum_congr rfl (fun x _ => h2 x), ← Finset.mul_sum, ← w201269 T f]

theorem w796359 (G : Set T.R) (hG : ∀ g ∈ G, ∃ d, T.v593690 d g) (f : T.R)
    (hf : f ∈ Subring.closure G) (j : ℕ) : w656667 T j f ∈ Subring.closure G := by
  rw [Subring.mem_closure_iff] at hf
  revert j
  induction hf using AddSubgroup.closure_induction with
  | mem y hy =>
    induction hy using Submonoid.closure_induction_left with
    | one =>
      intro j
      rw [w665840 T 0 1 (w708451 T) j]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | mul_left g hg y hy ih =>
      intro j
      obtain ⟨d, hd⟩ := hG g hg
      rw [w863356 T d g hd y j]
      split_ifs
      · exact mul_mem (Subring.subset_closure hg) (ih (j - d))
      · exact zero_mem _
  | zero => intro j; rw [w141294]; exact zero_mem _
  | add x y hx hy ihx ihy => intro j; rw [w152106]; exact add_mem (ihx j) (ihy j)
  | neg x hx ih => intro j; rw [w118600]; exact neg_mem (ih j)

end w290419

section w719260
variable {T : w534253} (m : T.w558391) (V : ValuationSubring ℂ)

theorem w890469 (a : m.A V ⊤) (j : ℕ) : w656667 T j a.1 ∈ m.A V ⊤ := by
  refine w796359 T ((T.w220534 V ⊤ : Set T.R) ∪ Set.range m.z) ?_ a.1 a.2 j
  rintro g (hg | ⟨i, rfl⟩)
  · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hg
    exact ⟨0, w117453 T b⟩
  · exact ⟨1, m.w617143 i⟩

theorem w237109 (w : m.A V ⊤) (hw : w ∈ m.v657442 V ⊤) (j : ℕ) :
    ∃ u ∈ m.v657442 V ⊤, u.1 = w656667 T j w.1 := by
  suffices H : ∀ c : m.A V ⊤, ∀ j, ∃ u ∈ m.v657442 V ⊤, u.1 = w656667 T j (c.1 * w.1) by
    simpa using H 1 j
  have hw' : w ∈ Submodule.span (m.A V ⊤)
      {a : m.A V ⊤ | ∃ b : w340002, V.valuation (b : ℂ) < 1 ∧ a.1 = algebraMap w340002 T.R b} := hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, hxb⟩ := hx
    intro c j
    have hx' : x ∈ m.v657442 V ⊤ := Ideal.subset_span ⟨b, hb, hxb⟩
    refine ⟨⟨w656667 T j c.1, w890469 m V c j⟩ * x, Ideal.mul_mem_left _ _ hx', ?_⟩
    rw [mul_comm c.1 x.1, hxb, w863356 T 0 _ (w117453 T b), if_pos (Nat.zero_le _),
      Nat.sub_zero, ← hxb, mul_comm]
    rfl
  | zero => intro c j; exact ⟨0, zero_mem _, by simp [w141294]⟩
  | add x y hx hy ihx ihy =>
    intro c j
    obtain ⟨u₁, h₁, e₁⟩ := ihx c j
    obtain ⟨w188269, h₂, e₂⟩ := ihy c j
    exact ⟨u₁ + w188269, add_mem h₁ h₂, by simp only [AddMemClass.coe_add, mul_add, w152106, e₁, e₂]⟩
  | smul c' x hx ih =>
    intro c j
    obtain ⟨u, hu, e⟩ := ih (c * c') j
    exact ⟨u, hu, by rw [e]; simp only [smul_eq_mul, MulMemClass.coe_mul, mul_assoc]⟩

theorem w057018 {κ : Type} [Field κ] (r : m.A V ⊤ →+* κ) (hr : w583508 r) (d : ℕ) (D : m.A V ⊤)
    (hD : T.v593690 d D.1) (j : ℕ) (b : κ) (hb : w861256 r j b) (c : m.A V ⊤) (hc : r D * b = r c) :
    ∃ a : m.A V ⊤, T.v593690 (d + j) a.1 ∧ r D * b = r a := by
  obtain ⟨d₀, a₁, a₂, h1, h2, w376289, hba⟩ := hb
  have hw : c * a₂ - D * a₁ ∈ m.v657442 V ⊤ := by
    rw [← hr.1]
    rw [map_sub, map_mul, map_mul, ← hc, ← hba]; ring
  obtain ⟨u, hu, w219420⟩ := w237109 m V _ hw (d + j + d₀)
  refine ⟨⟨w656667 T (d + j) c.1, w890469 m V c _⟩, w987316 T _ _, ?_⟩
  have w838079 : T.v593690 (d + j + d₀) (D.1 * a₁.1) := by
    have := w225040 T hD h1
    rwa [show d + (d₀ + j) = d + j + d₀ by ring] at this
  have e : w656667 T (d + j + d₀) (c * a₂ - D * a₁).1 = w656667 T (d + j) c.1 * a₂.1 - D.1 * a₁.1 := by
    rw [show (c * a₂ - D * a₁).1 = a₂.1 * c.1 - D.1 * a₁.1 by push_cast; ring, w325388,
      w863356 T d₀ a₂.1 h2 c.1, if_pos (by omega), Nat.add_sub_cancel,
      w665840 T _ _ w838079, if_pos rfl]
    ring
  have hr0 : r u = 0 := (hr.1 u).2 hu
  have hu' : u = ⟨w656667 T (d + j) c.1, w890469 m V c _⟩ * a₂ - D * a₁ :=
    Subtype.ext (w219420.trans (e.trans rfl))
  rw [hu', map_sub, map_mul, map_mul, sub_eq_zero] at hr0
  have h3 : (r D * b) * r a₂ = r ⟨w656667 T (d + j) c.1, w890469 m V c _⟩ * r a₂ := by
    rw [hr0, mul_assoc, hba]
  exact mul_right_cancel₀ w376289 h3

end w719260

def w760230 : Prop := ∀ (T : w534253) (m : T.w558391) K π s, m.v282432 K → ∃ (d : ℕ) (D : T.R), T.v593690 d D ∧
  ∀ K' V p, K ≤ K' → m.v282432 K' → m.w767388 V K' π s p → ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), w583508 r →
    ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ b, r.IsIntegralElem b → ∃ c : m.A V ⊤, r D' * b = r c

theorem w044051 (h : w760230) : w913123 := by
  intro T m K π s hK
  obtain ⟨d, D, hD, H⟩ := h T m K π s hK
  refine ⟨d, D, hD, fun K' V p hKK' hK' hg κ _ r hr => ?_⟩
  obtain ⟨D', hD', w713276, hc⟩ := H K' V p hKK' hK' hg κ r hr
  refine ⟨D', hD', w713276, fun j b hb hint => ?_⟩
  obtain ⟨c, hc'⟩ := hc b hint
  exact w057018 m V r hr d D' (by rw [hD']; exact hD) j b hb c hc'

section euler
open Polynomial
open scoped Pointwise

theorem w251267 {R₀ κ : Type} [CommRing R₀] [IsDomain R₀] [IsIntegrallyClosed R₀] [Field κ]
    [Algebra R₀ κ] (hinj : Function.Injective (algebraMap R₀ κ)) (θ : κ) (G : R₀[X]) (hG : G.Monic)
    (w293279 : aeval θ G = 0) (hG' : aeval θ (derivative G) ≠ 0)
    (hgen : ∀ y : κ, ∃ u ∈ Algebra.adjoin R₀ {θ}, ∃ v ∈ Algebra.adjoin R₀ {θ}, v ≠ 0 ∧ y * v = u)
    (b : κ) (hb : IsIntegral R₀ b) : aeval θ (derivative G) * b ∈ Algebra.adjoin R₀ {θ} := by
  have : FaithfulSMul R₀ κ := (faithfulSMul_iff_algebraMap_injective R₀ κ).2 hinj
  letI : Algebra (FractionRing R₀) κ := FractionRing.liftAlgebra R₀ κ
  haveI : IsScalarTower R₀ (FractionRing R₀) κ := FractionRing.isScalarTower_liftAlgebra R₀ κ
  have hθ : IsIntegral R₀ θ := ⟨G, hG, w293279⟩
  obtain ⟨H, hH⟩ := minpoly.isIntegrallyClosed_dvd hθ w293279
  have w646646 : aeval θ (minpoly R₀ θ) = 0 := minpoly.aeval R₀ θ
  have w197245 : aeval θ (derivative G) = aeval θ (derivative (minpoly R₀ θ)) * aeval θ H := by
    rw [hH, derivative_mul, map_add, map_mul, map_mul, w646646, zero_mul, add_zero]
  have hM' : aeval θ (derivative (minpoly R₀ θ)) ≠ 0 := by
    intro h; apply hG'; rw [w197245, h, zero_mul]
  have w717726 : aeval θ (derivative (minpoly (FractionRing R₀) θ)) = aeval θ (derivative (minpoly R₀ θ)) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' (FractionRing R₀) hθ, derivative_map,
      aeval_map_algebraMap]
  have w153682 : IsIntegral (FractionRing R₀) θ := hθ.tower_top
  have htop : Algebra.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w153682.isAlgebraic, eq_top_iff]
    intro y _
    obtain ⟨u, hu, v, w573381, w961853, hyv⟩ := hgen y
    have hle : Algebra.adjoin R₀ {θ} ≤
        (IntermediateField.adjoin (FractionRing R₀) {θ}).toSubalgebra.restrictScalars R₀ := by
      rw [Algebra.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact IntermediateField.mem_adjoin_simple_self (FractionRing R₀) θ
    have hy : y = u * v⁻¹ := by rw [← hyv, mul_assoc, mul_inv_cancel₀ w961853, mul_one]
    rw [hy]
    exact (IntermediateField.adjoin (FractionRing R₀) {θ}).mul_mem (hle hu)
      ((IntermediateField.adjoin (FractionRing R₀) {θ}).inv_mem (hle w573381))
  have w512015 : IntermediateField.adjoin (FractionRing R₀) {θ} = ⊤ := by
    rw [← IntermediateField.toSubalgebra_inj, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w153682.isAlgebraic,
      htop, IntermediateField.top_toSubalgebra]
  haveI : FiniteDimensional (FractionRing R₀) κ := by
    have h1 := IntermediateField.adjoin.finiteDimensional w153682
    rw [w512015] at h1
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have w138067 : IsSeparable (FractionRing R₀) θ := by
    apply (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible w153682)).2
    intro h0
    apply hM'
    rw [← w717726, h0, map_zero]
  haveI : Algebra.IsSeparable (FractionRing R₀) κ := by
    haveI h2 := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (FractionRing R₀) κ).2 w138067
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin (FractionRing R₀) {θ} := by rw [w512015]; trivial
    have h3 := Algebra.IsSeparable.isSeparable (FractionRing R₀) (⟨y, hy⟩ : IntermediateField.adjoin (FractionRing R₀) {θ})
    unfold IsSeparable at h3 ⊢
    rwa [IntermediateField.minpoly_eq] at h3
  have key := traceForm_dualSubmodule_adjoin R₀ (FractionRing R₀) htop hθ
  have w598188 : b ∈ (Algebra.traceForm (FractionRing R₀) κ).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin R₀ {θ})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have hint : IsIntegral R₀ (b * a) := hb.mul (adjoin_le_integralClosure hθ ha)
    have w592256 := Algebra.isIntegral_trace (L := FractionRing R₀) hint
    obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.1 w592256
    rw [Submodule.mem_one]
    exact ⟨c, by rw [hc, Algebra.traceForm_apply]⟩
  rw [key] at w598188
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 w598188
  have e : aeval θ (derivative G) *
      ((aeval θ (derivative (minpoly (FractionRing R₀) θ)))⁻¹ • a) = aeval θ H * a := by
    rw [w717726, smul_eq_mul, w197245]
    field_simp
  rw [e]
  exact Subalgebra.mul_mem _ (Polynomial.aeval_mem_adjoin_singleton R₀ θ) ha

end euler

end w581521.v169275
