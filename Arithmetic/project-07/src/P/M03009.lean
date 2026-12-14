module
public import P.M48012

@[expose] public section

noncomputable section
namespace w387988.w897473
open Module IntermediateField Finset Polynomial

namespace w999279

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  {P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)} (Y : v938478 P)

theorem w475689 : Function.Injective (aeval (R := k) (AdjoinSimple.gen k 𝓑.t)) := by
  intro p q hpq
  apply transcendental_iff_injective.mp 𝓑.transcendental
  have := congrArg (k⟮𝓑.t⟯).val hpq
  simpa [← aeval_algHom_apply] using this

theorem w883884 (N : ℕ) :
    LinearIndependent k fun n : Fin N => (AdjoinSimple.gen k 𝓑.t) ^ (n : ℕ) := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (aeval (AdjoinSimple.gen k 𝓑.t)).toLinearMap (LinearMap.ker_eq_bot.mpr w475689)
  have h' := h.comp (fun n : Fin N => (n : ℕ)) Fin.val_injective
  convert h' using 1
  ext n
  simp

theorem w396862 (N : ℕ) :
    LinearIndependent k fun q : Fin N × Fin (𝓑.m + 1) => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2 := by
  have h := linearIndependent_smul (w883884 (𝓑 := 𝓑) N) 𝓑.ω.linearIndependent
  convert h using 1
  ext q
  simp [Algebra.smul_def]

def v724479 : Y.E := Y.y 𝓑.t

theorem v450144 (a : Fin (𝓑.m + 1) → P.L[X])
    (h : ∑ l, aeval (v724479 Y) (a l) * Y.y (𝓑.ω l) = 0) (l : Fin (𝓑.m + 1)) : a l = 0 := by
  set N := (univ.sup fun l => (a l).natDegree) + 1
  have hN : ∀ l, (a l).natDegree < N := fun l =>
    Nat.lt_succ_of_le (le_sup (f := fun l => (a l).natDegree) (mem_univ l))
  let v : Fin N × Fin (𝓑.m + 1) → K := fun q => 𝓑.t ^ (q.1 : ℕ) * 𝓑.ω q.2
  have w573381 : LinearIndependent P.L (Y.y ∘ v) := by
    have h1 := Y.independent _ (v ∘ finProdFinEquiv.symm)
      ((w396862 N).comp _ finProdFinEquiv.symm.injective)
    have h2 := h1.comp _ finProdFinEquiv.injective
    convert h2 using 1
    ext q
    simp
  have hsum : ∑ q, (a q.2).coeff q.1 • (Y.y ∘ v) q = 0 := by
    rw [← h, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun l _ => ?_
    rw [aeval_eq_sum_range' (hN l), sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun n => (a l).coeff n • v724479 Y ^ n * Y.y (𝓑.ω l)) N]
    refine sum_congr rfl fun n _ => ?_
    simp [v, v724479]
  ext n
  by_cases hn : n < N
  · simpa using Fintype.linearIndependent_iff.mp w573381 _ hsum (⟨n, hn⟩, l)
  · simp [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hN l) (not_lt.mp hn))]

def w111519 (f : Y.E) : Prop :=
  ∃ a : Fin (𝓑.m + 1) → P.L[X], f = ∑ l, aeval (v724479 Y) (a l) * Y.y (𝓑.ω l)

variable {Y}

theorem w111519.add {f g : Y.E} (hf : w111519 Y f) (hg : w111519 Y g) :
    w111519 Y (f + g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  exact ⟨a + b, by simp [add_mul, sum_add_distrib]⟩

theorem w111519.w228618 {f : Y.E} (hf : w111519 Y f) (h : P.L[X]) :
    w111519 Y (aeval (v724479 Y) h * f) := by
  obtain ⟨a, rfl⟩ := hf
  exact ⟨fun l => h * a l, by simp [mul_sum, mul_assoc]⟩

theorem w111519.v078602 {α : Type} (s : Finset α) {f : α → Y.E} (hf : ∀ i ∈ s, w111519 Y (f i)) :
    w111519 Y (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => w111519.add) ⟨0, by simp⟩ hf

theorem w665983 : Y.y (𝓑.ω 0) = 1 := by
  rw [𝓑.w692732]
  simp

theorem w635876 (h : P.L[X]) : w111519 Y (aeval (v724479 Y) h) :=
  ⟨Pi.single 0 h, by simp [Pi.single_apply, apply_ite (aeval (v724479 Y)), ite_mul, w665983]⟩

theorem w519642 (l : Fin (𝓑.m + 1)) : w111519 Y (Y.y (𝓑.ω l)) :=
  ⟨Pi.single l 1, by simp [Pi.single_apply]⟩

theorem w195445 (q : k[X]) : Y.y (aeval 𝓑.t q) = aeval (v724479 Y) (q.map (algebraMap k P.L)) := by
  rw [aeval_map_algebraMap, ← aeval_algHom_apply]
  rfl

theorem w032282 (l l' : Fin (𝓑.m + 1)) : Y.y (𝓑.ω l) * Y.y (𝓑.ω l') =
    ∑ a, aeval (v724479 Y) ((𝓑.table l l' a).map (algebraMap k P.L)) * Y.y (𝓑.ω a) := by
  rw [← map_mul, 𝓑.mul_eq, map_sum]
  simp [w195445]

theorem w111519.mul {f g : Y.E} (hf : w111519 Y f) (hg : w111519 Y g) :
    w111519 Y (f * g) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  rw [sum_mul_sum]
  refine w111519.v078602 _ fun l _ => w111519.v078602 _ fun l' _ => ?_
  have : aeval (v724479 Y) (a l) * Y.y (𝓑.ω l) * (aeval (v724479 Y) (b l') * Y.y (𝓑.ω l')) =
      aeval (v724479 Y) (a l * b l') * (Y.y (𝓑.ω l) * Y.y (𝓑.ω l')) := by
    rw [map_mul]; ring
  rw [this, w032282]
  exact (w111519.v078602 _ fun a _ => (w519642 a).w228618 _).w228618 _

theorem w810570 (j : 𝓑.v185394 ⊕ ι) (h : P.L[X]) : ∃ h' : P.L[X], Y.pd j (aeval (v724479 Y) h) = aeval (v724479 Y) h' := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', hp'⟩ := hp
    obtain ⟨q', hq'⟩ := hq
    exact ⟨p' + q', by simp [hp', hq']⟩
  | monomial n c =>
    refine ⟨monomial n (P.pd j c), ?_⟩
    have hU : Y.pd j (v724479 Y) = 0 := Y.w286263 j _
    simp [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, hU, Y.w871231, mul_comm]

theorem w111519.v592540 {f : Y.E} (hf : w111519 Y f) (j : 𝓑.v185394 ⊕ ι) : w111519 Y (Y.pd j f) := by
  obtain ⟨a, rfl⟩ := hf
  rw [map_sum]
  refine w111519.v078602 _ fun l _ => ?_
  obtain ⟨h', hh'⟩ := w810570 (Y := Y) j (a l)
  rw [Derivation.leibniz, Y.w286263, smul_zero, zero_add, hh', smul_eq_mul, mul_comm]
  exact (w519642 l).w228618 _

variable (Y) in
def v110816 (e : ℕ) : Subalgebra P.L Y.E where
  carrier := {f | ∃ h : P.L[X], h.eval (e : P.L) ≠ 0 ∧ w111519 Y (aeval (v724479 Y) h * f)}
  mul_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := hf.mul hg
    rwa [map_mul, mul_mul_mul_comm]
  add_mem' := by
    rintro f g ⟨h, hh, hf⟩ ⟨h', hh', hg⟩
    refine ⟨h * h', by simp [hh, hh'], ?_⟩
    have := (hf.w228618 h').add (hg.w228618 h)
    convert this using 1
    simp only [map_mul]
    ring
  algebraMap_mem' c := ⟨1, by simp, by simpa using w635876 (Y := Y) (C c)⟩

theorem w111519.v121055 {f g : Y.E} (hf : w111519 Y f) (hg : w111519 Y g) :
    w111519 Y (f - g) := by
  have := hf.add (hg.w228618 (-1))
  simpa [sub_eq_add_neg] using this

theorem w806450 {e : ℕ} {f : Y.E} (hf : w111519 Y f) : f ∈ v110816 Y e :=
  ⟨1, by simp, by simpa using hf⟩

theorem w307070 {e : ℕ} (j : 𝓑.v185394 ⊕ ι) {f : Y.E} (hf : f ∈ v110816 Y e) : Y.pd j f ∈ v110816 Y e := by
  obtain ⟨h, hh, hb⟩ := hf
  obtain ⟨h', hh'⟩ := w810570 (Y := Y) j h
  refine ⟨h * h, by simp [hh], ?_⟩
  have := ((hb.v592540 j).w228618 h).v121055 (hb.w228618 h')
  convert this using 1
  rw [Derivation.leibniz, hh', smul_eq_mul, smul_eq_mul, map_mul]
  ring

variable (Y) in
def w482093 (e : ℕ) : v110816 Y e := ⟨v724479 Y, w806450 (by simpa using w635876 (Y := Y) X)⟩

variable (Y) in
def w201348 (e : ℕ) (l : Fin (𝓑.m + 1)) : v110816 Y e := ⟨Y.y (𝓑.ω l), w806450 (w519642 l)⟩

theorem w219833 {e : ℕ} (q : P.L[X]) : ((aeval (w482093 Y e) q : v110816 Y e) : Y.E) = aeval (v724479 Y) q :=
  (aeval_algHom_apply (v110816 Y e).val (w482093 Y e) q).symm.trans rfl

variable (Y) in
def w542244 (e : ℕ) : Ideal (v110816 Y e) := Ideal.span {w482093 Y e - (e : v110816 Y e)}

variable (Y) in
abbrev w198823 (e : ℕ) : Type := v110816 Y e ⧸ w542244 Y e

variable (Y) in
def reduce (e : ℕ) : v110816 Y e →ₐ[P.L] w198823 Y e := Ideal.Quotient.mkₐ P.L (w542244 Y e)

theorem w386708 (e : ℕ) : reduce Y e (w482093 Y e) = (e : w198823 Y e) := by
  have h : reduce Y e (w482093 Y e - (e : v110816 Y e)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  rw [map_sub, map_natCast, sub_eq_zero] at h
  exact h

theorem w204157 (e : ℕ) (q : P.L[X]) :
    reduce Y e (aeval (w482093 Y e) q) = algebraMap P.L (w198823 Y e) (q.eval (e : P.L)) := by
  rw [← aeval_algHom_apply, w386708, ← map_natCast (algebraMap P.L (w198823 Y e)),
    aeval_algebraMap_apply, coe_aeval_eq_eval]

variable (Y) in
def w100640 (e : ℕ) (l : Fin (𝓑.m + 1)) : w198823 Y e := reduce Y e (w201348 Y e l)

theorem w518799 (e : ℕ) (x : v110816 Y e) (a : Fin (𝓑.m + 1) → P.L[X])
    (hx : (x : Y.E) = ∑ l, aeval (v724479 Y) (a l) * Y.y (𝓑.ω l)) :
    reduce Y e x = ∑ l, (a l).eval (e : P.L) • w100640 Y e l := by
  have : x = ∑ l, aeval (w482093 Y e) (a l) * w201348 Y e l := by
    apply Subtype.ext
    simp [hx, w219833, w201348]
  rw [this, map_sum]
  simp [w204157, w100640, Algebra.smul_def]

theorem w918436 (e : ℕ) : ⊤ ≤ Submodule.span P.L (Set.range (w100640 Y e)) := by
  rintro z -
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨h, hh, a, ha⟩ := x.2
  have hr := w518799 e (aeval (w482093 Y e) h * x) a (by simpa [w219833] using ha)
  rw [map_mul, w204157, ← Algebra.smul_def] at hr
  have : Ideal.Quotient.mk _ x = reduce Y e x := rfl
  rw [this, ← inv_smul_smul₀ hh (reduce Y e x), hr]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))

theorem w251481 (e : ℕ) : LinearIndependent P.L (w100640 Y e) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have hmem : (∑ l, c l • w201348 Y e l) ∈ w542244 Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simpa [map_sum, map_smul, w100640] using hc
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp hmem
  obtain ⟨h, hh, a, ha⟩ := o.2
  have ho' : (o : Y.E) * (v724479 Y - e) = ∑ l, c l • Y.y (𝓑.ω l) := by
    simpa [w482093, w201348] using congrArg Subtype.val ho
  have hz := v450144 Y (fun l => h * C (c l) - (X - C (e : P.L)) * a l) (by
    calc _ = aeval (v724479 Y) h * ((o : Y.E) * (v724479 Y - e)) -
          (v724479 Y - e) * (aeval (v724479 Y) h * o) := by
            rw [ho', ha, mul_sum, mul_sum, ← sum_sub_distrib]
            refine sum_congr rfl fun l _ => ?_
            simp [Algebra.smul_def]
            ring
      _ = 0 := by ring) l
  have := congrArg (eval (e : P.L)) hz
  simpa [hh] using this

variable (Y) in
def w054537 (e : ℕ) : Basis (Fin (𝓑.m + 1)) P.L (w198823 Y e) :=
  Basis.mk (w251481 e) (w918436 e)

variable (Y) in
def w301877 (e : ℕ) : v110816 Y e →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  (Algebra.leftMulMatrix (w054537 Y e)).comp (reduce Y e)

theorem w857354 (e : ℕ) (l : Fin (𝓑.m + 1)) : w054537 Y e l = w100640 Y e l :=
  Basis.mk_apply _ _ _

theorem w132522 (e : ℕ) (c : Fin (𝓑.m + 1) → P.L) (a : Fin (𝓑.m + 1)) :
    (w054537 Y e).repr (∑ i, c i • w100640 Y e i) a = c a := by
  simp_rw [← w857354]
  rw [Basis.repr_sum_self]

theorem w822299 (e : ℕ) (f : v110816 Y e) (a b : Fin (𝓑.m + 1)) :
    w301877 Y e f a b = (w054537 Y e).repr (reduce Y e (f * w201348 Y e b)) a := by
  simp [w301877, Algebra.leftMulMatrix_eq_repr_mul, w857354, w100640]

theorem w112545 (j : 𝓑.v185394 ⊕ ι) (c : P.L) (i : Fin (𝓑.m + 1)) :
    Y.pd j (c • Y.y (𝓑.ω i)) = P.pd j c • Y.y (𝓑.ω i) := by
  rw [Algebra.smul_def, Derivation.leibniz, Y.w286263, Y.w871231]
  simp [Algebra.smul_def, mul_comm]

theorem w918859 (e : ℕ) (j : 𝓑.v185394 ⊕ ι) (x : v110816 Y e) (c : Fin (𝓑.m + 1) → P.L)
    (hx : reduce Y e x = ∑ i, c i • w100640 Y e i) :
    reduce Y e ⟨Y.pd j x, w307070 j x.2⟩ = ∑ i, P.pd j (c i) • w100640 Y e i := by
  have h0 : x - ∑ i, c i • w201348 Y e i ∈ w542244 Y e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change reduce Y e _ = 0
    simp [map_sum, map_smul, hx, w100640]
  obtain ⟨o, ho⟩ := Ideal.mem_span_singleton'.mp h0
  have ho' : (o : Y.E) * (v724479 Y - e) = x - ∑ i, c i • Y.y (𝓑.ω i) := by
    simpa [w482093, w201348] using congrArg Subtype.val ho
  have hd := congrArg (Y.pd j) ho'
  have hU : Y.pd j (v724479 Y - e) = 0 := by simp [v724479, Y.w286263]
  rw [Derivation.leibniz, hU, smul_zero, zero_add, map_sub, map_sum, smul_eq_mul] at hd
  simp only [w112545] at hd
  have h1 : (⟨Y.pd j x, w307070 j x.2⟩ : v110816 Y e) - ∑ i, P.pd j (c i) • w201348 Y e i =
      ⟨Y.pd j o, w307070 j o.2⟩ * (w482093 Y e - e) := by
    apply Subtype.ext
    simp [w482093, w201348]
    linear_combination -hd
  have h2 : reduce Y e ((⟨Y.pd j x, w307070 j x.2⟩ : v110816 Y e) -
      ∑ i, P.pd j (c i) • w201348 Y e i) = 0 := by
    rw [h1]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  rw [map_sub, sub_eq_zero, map_sum] at h2
  simpa [w100640] using h2

theorem w305713 (e : ℕ) (j : 𝓑.v185394 ⊕ ι) (f : v110816 Y e) :
    w301877 Y e ⟨Y.pd j f, w307070 j f.2⟩ = (w301877 Y e f).map (P.pd j) := by
  ext a b
  rw [Matrix.map_apply, w822299, w822299]
  set c := fun i => (w054537 Y e).repr (reduce Y e (f * w201348 Y e b)) i with w839225
  have hc : reduce Y e (f * w201348 Y e b) = ∑ i, c i • w100640 Y e i := by
    conv_lhs => rw [← (w054537 Y e).sum_repr (reduce Y e (f * w201348 Y e b))]
    simp [c, w857354]
  have hd := w918859 e j (f * w201348 Y e b) c hc
  have : (⟨Y.pd j ((f * w201348 Y e b : v110816 Y e) : Y.E), w307070 j (f * w201348 Y e b).2⟩ :
      v110816 Y e) = ⟨Y.pd j f, w307070 j f.2⟩ * w201348 Y e b :=
    Subtype.ext (by simp [Derivation.leibniz, w201348, Y.w286263, mul_comm])
  rw [this] at hd
  rw [hd, w132522]

theorem w978256 (e : ℕ) (p : 𝓑.v185394 ⊕ ι) : (e : P.L) - P.x p 𝓑.t ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← map_natCast (algebraMap k P.L), ← (P.x p).commutes] at h
  apply 𝓑.transcendental
  rw [← (P.x p).toRingHom.injective h]
  exact isAlgebraic_algebraMap _

theorem w615306 (p : 𝓑.v185394 ⊕ ι) : Y.v901826 p = aeval (v724479 Y) (X - C (P.x p 𝓑.t)) := by
  simp [v938478.v901826, v724479]

theorem w211839 (p : 𝓑.v185394 ⊕ ι) : Y.v901826 p ≠ 0 := by
  intro h
  rw [w615306] at h
  have := v450144 Y (Pi.single 0 (X - C (P.x p 𝓑.t)))
    (by simpa [Pi.single_apply, apply_ite (aeval (v724479 Y)), ite_mul, w665983] using h) 0
  exact X_sub_C_ne_zero _ (by simpa using this)

theorem w554777 (p : 𝓑.v185394 ⊕ ι) :
    Y.v901826 p * Y.kernel p = ∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l) := by
  rw [v938478.kernel, mul_div_cancel₀ _ (w211839 p)]

theorem w816747 (e : ℕ) (p : 𝓑.v185394 ⊕ ι) : Y.kernel p ∈ v110816 Y e := by
  refine ⟨X - C (P.x p 𝓑.t), by simpa using w978256 (P := P) e p, ?_⟩
  rw [← w615306, w554777]
  refine w111519.v078602 _ fun l _ => ?_
  rw [Algebra.smul_def, ← aeval_C (v724479 Y)]
  exact (w519642 l).w228618 _

variable (Y) in
def w226729 (e : ℕ) (p : 𝓑.v185394 ⊕ ι) : v110816 Y e := ⟨Y.kernel p, w816747 e p⟩

theorem w064117 (e : ℕ) (p : 𝓑.v185394 ⊕ ι) : reduce Y e (w226729 Y e p) =
    reduce Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • w201348 Y e l) := by
  have h : aeval (w482093 Y e) (X - C (P.x p 𝓑.t)) * w226729 Y e p = ∑ l, P.x p (𝓑.dual l) • w201348 Y e l := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, w219833, w226729, w201348]
    rw [← w615306, w554777]
    simp
  have h' := congrArg (reduce Y e) h
  rw [map_mul, w204157, ← Algebra.smul_def] at h'
  rw [map_smul, ← h', smul_smul, eval_sub, eval_X, eval_C,
    inv_mul_cancel₀ (w978256 e p), one_smul]

theorem w440564 (e : ℕ) (l a b : Fin (𝓑.m + 1)) :
    w301877 Y e (w201348 Y e l) a b = aeval (e : P.L) (𝓑.table l b a) := by
  rw [w822299, w518799 e _ (fun c => (𝓑.table l b c).map (algebraMap k P.L))
    (by simp [w201348, w032282]), w132522,
    eval_map_algebraMap]

theorem w584851 (e : ℕ) (p : 𝓑.v185394 ⊕ ι) : w301877 Y e (w226729 Y e p) =
    ((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • w301877 Y e (w201348 Y e l) := by
  have : w301877 Y e (w226729 Y e p) =
      w301877 Y e (((e : P.L) - P.x p 𝓑.t)⁻¹ • ∑ l, P.x p (𝓑.dual l) • w201348 Y e l) := by
    simp only [w301877, AlgHom.comp_apply, w064117]
  rw [this, map_smul, map_sum]
  simp only [map_smul]

theorem w147697 (e : ℕ) (p : 𝓑.v185394 ⊕ ι) (q : k[X]) : aeval (e : P.L) q ∈ P.v121055 {p} := by
  rw [← map_natCast (algebraMap k P.L), aeval_algebraMap_apply]
  exact IntermediateField.algebraMap_mem _ _

theorem w548865 (p : 𝓑.v185394 ⊕ ι) (f : K) : P.x p f ∈ P.v121055 {p} :=
  IntermediateField.subset_adjoin k _ (Set.mem_biUnion (Set.mem_singleton p) ⟨f, rfl⟩)

theorem w621386 (e : ℕ) (p : 𝓑.v185394 ⊕ ι) (a b : Fin (𝓑.m + 1)) :
    w301877 Y e (w226729 Y e p) a b ∈ P.v121055 {p} := by
  rw [w584851, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine mul_mem (inv_mem (sub_mem (IntermediateField.natCast_mem _ _) (w548865 p _))) (sum_mem fun l _ => ?_)
  rw [Matrix.smul_apply, smul_eq_mul, w440564]
  exact mul_mem (w548865 p _) (w147697 e p _)

theorem w227307 (q : k[X]) :
    algebraMap k⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen k 𝓑.t) q) = aeval 𝓑.t q := by
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]

theorem w833876 (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = aeval (AdjoinSimple.gen k 𝓑.t) (∑ a, 𝓑.table l a a) := by
  rw [Algebra.trace_eq_matrix_trace 𝓑.ω, Matrix.trace, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, 𝓑.mul_eq]
  have : ∑ c, aeval 𝓑.t (𝓑.table l a c) * 𝓑.ω c =
      ∑ c, aeval (AdjoinSimple.gen k 𝓑.t) (𝓑.table l a c) • 𝓑.ω c := by
    refine sum_congr rfl fun c _ => ?_
    rw [Algebra.smul_def, w227307]
  rw [this, Basis.repr_sum_self]

theorem w232849 (l : Fin (𝓑.m + 1)) :
    Algebra.trace k⟮𝓑.t⟯ K (𝓑.ω l) = if l = 0 then ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) else 0 := by
  split_ifs with h
  · subst h
    rw [𝓑.w692732, ← map_one (algebraMap k⟮𝓑.t⟯ K), Algebra.trace_algebraMap,
      Module.finrank_eq_card_basis 𝓑.ω]
    simp
  · exact 𝓑.w412264 l h

theorem w218702 (l : Fin (𝓑.m + 1)) :
    ∑ a, 𝓑.table l a a = if l = 0 then ((𝓑.m + 1 : ℕ) : k[X]) else 0 := by
  apply w475689 (𝓑 := 𝓑)
  rw [← w833876, w232849]
  split_ifs <;> simp

variable [CharZero k]

theorem w811415 : 𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable k⟮𝓑.t⟯ K := Algebra.IsSeparable.of_integral _ _
  rw [← sub_eq_zero]
  refine (traceForm_nondegenerate k⟮𝓑.t⟯ K).1 _ fun n => ?_
  have h : Algebra.traceForm k⟮𝓑.t⟯ K (𝓑.dual 0 * ((𝓑.m + 1 : ℕ) : K) - 1) = 0 := by
    refine 𝓑.ω.ext fun l => ?_
    have hc : ((𝓑.m + 1 : ℕ) : K) = algebraMap k⟮𝓑.t⟯ K ((𝓑.m + 1 : ℕ) : k⟮𝓑.t⟯) := by simp
    rw [Algebra.traceForm_apply, LinearMap.zero_apply, sub_mul, one_mul, map_sub, hc,
      mul_assoc, mul_comm, mul_assoc, ← Algebra.smul_def, LinearMap.map_smul,
      𝓑.w075722, w232849]
    split_ifs <;> simp
  exact LinearMap.congr_fun h n

theorem w143444 (e : ℕ) (p : 𝓑.v185394 ⊕ ι) :
    (w301877 Y e (w226729 Y e p)).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹ := by
  have h : ∀ l, (w301877 Y e (w201348 Y e l)).trace = if l = 0 then ((𝓑.m + 1 : ℕ) : P.L) else 0 := by
    intro l
    simp only [Matrix.trace, Matrix.diag_apply, w440564]
    rw [← map_sum, w218702]
    split_ifs <;> simp
  rw [w584851, Matrix.trace_smul, Matrix.trace_sum]
  have hd : P.x p (𝓑.dual 0) * ((𝓑.m + 1 : ℕ) : P.L) = 1 := by
    rw [← map_natCast (P.x p), ← map_mul, w811415, map_one]
  simp only [Matrix.trace_smul, h, smul_eq_mul, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  rw [hd, mul_one]

end w999279

theorem w395455 : w999279 := by
  intro k K _ _ _ _ 𝓑 ι _ P Y e
  exact ⟨{
    O := w999279.v110816 Y e
    mat := w999279.w301877 Y e
    w050415 := fun j _ hf => w999279.w307070 j hf
    w678673 := fun j f => w999279.w305713 e j f
    w621610 := fun p => w999279.w816747 e p
    w187763 := fun p a b => w999279.w621386 e p a b
    w647850 := fun p => w999279.w143444 e p }⟩

end w387988.w897473
