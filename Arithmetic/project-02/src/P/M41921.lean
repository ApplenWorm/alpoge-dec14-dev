import P.M49747
import P.M81413

noncomputable section

open scoped LaurentSeries TensorProduct

namespace w439130.w705092.w738162.v884413
open w541206 w541206.BaseChange

variable {F : Type} [Field F]

theorem w511546 {K : Type} [Field K] {x : K⸨X⸩} {n : ℤ} (hn : x.coeff n ≠ 0)
    (hlt : ∀ m < n, x.coeff m = 0) : x.order = n ∧ x.leadingCoeff = x.coeff n := by
  have hx : x ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : x.order ≤ n := HahnSeries.order_le_of_coeff_ne_zero hn
  have h2 : x.order = n := by
    by_contra h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hx
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (hlt _ (lt_of_le_of_ne h1 h))
  exact ⟨h2, by rw [HahnSeries.leadingCoeff_eq, h2]⟩

theorem w776819 {K : Type} [Field K] {k : ℕ} {y : K⸨X⸩} (h : w371391 k y) :
    y ≠ 0 ∧ y.order = -k := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  exact ⟨fun h0 => h1 (by simp [h0]), (w511546 h1 h.2).1⟩

theorem w855623 (E : Type) [Field E] [Algebra F E] {k : ℕ} {y : F⸨X⸩} (h : w371391 k y) :
    w371391 k (y.map (algebraMap F E)) :=
  ⟨by simp [h.1], fun n hn => by simp [h.2 n hn]⟩

theorem w674701 {K : Type} [Field K] (b : ℕ → K⸨X⸩) (l : ℕ →₀ K)
    (hb : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k) {k₀ : ℕ} (hk₀ : k₀ ∈ l.support)
    (hmax : ∀ k ∈ l.support, k ≤ k₀) :
    (Finsupp.linearCombination K b l).order = -k₀ ∧
      (Finsupp.linearCombination K b l).leadingCoeff = l k₀ * (b k₀).leadingCoeff := by
  classical
  have hcoeff : ∀ n, (Finsupp.linearCombination K b l).coeff n = ∑ k ∈ l.support, l k * (b k).coeff n := by
    intro n
    rw [Finsupp.linearCombination_apply, Finsupp.sum, HahnSeries.coeff_sum]
    simp [HahnSeries.coeff_smul]
  have hz : ∀ k ∈ l.support, ∀ n : ℤ, n < -(k : ℤ) → (b k).coeff n = 0 := fun k hk n hn =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hn)
  have htop : (Finsupp.linearCombination K b l).coeff (-(k₀ : ℤ)) = l k₀ * (b k₀).leadingCoeff := by
    rw [hcoeff, Finset.sum_eq_single k₀]
    · rw [HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk w713276
      have := hmax k hk
      rw [hz k hk _ (by omega), mul_zero]
    · intro h
      exact absurd hk₀ h
  have w800715 : ∀ m < -(k₀ : ℤ), (Finsupp.linearCombination K b l).coeff m = 0 := by
    intro m hm
    rw [hcoeff]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := hmax k hk
    rw [hz k hk m (by omega), mul_zero]
  have w713276 : l k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (Finsupp.mem_support_iff.1 hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := w511546 (htop ▸ w713276) w800715
  exact ⟨h1, h2.trans htop⟩

theorem w620888 {K : Type} [Field K] (b : ℕ → K⸨X⸩) (P : Set ℕ)
    (hb : ∀ k ∈ P, b k ≠ 0 ∧ (b k).order = -k) : LinearIndepOn K b P := by
  rw [linearIndepOn_iff]
  intro l hl h0
  by_contra w713276
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 w713276
  have hb' : ∀ k ∈ l.support, b k ≠ 0 ∧ (b k).order = -k := fun k hk => hb k (hl hk)
  have h := (w674701 b l hb' (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).2
  rw [h0, HahnSeries.leadingCoeff_zero] at h
  exact mul_ne_zero (Finsupp.mem_support_iff.1 (l.support.max'_mem hs))
    (HahnSeries.leadingCoeff_ne_zero.2 (hb' _ (l.support.max'_mem hs)).1) h.symm

theorem w317732 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) (y : L⸨X⸩) :
    algebraMap K L⸨X⸩ c * y = algebraMap K L c • y := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_mul_eq_smul]

theorem v201466 {K L : Type} [Field K] [Field L] [Algebra K L] (c : K) :
    algebraMap K L⸨X⸩ c = algebraMap K L c • (1 : L⸨X⸩) := by
  rw [← w317732, mul_one]

theorem w075639 {K : Type} [Field K] (c : K) (y : K⸨X⸩) : c • y = algebraMap K K⸨X⸩ c * y := by
  rw [w317732, Algebra.algebraMap_self, RingHom.id_apply]

theorem w136011 {A : Subalgebra F F⸨X⸩} (c : F) {a : F⸨X⸩} (ha : a ∈ A) : c • a ∈ A := by
  have := A.mul_mem (A.algebraMap_mem c) ha
  rwa [w317732, Algebra.algebraMap_self, RingHom.id_apply] at this

def w058573 (A : Subalgebra F F⸨X⸩) (k : ℕ) : Prop := ∃ a ∈ A, a ≠ 0 ∧ a.order = -k

open Classical in
def w538198 (A : Subalgebra F F⸨X⸩) (k : ℕ) : F⸨X⸩ :=
  if h : w058573 A k then (h.choose.leadingCoeff)⁻¹ • h.choose else 0

theorem w222754 (A : Subalgebra F F⸨X⸩) (k : ℕ) : w538198 A k ∈ A := by
  unfold w538198
  split_ifs with h
  · exact w136011 _ h.choose_spec.1
  · exact zero_mem _

theorem w891697 {A : Subalgebra F F⸨X⸩} {k : ℕ} (h : w058573 A k) :
    w371391 k (w538198 A k) := by
  obtain ⟨-, w713276, w472461⟩ := h.choose_spec
  have hlc : h.choose.coeff (-(k : ℤ)) = h.choose.leadingCoeff := by rw [HahnSeries.leadingCoeff_eq, w472461]
  have w262404 : h.choose.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 w713276
  simp only [w538198, h, ↓reduceDIte]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [HahnSeries.coeff_smul, hlc, smul_eq_mul, inv_mul_cancel₀ w262404]
  · rw [HahnSeries.coeff_smul, HahnSeries.coeff_eq_zero_of_lt_order (by rw [w472461]; exact hn), smul_zero]

theorem w913451 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {x : F⸨X⸩} (hx : x ∈ A) :
    x ∈ Submodule.span F (w538198 A '' {k | w058573 A k}) := by
  suffices h : ∀ N : ℕ, ∀ x ∈ A, (-x.order).toNat = N →
      x ∈ Submodule.span F (w538198 A '' {k | w058573 A k}) from h _ x hx rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hx hN
  by_cases hx0 : x = 0
  · rw [hx0]
    exact zero_mem _
  have hxo := hA x hx
  have w472461 : x.order = -N := by omega
  have hP : w058573 A N := ⟨x, hx, hx0, w472461⟩
  obtain ⟨hm1, w304552⟩ := w891697 hP
  have hy : x - x.leadingCoeff • w538198 A N ∈ A :=
    sub_mem hx (w136011 _ (w222754 A N))
  have hmem : x.leadingCoeff • w538198 A N ∈ Submodule.span F (w538198 A '' {k | w058573 A k}) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨N, hP, rfl⟩)
  suffices w336925 : x - x.leadingCoeff • w538198 A N ∈
      Submodule.span F (w538198 A '' {k | w058573 A k}) by
    simpa using add_mem w336925 hmem
  set y := x - x.leadingCoeff • w538198 A N with w198322
  by_cases hy0 : y = 0
  · rw [hy0]
    exact zero_mem _
  have w639332 : ∀ n ≤ -(N : ℤ), y.coeff n = 0 := by
    intro n hn
    rw [w198322, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases hn.lt_or_eq with h | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (w472461 ▸ h), w304552 n h, mul_zero, sub_zero]
    · rw [hm1, mul_one, HahnSeries.leadingCoeff_eq, w472461, sub_self]
  have hlt : -(N : ℤ) < y.order := by
    by_contra h
    push Not at h
    have h3 := HahnSeries.leadingCoeff_ne_zero.2 hy0
    rw [HahnSeries.leadingCoeff_eq] at h3
    exact h3 (w639332 _ h)
  have hyo := hA y hy
  exact ih _ (by omega) y hy rfl

theorem w857714 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {a : F⸨X⸩} (ha : a ∈ A) :
    a.map (algebraMap F E) ∈ v973109 A E :=
  Algebra.subset_adjoin ⟨a, ha, rfl⟩

theorem w723828 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} {f : E⸨X⸩}
    (hf : f ∈ v973109 A E) :
    f ∈ Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩)) := by
  set S := Submodule.span E ((fun a : F⸨X⸩ => a.map (algebraMap F E)) '' (A : Set F⸨X⸩))
  have hgen : ∀ a ∈ A, a.map (algebraMap F E) ∈ S := fun a ha => Submodule.subset_span ⟨a, ha, rfl⟩
  have hmul : ∀ x ∈ S, ∀ a ∈ A, x * a.map (algebraMap F E) ∈ S := by
    intro x hx a ha
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      show b.map (algebraMap F E) * a.map (algebraMap F E) ∈ S
      rw [← v907323, ← v907323, ← map_mul]
      exact hgen _ (A.mul_mem hb ha)
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul c y _ hy =>
      rw [w075639, mul_assoc, ← w075639]
      exact Submodule.smul_mem _ c hy
  have w839396 : ∀ y ∈ S, ∀ x ∈ S, x * y ∈ S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact fun x hx => hmul x hx a ha
    | zero => intro x _; rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => intro x hx; rw [mul_add]; exact add_mem (hy x hx) (hz x hx)
    | smul c y _ hy =>
      intro x hx
      rw [w075639, mul_left_comm, ← w075639]
      exact Submodule.smul_mem _ c (hy x hx)
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact hgen a ha
  | algebraMap c =>
    rw [v201466, Algebra.algebraMap_self, RingHom.id_apply]
    refine Submodule.smul_mem _ c ?_
    have := hgen 1 A.one_mem
    rwa [← v907323, map_one] at this
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact w839396 y hy x hx

theorem w859043 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩}
    (hA : ∀ f ∈ A, f.order ≤ 0) {f : E⸨X⸩} (hf : f ∈ v973109 A E) :
    f ∈ Submodule.span E ((fun k => (w538198 A k).map (algebraMap F E)) '' {k | w058573 A k}) := by
  refine Submodule.span_le.2 (fun y hy => ?_) (w723828 E hf)
  obtain ⟨a, ha, rfl⟩ := hy
  have := w563119 (algebraMap F E) (w913451 hA ha)
  rwa [Set.image_image] at this

theorem w914300 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    {f : E⸨X⸩} (hf : f ∈ v973109 A E) (w029106 : f ≠ 0) : ∃ a ∈ A, a ≠ 0 ∧ a.order = f.order := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (w859043 E hA hf)
  have w713276 : l ≠ 0 := by rintro rfl; exact w029106 (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 w713276
  have hb : ∀ k ∈ l.support, (w538198 A k).map (algebraMap F E) ≠ 0 ∧
      ((w538198 A k).map (algebraMap F E)).order = -k := fun k hk =>
    w776819 (w855623 E (w891697 (hl hk)))
  have h := (w674701 _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1
  have hm := w776819 (w891697 (hl (l.support.max'_mem hs)))
  exact ⟨_, w222754 A _, hm.1, hm.2.trans h.symm⟩

theorem w131125 (E : Type) [Field E] [Algebra F E] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ∃ (P : Set ℕ) (e : ℕ → F⸨X⸩), (∀ k ∈ P, e k ∈ A ∧ w371391 k (e k)) ∧
      ∀ f ∈ v973109 A E, f ∈ Submodule.span E ((fun k => (e k).map (algebraMap F E)) '' P) :=
  ⟨{k | w058573 A k}, w538198 A, fun k hk => ⟨w222754 A k, w891697 hk⟩,
    fun _ hf => w859043 E hA hf⟩

def v005097 (L : Type) [Field L] [Algebra F L] : F⸨X⸩ →ₐ[F] L⸨X⸩ :=
  { v938832 (algebraMap F L) with
    commutes' := fun c => by
      change (algebraMap F F⸨X⸩ c).map (algebraMap F L) = _
      rw [v201466, v201466, v916809, Algebra.algebraMap_self,
        RingHom.id_apply, ← v907323, map_one] }

theorem w389463 (E L : Type) [Field E] [Field L] [Algebra F E] [Algebra F L] [Algebra E L]
    [IsScalarTower F E L] :
    @IsScalarTower F E L⸨X⸩ Algebra.toSMul (Algebra.toSMul (R := E)) (Algebra.toSMul (R := F)) :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := E) (A := L⸨X⸩) fun c : F => by
    rw [v201466 (L := L) c, v201466 (L := L) (algebraMap F E c),
      ← IsScalarTower.algebraMap_apply]

def w318188 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : E ⊗[F] A →ₐ[E] E⸨X⸩ :=
  haveI := w389463 (F := F) E E
  Algebra.TensorProduct.lift (Algebra.ofId E E⸨X⸩) ((v005097 E).comp A.val) fun _ _ => Commute.all _ _

theorem w753879 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] (c : E) (a : A) :
    w318188 A E (c ⊗ₜ a) = c • a.1.map (algebraMap F E) := by
  have := w389463 (F := F) E E
  rw [w318188, Algebra.TensorProduct.lift_tmul]
  change algebraMap E E⸨X⸩ c * (a.1.map (algebraMap F E)) = _
  rw [w317732, Algebra.algebraMap_self, RingHom.id_apply]

theorem w572091 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] :
    (w318188 A E).range = v973109 A E := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · rintro _ ⟨x, rfl⟩
    change w318188 A E x ∈ v973109 A E
    induction x with
    | tmul c a =>
      rw [w753879, w075639]
      exact mul_mem (Subalgebra.algebraMap_mem _ c) (w857714 E a.2)
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨1 ⊗ₜ ⟨a, ha⟩, by change w318188 A E _ = _; rw [w753879, one_smul]⟩

theorem w592176 {A : Subalgebra F F⸨X⸩} (c : F) (a : A) : ((c • a : A) : F⸨X⸩) = c • (a : F⸨X⸩) := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, w317732, Algebra.algebraMap_self, RingHom.id_apply]

def w989452 (A : Subalgebra F F⸨X⸩) : {k // w058573 A k} → A :=
  fun k => ⟨w538198 A k, w222754 A k⟩

theorem w684818 (A : Subalgebra F F⸨X⸩) : LinearIndependent F (w989452 A) := by
  have hli : LinearIndepOn F (w538198 A) {k | w058573 A k} :=
    w620888 _ _ fun k hk => w776819 (w891697 hk)
  intro l l' h
  apply hli
  have w107972 : ∀ m : {k // w058573 A k} →₀ F, ((Finsupp.linearCombination F (w989452 A) m : A) : F⸨X⸩) =
      Finsupp.linearCombination F (fun k : {k // w058573 A k} => w538198 A k) m := by
    intro m
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
      AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w592176]
    rfl
  exact (w107972 l).symm.trans ((congrArg Subtype.val h).trans (w107972 l'))

theorem w875746 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) :
    ⊤ ≤ Submodule.span F (Set.range (w989452 A)) := by
  rintro ⟨x, hx⟩ -
  have key : ∀ y ∈ Submodule.span F (w538198 A '' {k | w058573 A k}),
      ∃ hy : y ∈ A, (⟨y, hy⟩ : A) ∈ Submodule.span F (Set.range (w989452 A)) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := hz
      exact ⟨w222754 A k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩
    | zero => exact ⟨zero_mem _, zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨w922698, hz2⟩ := hz
      exact ⟨add_mem hy1 w922698, add_mem hy2 hz2⟩
    | smul c y _ hy =>
      obtain ⟨hy1, hy2⟩ := hy
      refine ⟨w136011 c hy1, ?_⟩
      have h := Submodule.smul_mem _ c hy2
      convert h using 1
      exact Subtype.ext (w592176 c ⟨y, hy1⟩).symm
  exact (key x (w913451 hA hx)).2

theorem w020686 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) (E : Type) [Field E]
    [Algebra F E] : Function.Injective (w318188 A E) := by
  set w427540 := Module.Basis.mk (w684818 A) (w875746 hA)
  set w809348 := Algebra.TensorProduct.basis E w427540
  set w : {k // w058573 A k} → E⸨X⸩ := fun k => (w538198 A k).map (algebraMap F E)
  have hli : LinearIndependent E w :=
    w620888 (fun k => (w538198 A k).map (algebraMap F E)) {k | w058573 A k}
      fun k hk => w776819 (w855623 E (w891697 hk))
  have hφ : ∀ x, w318188 A E x = Finsupp.linearCombination E w (w809348.repr x) := by
    intro x
    conv_lhs => rw [← w809348.linearCombination_repr x]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_apply, Module.Basis.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      w753879]
    rfl
  intro x y h
  apply w809348.repr.injective
  apply hli
  rw [← hφ, ← hφ, h]

theorem w637003 {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E L : Type} [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E L] [IsScalarTower F E L] (ι : A →ₐ[F] L⸨X⸩) :
    ∃ ι' : v973109 A E →ₐ[E] L⸨X⸩, ∀ a : A, ι' ⟨a.1.map (algebraMap F E), w857714 E a.2⟩ = ι a := by
  have := w389463 (F := F) E L
  set ψ : E ⊗[F] A →ₐ[E] L⸨X⸩ := Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (w318188 A E) (w020686 hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (w572091 A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (w572091 A E).symm ⟨a.1.map (algebraMap F E), w857714 E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = w318188 A E (1 ⊗ₜ a)
    rw [w753879, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (w572091 A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E L⸨X⸩) ι (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = ι a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end w439130.w705092.w738162.v884413
