import P.M38878
import P.M71588
import P.M05968

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial w949381 w949381.w576900

namespace w183993
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w837436 {L : Type} (v : v973332 fun _ : L => m + 1) : w269440 p v * (p : ℝ) ^ m =
    (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w269440]
  field_simp
  ring

theorem w383424 (a : v174850 fun _ : w056039 ι φ s => m + 1) :
    v957260 p (w183838 (m + 1) k τ) a * (p : ℝ) ^ m = w544844 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260, w544844]
  | add a b ha hb => rw [w763942, add_mul, ha, hb, w544844, w544844, w544844, map_add, Nat.cast_add]
  | single v c =>
    have e : w183838 (m + 1) k τ v.1.1 = w562748 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [w183838, w562748]
    rw [w270500.w221478, w544844, Finsupp.weight_single, mul_assoc, mul_assoc, w837436, e,
        smul_eq_mul]
    push_cast
    rfl

theorem w321457 {N : ℕ} {F : v129527 K fun _ : w056039 ι φ s => m + 1} :
    F ∈ w713174 p K (m + 1) k τ N ↔ F ∈ w271546 p _ K (w183838 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show w544844 p (m + 1) k τ a ≤ N ↔ v957260 p _ a ≤ _
  rw [le_div_iff₀ hp, w383424, Nat.cast_le]

theorem w104432 {N : ℕ} {T : v129527 K fun _ : w056039 ι φ s => m + 1} (h : T ∈ w067364 p K (m + 1) k τ N) :
    w754557 K (m + 1) m.succ_pos T ∈ w713174 p K (m + 1) k τ N := by
  classical
  have key := (w548559.w178168 K fun v : v973332 (fun _ : w056039 ι φ s => m + 1) =>
      ((w562748 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).v912193 (w548559.w789809 _)
    (fun v => ((w562748 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => w754557 K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [w754557, aeval_X]
      split_ifs
      · exact w548559.w957124 _ (Int.natCast_nonneg _) (w548559.w560912.one _)
      · exact w548559.w901833 _ v)
    fun a ha => by rw [w548559.w891024]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => w754557 K (m + 1) m.succ_pos (X v)) T = w754557 K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := w548559.w731466.1 (e ▸ key) a ha
  rw [w548559.w891024] at this
  exact Int.ofNat_le.1 this

variable [Fintype κ] [DecidableEq κ]

def v258391 (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr

theorem w260989 {x : ℝ} {B : v129527 K fun _ : κ => m + 1} (h : B ∈ w360719 p _ K 1 1 ⊓ w271546 p _ K 1 x) :
    ev K _ (fun i => w317477 p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * w317477 p (fun _ : κ ⊕ κ => m + 1) K
        (.inr i)) B ∈
      w360719 p _ K (w502878 (v258391 κ)) 1 ⊓ w271546 p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨w576900.v797687 _ fun a ha => ?_, w270500.w435199 (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, w548559.w265716 (w039200 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (v258391 κ)
        (0 : w300491 p _ K))
        (if y ∈ v258391 κ then -1 else 0) m (w317477 p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := w651624 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (v258391 κ)
          (0 : w300491 p _ K) y
        (Nat.lt_succ_self m)
      simpa [w300491.map] using this
    have h1 := w270500.w368468 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).v712382 (by simp [v258391])) a
    rw [w540329, AlgHom.id_apply] at h1
    exact w910113.2 fun b hb => (w910113.1 h.1 a ha).trans (w910113.1 h1 b hb)
  · exact ((w278581 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (w278581 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).v712382
          (by simp)

theorem w188078 {b : w300491 p κ (v129527 K fun _ : w056039 ι φ s => m + 1)}
    {r : w300491 p (w844196 κ φ s) (v129527 K fun _ : w056039 ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ w713174 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : v174850 (fun _ : w056039 ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = w568198 ∧
          0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ w067364 p K (m + 1) k τ (e i * p ^ j))
    (a : v174850 fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : v129527 K fun _ : w056039 ι φ s => m + 1) (a' : v174850 fun _ : w844196 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (w754557 K (m + 1) m.succ_pos).toRingHom
          (r (.inl i))) (monomial a 1) =
        w754557 K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ w067364 p K (m + 1) k τ N ∧ v957260 p 1 a' = v957260 p (w502878 (v258391 κ)) a ∧
      (N : ℝ) ≤ c * v957260 p 1 a * (p : ℝ) ^ m ∧
      β ∈ w271546 p _ K (w183838 (m + 1) k τ) (m * v957260 p 1 a) ∧ β ∈ w271546 p _ K 1 (m * v957260 p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : w056039 ι φ s → ℝ) {x : ℝ}, 0 ≤ x →
      (1 : v129527 K fun _ : w056039 ι φ s => m + 1) ∈ w271546 p _ K ω x :=
    fun ω x hx => w288042 hx (by simpa using w539713 (Q := 0) (γ := x) (p := p) (ω := ω)
                                    (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : w844196 κ φ s => m + 1) r (monomial 0 1) ∈ w067364 p K (m + 1) k τ 0 :=
      fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v =>
      (Finsupp.single v 1 : v174850 fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [v957260], by simp [v957260], one _ (by simp [v957260]),
              one _ (by simp [v957260])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, w694113, w033666, w574061, w727708⟩ := hx
    obtain ⟨N', β', a'', f1, f2, w207706, w816711, w337210, w182488⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) =
        monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, w573381, rfl⟩ := w367133 hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 w573381))
    · rw [w763942, w763942, w694113, w207706]
    · rw [w763942, Nat.cast_add]
      linarith
    · rw [w763942, mul_add]
      exact w294710 w574061 w337210
    · rw [w763942, mul_add]
      exact w294710 w727708 w182488
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := w837436 (p := p) v
    have h0 := (w267481 (p := p) v).le
    simp only [w270500.w221478 v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : v129527 K fun _ : κ ⊕ κ => m + 1) = X v from rfl, w695311]
    generalize w573381 : w269440 p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := w321457.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [v957260, w502878, v258391],
        by rw [Nat.cast_zero]; positivity, h1,
        w606670.2 fun z hz => le_trans (le_of_eq ?_) (w606670.1 h1 z hz)⟩
      simp only [v957260, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : v973332 fun _ : w844196 κ φ s => m + 1, w.1 = (.inl i, j) :=
          ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have w784294 : ev K (fun _ : w844196 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) =
          (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : v129527 K fun _ : w844196 κ φ s => m + 1) = X w from rfl,
            w695311, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [w784294, mul_one]; rfl, w784294 ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [w270500.w221478, ← w573381]
        simp [w502878, v258391, w269440, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end w183993
open w183993

end w439130.E.w735106

end

end

noncomputable section
namespace w439130.E.w735106
open w357961 w357961.w560388.w846893 MvPolynomial w548559

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (n k : ℕ) (τ : ι → ℝ)

def w675610 (N : ℤ) : Set (v174850 (fun _ : w056039 ι φ s => n)) :=
  {a | (w544844 p n k τ a : ℤ) ≤ N ∧ ∀ v, a v ≠ 0 → v.1.1 = w568198 ∧ 0 < v.1.2}

def w305267 : w560912 (v129527 K (fun _ : w056039 ι φ s => n)) where
  F N := (restrictSupport K (w675610 (ι := ι) (φ := φ) (s := s) p n k τ N)).toAddSubgroup
  one := by
    classical
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
    intro a ha
    have h0 : a = 0 := by
      by_contra h
      exact (mem_support_iff.1 ha) (by rw [coeff_one, if_neg (Ne.symm h)])
    subst h0
    refine ⟨by simp [w544844], fun v w573381 => absurd rfl w573381⟩
  mul := by
    intro x y a b ha hb
    rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff] at ha hb ⊢
    intro c hc
    obtain ⟨d, hd, e, he, rfl⟩ := w367133 hc
    obtain ⟨w110546, w469865⟩ := ha hd
    obtain ⟨he1, w441559⟩ := hb he
    refine ⟨?_, fun v w573381 => ?_⟩
    · have : w544844 p n k τ (d + e) = w544844 p n k τ d + w544844 p n k τ e := by
        unfold w544844; exact map_add _ d e
      rw [this]; push_cast; exact add_le_add w110546 he1
    · rw [Finsupp.add_apply] at w573381
      by_cases h : d v = 0
      · exact w441559 v (by rw [h, zero_add] at w573381; exact w573381)
      · exact w469865 v h

variable {p K n k τ}

theorem w104247 {N : ℤ} {x : v129527 K (fun _ : w056039 ι φ s => n)} :
    x ∈ (w305267 p K n k τ).F N ↔ ∀ a ∈ x.support,
        a ∈ w675610 (ι := ι) (φ := φ) (s := s) p n k τ N := by
  show x ∈ (restrictSupport K _).toAddSubgroup ↔ _
  rw [Submodule.mem_toAddSubgroup, mem_restrictSupport_iff]
  exact ⟨fun h a ha => h ha, fun h a ha => h a ha⟩

theorem w705405 : Monotone (w305267 (ι := ι) (φ := φ) (s := s) p K n k τ).F := by
  intro x y hxy z hz
  rw [w104247] at hz ⊢
  intro a ha
  exact ⟨(hz a ha).1.trans hxy, (hz a ha).2⟩

theorem w947774 (m : ℕ) (c : ℤ) :
    w265716 (w305267 (ι := ι) (φ := φ) (s := s) p K n k τ) 0 m
            (c : WittVector p (v129527 K (fun _ : w056039 ι φ s => n))) := by
  have e : (c : WittVector p (v129527 K (fun _ : w056039 ι φ s => n))) = w220534 p ℤ _ (c : WittVector p ℤ) := by
    rw [w548559.w220534, map_intCast]
  classical
  rw [e]
  refine w265716.w220534 (fun d => ?_) _
  rw [w104247]
  intro a ha
  have hC : algebraMap ℤ (v129527 K (fun _ : w056039 ι φ s => n)) d = C (d : K) := by
    rw [eq_intCast, ← map_intCast (C : K →+* v129527 K (fun _ : w056039 ι φ s => n)) d]
  rw [hC] at ha
  have h0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [coeff_C, if_neg (Ne.symm h)])
  subst h0
  exact ⟨by simp [w544844], fun v w573381 => absurd rfl w573381⟩

theorem w326002 (m : ℕ) : w265716 (w305267 (ι := ι) (φ := φ) (s := s) p K n k τ) 1 m
    (w714695 p K n) := by
  classical
  intro j _
  rw [w714695, WittVector.coeff_mk]
  split_ifs with h
  · rw [w104247]
    intro a ha
    have ha' : Finsupp.single (⟨(w568198, j), h.2⟩ : v973332 (fun _ : w056039 ι φ s => n)) 1 = a := by
      by_contra w713276
      exact (mem_support_iff.1 ha) (by erw [coeff_X', if_neg w713276])
    subst ha'
    refine ⟨?_, fun v w573381 => ?_⟩
    · unfold w544844
      erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
      simp [w562748, w568198]
    · erw [Finsupp.single_apply] at w573381
      split_ifs at w573381 with hv'
      · subst hv'; exact ⟨rfl, h.1⟩
      · exact absurd rfl w573381
  · exact zero_mem _

theorem w857594 (m w219224 : ℕ) :
    w265716 (w305267 (ι := ι) (φ := φ) (s := s) p K n k τ) ((n - 1 : ℕ) : ℤ) m (w892533 p K n w219224) := by
  unfold w892533
  refine w265716.v078602 fun i hi => ?_
  have hi' : (i : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by
    have := Finset.mem_range.1 hi; omega
  have w462571 := ((w326002 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) m).pow i).mono
    w705405 (δ := ((n - 1 : ℕ) : ℤ)) (by simpa using hi')
  exact ((w947774 m _).mul w462571).v712382 (zero_add _)

end

theorem w080436 : w161995 := by
  intro ι φ _ _ n s k τ p _ K _ w219224 j hj
  have h := w857594 (ι := ι) (φ := φ) (s := s) (p := p) (K := K) (n := n) (k := k)
      (τ := τ) j w219224 j le_rfl
  rw [w104247] at h
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · unfold w713174
    rw [mem_restrictSupport_iff]
    intro a ha
    have h1 := (h a ha).1
    show w544844 p n k τ a ≤ (n - 1) * p ^ j
    exact_mod_cast h1
  · rw [mem_restrictSupport_iff]
    intro a ha
    exact (h a ha).2

end w439130.E.w735106

end

noncomputable section
namespace w439130.E.w735106
open MvPolynomial

section
variable (p : ℕ) [Fact p.Prime]

def w049290 (b : Fin 2) : Fin 2 × ℕ → ℕ := fun x => if x.1 = b then p ^ x.2 else 0

theorem w007853 {σ : Type} (w : σ → ℕ) (f : MvPolynomial σ ℤ) (e i n : ℕ)
    (hi : i ≤ n)
    (hf : IsWeightedHomogeneous w f (e * p ^ i)) :
    IsWeightedHomogeneous w (C ((p : ℤ) ^ i) * f ^ p ^ (n - i)) (e * p ^ n) := by
  have h := (isWeightedHomogeneous_C w ((p : ℤ) ^ i)).mul (hf.pow (p ^ (n - i)))
  convert h using 1
  rw [smul_eq_mul, zero_add, ← mul_assoc, mul_comm (p ^ (n - i)) e, mul_assoc, ← pow_add,
      Nat.sub_add_cancel hi]

theorem w908633 {σ : Type} (w : σ → ℕ) (f : ℕ → MvPolynomial σ ℤ) (e n : ℕ)
    (hf : ∀ i ≤ n, IsWeightedHomogeneous w (f i) (e * p ^ i)) :
    IsWeightedHomogeneous w (∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * f i ^ p ^ (n - i))
        (e * p ^ n) := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact w007853 p w (f i) e i n hi' (hf i hi')

theorem w601389 (b c : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (w049290 p b) (rename (Prod.mk c) (wittPolynomial p ℤ n))
      ((if c = b then 1 else 0) * p ^ n) := by
  have h := w908633 p (w049290 p b) (fun i => X (c, i))
      (if c = b then 1 else 0) n
    (fun i _ => by
      convert isWeightedHomogeneous_X ℤ (w049290 p b) (c, i) using 1
      simp only [w049290]
      split_ifs <;> simp)
  convert h using 1
  simp [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, map_mul, map_pow]

theorem w362952 (b : Fin 2) (n : ℕ) :
    IsWeightedHomogeneous (w049290 p b) (WittVector.wittMul p n) (p ^ n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have w031074 : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
          (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) :=
    wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) n
  have hL : bind₁ (WittVector.wittMul p) (wittPolynomial p ℤ n) =
      ∑ i ∈ Finset.range (n + 1), C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, bind₁_C_right, map_pow (bind₁ _), bind₁_X_right]
  have hR : bind₁ (fun c => rename (Prod.mk c) (wittPolynomial p ℤ n))
      (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
      rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) := by
    rw [map_mul, bind₁_X_right, bind₁_X_right]
  rw [hL, hR, Finset.sum_range_succ, Nat.sub_self, pow_zero, pow_one] at w031074
  have hA := w601389 p b 0 n
  have hB := w601389 p b 1 n
  have hAB : IsWeightedHomogeneous (w049290 p b)
      (rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n))
          (p ^ n) := by
    convert hA.mul hB using 1
    fin_cases b <;> simp
  have hS : IsWeightedHomogeneous (w049290 p b)
      (∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i)) (p ^ n) := by
    apply IsWeightedHomogeneous.sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have := w007853 p (w049290 p b) (WittVector.wittMul p i) 1 i n hi'.le
      (by rw [one_mul]; exact ih i hi')
    rwa [one_mul] at this
  have hT : IsWeightedHomogeneous (w049290 p b) (C ((p : ℤ) ^ n) * WittVector.wittMul p n)
      (p ^ n) := by
    have heq : C ((p : ℤ) ^ n) * WittVector.wittMul p n =
        rename (Prod.mk 0) (wittPolynomial p ℤ n) * rename (Prod.mk 1) (wittPolynomial p ℤ n) -
          ∑ i ∈ Finset.range n, C ((p : ℤ) ^ i) * WittVector.wittMul p i ^ p ^ (n - i) := by
      rw [← w031074]
      abel
    rw [heq, ← mem_weightedHomogeneousSubmodule] at *
    exact Submodule.sub_mem _ hAB hS
  intro m hm
  apply hT
  rw [coeff_C_mul]
  exact mul_ne_zero (pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hm

end

theorem w750347 : w482709 := by
  intro p _ j a ha b
  have hsupp : ∀ x, a x ≠ 0 → x.2 < j + 1 := by
    intro x hx
    have w573381 : x ∈ (WittVector.wittMul p j).vars :=
      (mem_vars x).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hx⟩
    have := wittStructureInt_vars p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) j w573381
    exact Finset.mem_range.mp (Finset.mem_product.mp this).2
  refine ⟨?_, fun i hi => ?_⟩
  · have hw := w362952 p b j (mem_support_iff.mp ha)
    have hsub : a.support ⊆ Finset.univ ×ˢ Finset.range (j + 1) := fun x hx =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_range.mpr (hsupp x (Finsupp.mem_support_iff.mp hx))⟩
    rw [← hw, Finsupp.weight_apply,
      Finsupp.sum_of_support_subset a hsub (fun x c => c • w049290 p b x)
          (fun _ _ => zero_smul _ _),
      Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    fin_cases b <;> simp [w049290, Fin.sum_univ_two]
  · by_contra h
    have := hsupp (b, i) h
    omega

end w439130.E.w735106

end
