module

public import P.M28268
public import P.M22305
public import P.M70893
public import P.M27058

@[expose] public section

open scoped BigOperators
open Filter
noncomputable section
namespace w920300.w296662.w565755
open w357961.w080701 (w666990 w369767 w131897 w234091 v663444 w617383)

namespace w056589

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def w307392 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem w786098 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    w307392 a f x = x + ∑ k, f k x • a k := by
  simp [w307392]

theorem w833069 {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)} (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : w307392 a f (w307392 b f x) = w307392 (a + b) f x := by
  simp only [w786098, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem w971744 (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : w307392 0 f x = x := by
  simp [w786098]

def w381272 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (w307392 a f) (w307392 (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, w833069 (fun j k => by simp [h]), add_neg_cancel, w971744]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, w833069 h, neg_add_cancel, w971744]; rfl)

def w839806 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : w666990 R :=
  ⟨w381272 a f h, hf.mono fun n hn => by simp [w381272, w786098, hn]⟩

theorem w025404 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (w839806 a f h hf).1 x = x + ∑ k, f k x • a k :=
  w786098 a f x

theorem w315949 (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (w839806 a f h hf).1 x 0 = x 0 := by
  rw [w025404]
  simp [ha]

theorem w945056 [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (w961853 : ∀ k, v k 0 = 0)
    (w774950 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (w363611 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : w666990 R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [w363611]
  let E₁ := w839806 v f h1 hf1
  let E₂ := w839806 (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, w315949 _ _ _ _ (fun k => by simp [hc0 k]),
      w315949 _ _ _ _ w961853]
  · rw [hmul, w025404, w025404]
    simp [f, w774950, hc0]
  · rw [hmul, w025404, w025404]
    simp [f, Finsupp.single_apply, hc.eq_iff, w363611, hd]

theorem w518439 {Γ : Type} [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) (c : Γ) : ∃ ω, E ω = c := by
  by_contra w713276
  push Not at w713276
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => w713276 ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [w357961.w080701.v780494, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem w262188 (A : Type) [Fintype A] (k : A) : 0 < w585325 A k ∧ w585325 A k ≤ Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem w945610 {p m : ℕ} (x : w617383 p m) : x ∈ w357961.w560388.hyp (1 : w234091 p m) 0 ↔ x 0 = 0 := by
  have : w357961.w560388.hyp (1 : w234091 p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl w308160 => hl (w308160 ▸ h0)⟩

end w056589

theorem w492899 : w056589 := by
  intro p _ m A A' _ _ _ _ Z L _ w189426
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := w056589.w518439 w189426 (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => w585325 A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (w585325 A).injective (by simpa [c] using h)
  have hA := w056589.w262188 A
  have hA' := w056589.w262188 A'
  have w970366 : ∀ j k, w585325 A j ≠ c k := fun j k => by obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have w179122 : ∀ β k, w585325 A' β ≠ c k := fun β k => by obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, w634621, hS⟩ := w056589.w945056 (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (w585325 A k) 1) (fun j => Finsupp.lapply (w585325 A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [w970366 j k]) (fun j k => by simp [Ne.symm (w970366 j k)])
    (fun j k => by simp [Finsupp.single_apply, (w585325 A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (w585325 A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (w585325 A' β)
  have w573381 : ∀ k l, (∀ β, w585325 A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (w585325 A' β) := fun j x => by simp [ψ]
  have w865778 : ∀ k β, v k (w585325 A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (w585325 A').injective.eq_iff]
  have w317664 : ∀ β, w585325 A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, w404670, w706548, hT⟩ := w056589.w945056 v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => w573381 k 0 w317664)
    (fun j => by simp [hψ, w317664])
    (fun j k => w573381 j _ fun β => w179122 β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (w179122 β k)])
    (fun j k => by
      rw [hψ]
      simp only [w865778, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ w585325 A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have w691372 : ∀ k, S.1.symm (Finsupp.single (w585325 A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have w943294 : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, w404670, w943294]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 w634621.symm, w706548]
  · ext x
    simp only [w357961.w560388.v481252, Submodule.mem_map, w056589.w945610]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [w691372, hT]

end w920300.w296662.w565755
