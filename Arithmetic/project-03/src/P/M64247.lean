module

public import P.M13905

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w151658
open v747052.Sub w322504 w042289
variable {K : Type} [Field K] {M : w322504.{0} K}

theorem w899873 (p : K × K) (α β : K) (e : ℕ) :
    w781849 p (e + 1) * w271316 α β e = (α * p.1 + β * p.2) • w781849 p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [w267981, w781849, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem w386714 (c : K) (p : K × K) (e : ℕ) : w781849 (c • p) e = c ^ (e - 1) • w781849 p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [w781849, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem w974448 {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : v663963 (w271316 α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := w915827
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact v751309 hs

theorem w197641 {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem w607057 {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    w553964 A = w553964 (M := M) (A.map (w781849 p (e + 1))) + w553964 (M := M) (A.v663963 (w271316 p.2 (-p.1) e)) :=
  w125694 (w974448 (w197641 hp) e) (w599708 hp e) A

theorem w086694 {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.v663963 (w271316 α β e)).map (w781849 p e) ≤ A.map (w781849 p (e + 1)) := by
  rw [← w583701 h.isUnit, ← w899873, ← v747052.Sub.v708928]
  exact v146988 _ (v142627 _ A)

theorem w259485 {a : w889322 M} (h : a.v813164) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (w781849 p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (v146988 _ (w122697.1 (h α β e))).trans (w086694 hl _)

theorem w927461 {s s' : OnePoint K} (h : s' ≠ s) : (v749107 s).2 * (v749107 s').1 + -(v749107 s).1 * (v749107 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [v749107]
  · simp [v749107]
  · simpa [v749107, add_neg_eq_zero] using h

theorem w207981 {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (v749107 s).1 + β * (v749107 s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := w828406 (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (v749107 s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(v749107 s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (w927461 hs)

theorem w250793.w416006 {q : K[X]} {m : ℕ} (h : w250793 q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.v663963 (w165934 q e (e + m))).map (w781849 (v749107 s) e) ≤ A.map (w781849 (v749107 s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show w165934 (1 : K[X]) e (e + 0) = 1 from w672041 e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, w207981 h₀] with s hs hl A
    rw [← w250377 _ (e' := e + m) (by have := hq.v951357; omega), ← v915491]
    refine (hs _).trans ?_
    have := w086694 hl (e := e + m) A
    rwa [w132857] at this

theorem w148432 (T : Finset (OnePoint K)) : ∃ q, w250793 q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), w553964 A ≤ ∑ s ∈ T, w553964 (M := M) (A.map (w781849 (v749107 s) e')) +
      w553964 (M := M) (A.v663963 (w165934 q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [w672041]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (w197641 (w420380 s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := w607057 (w420380 s) (e := e + T.card) A
    have h₂ := ih e _ rfl (v663963 (w271316 (v749107 s).2 (-(v749107 s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      w168669 (w086694 (w927461 (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [v915491, w132857, w250377 _ (by have := hq.v951357; omega), ← w132857] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem w207618 (A : M.Sub (Fin 0)) : w553964 A = 0 := by rw [w791961 A ⊥, w629957]

theorem w424093 (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    w553964 A ≤ ∑ s ∈ T, w553964 (M := M) (A.map (w781849 (v749107 s) T.card)) := by
  obtain ⟨q, -, h⟩ := w148432 (M := M) T
  simpa only [w207618, add_zero] using h 0 _ (zero_add _).symm A

theorem w386397 [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, w553964 (M := M) (A.map (w781849 (v749107 s) e)) ≤ ρ) : w553964 A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (w424093 T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem w356860 [Infinite K] {a : w889322 M} (h : a.v813164) {ρ : ℝ}
    (w000881 : ∀ s e, w553964 (M := M) ((a e).map (w781849 (v749107 s) e)) ≤ ρ) (e : ℕ) : w553964 (a.w002886 e) ≤ e * ρ := by
  rw [w540107]
  refine w566828 (w797653 h e) fun x => w386397 ?_
  filter_upwards [x.2.w416006 (M := M) e] with s hs
  exact (w168669 (hs _)).trans (w000881 s _)

theorem v750492 {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem w709724 {a : w889322 M} (h : a.v813164) {ρ C : ℝ}
    (w000881 : ∀ s e, w553964 (M := M) ((a e).map (w781849 (v749107 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ w553964 (a e)) :
    Tendsto (fun s => w553964 (M := M) (⨆ e, (a e).map (w781849 (v749107 s) e))) cofinite (𝓝 ρ) := by
  have := v750492 (f := fun s => ρ - w553964 (M := M) (⨆ e, (a e).map (w781849 (v749107 s) e))) (c := C)
    (fun s => sub_nonneg.2 (w566828 (w259485 h (w420380 s)).directed_le (w000881 s))) fun T => by
      have h₁ := (hlg _).trans (w424093 T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        w168669 (le_iSup (α := M.Sub Unit) (fun e => (a e).map (w781849 (v749107 s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end w151658
end w904492
end w357961
