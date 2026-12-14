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

private theorem w306935 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {s : Matrix μ κ K} {t : Matrix κ ι K}
    {u : Matrix μ ι K} {c : K} (hc : c ≠ 0) (h : s * t = c • u) (B : M.Sub ι) : B.map u ≤ (B.map t).map s := by
  rintro _ ⟨x, hx, rfl⟩
  rw [v747052.Sub.v708928, h]
  have : v089970 M.W u x = c⁻¹ • v089970 M.W (c • u) x := by rw [w744018, smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact this ▸ Submodule.smul_mem _ _ ⟨x, hx, rfl⟩

theorem w899873 (p : K × K) (α β : K) (e : ℕ) :
    w781849 p (e + 1) * w271316 α β e = (α * p.1 + β * p.2) • w781849 p e := by
  ext _ ⟨j, hj⟩
  obtain ⟨k, rfl⟩ : ∃ k, e = j + 1 + k := ⟨e - j - 1, by omega⟩
  simp only [w267981, w781849, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, smul_eq_mul]
  rw [show j + 1 + k + 1 - 1 - (j + 1) = k by omega, show j + 1 + k + 1 - 1 - j = k + 1 by omega,
    show j + 1 + k - 1 - j = k by omega]
  ring

theorem w386714 (c : K) (p : K × K) (e : ℕ) : w781849 (c • p) e = c ^ (e - 1) • w781849 p e := by
  ext _ ⟨i, hi⟩
  simp only [w781849, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [← pow_sub_mul_pow c (show i ≤ e - 1 by omega)]
  ring

theorem w974448 {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : v663963 (w271316 α β e) (⊥ : M.Sub _) = ⊥ := by
  refine w132857 α β e ▸ w011500 (fun hq => h ?_) e 1 (w949625 α β)
  exact Prod.ext (by simpa using congrArg (coeff · 1) hq) (by simpa using congrArg (coeff · 0) hq)

theorem w197641 {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := by
  simpa [Prod.ext_iff, and_comm] using hp

theorem w607057 {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    w553964 A = w553964 (M := M) (A.map (w781849 p (e + 1))) + w553964 (M := M) (A.v663963 (w271316 p.2 (-p.1) e)) := by
  have hL := w361357 (w271316 p.2 (-p.1) e) (A.v663963 (w271316 p.2 (-p.1) e))
  rw [w974448 (w197641 hp), inf_bot_eq, w629957, add_zero, v747052.Sub.v116500, inf_comm,
    ← w599708 hp] at hL
  rw [hL]
  exact w361357 _ A

theorem w086694 {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.v663963 (w271316 α β e)).map (w781849 p e) ≤ A.map (w781849 p (e + 1)) :=
  (w306935 h (w899873 p α β e) _).trans (v146988 _ ((v747052.Sub.v144200 _).l_u_le A))

theorem w259485 {a : w889322 M} (h : a.v813164) {p : K × K} (hp : p ≠ 0) : Monotone fun e => (a e).map (w781849 p e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  obtain ⟨α, β, hαβ⟩ : ∃ α β : K, α * p.1 + β * p.2 ≠ 0 := by
    by_contra! H
    exact hp (Prod.ext (by simpa using H 1 0) (by simpa using H 0 1))
  exact (w306935 hαβ (w899873 p α β e) _).trans (v146988 _ (h α β e))

theorem w927461 {s s' : OnePoint K} (h : s' ≠ s) : (v749107 s).2 * (v749107 s').1 + -(v749107 s).1 * (v749107 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec <;> simp_all [v749107, ← sub_eq_add_neg, sub_eq_zero]

theorem w207981 {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (v749107 s).1 + β * (v749107 s).2 ≠ 0 := by
  refine eventually_cofinite.2 (Set.Subsingleton.finite fun s hs s' hs' => by_contra fun w713276 => h ?_)
  simp only [Set.mem_ofPred_eq, not_not] at hs hs'
  have hD := w927461 w713276
  refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hD) ((mul_eq_zero.1 ?_).resolve_right hD)
  · linear_combination (v749107 s').2 * hs - (v749107 s).2 * hs'
  · linear_combination (v749107 s).1 * hs' - (v749107 s').1 * hs

private theorem w427525 {α β : K} {q : K[X]} {m : ℕ} (hq : w250793 q m) {e : ℕ} :
    w165934 ((C α * X + C β) * q) e (e + (m + 1)) = w271316 α β (e + m) * w165934 q e (e + m) := by
  rw [w132857, w250377 (e' := e + m) _ (by have := hq.v951357; omega)]
  rfl

theorem w250793.w416006 {q : K[X]} {m : ℕ} (h : w250793 q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.v663963 (w165934 q e (e + m))).map (w781849 (v749107 s) e) ≤ A.map (w781849 (v749107 s) (e + m)) := by
  induction h generalizing e with
  | one => simp [w672041]
  | @cons α β h₀ q m hq ih =>
    refine ((ih e).and (w207981 h₀)).mono fun s ⟨hs, hl⟩ A => ?_
    rw [w427525 hq, ← v915491]
    exact (hs _).trans (w086694 hl A)

theorem w148432 (T : Finset (OnePoint K)) : ∃ q, w250793 q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), w553964 A ≤ ∑ s ∈ T, w553964 (M := M) (A.map (w781849 (v749107 s) e')) +
      w553964 (M := M) (A.v663963 (w165934 q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, fun e e' he A => by subst he; simp [w672041]⟩
  | @insert s T hs ih =>
    obtain ⟨q, hq, H⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (w197641 (w420380 s)), fun e e' he A => ?_⟩
    subst he
    rw [Finset.sum_insert hs, w607057 (w420380 s) (e := e + T.card) A, add_assoc (G := ℝ)]
    refine add_le_add le_rfl ((H e _ rfl _).trans (add_le_add (Finset.sum_le_sum fun t ht => ?_) ?_))
    · exact w367611.monotone (w086694 (w927461 (ne_of_mem_of_not_mem ht hs)) A)
    · rw [v915491, ← w427525 hq]

theorem w207618 (A : M.Sub (Fin 0)) : w553964 A = 0 :=
  le_antisymm ((w367611.monotone le_top).trans (by simp [w038050])) ENNReal.toReal_nonneg

theorem w424093 (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    w553964 A ≤ ∑ s ∈ T, w553964 (M := M) (A.map (w781849 (v749107 s) T.card)) := by
  obtain ⟨q, -, H⟩ := w148432 (M := M) T
  simpa [w207618] using H 0 _ (zero_add _).symm A

theorem w386397 [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, w553964 (M := M) (A.map (w781849 (v749107 s) e)) ≤ ρ) : w553964 A ≤ e * ρ := by
  have hi : {s | w553964 (M := M) (A.map (w781849 (v749107 s) e)) ≤ ρ}.Infinite := by
    simpa [Set.compl_ofPred] using (eventually_cofinite.1 h).infinite_compl
  obtain ⟨T, hT, rfl⟩ := hi.exists_subset_card_eq e
  exact (w424093 T A).trans ((Finset.sum_le_sum fun s hs => hT hs).trans (by simp))

theorem w356860 [Infinite K] {a : w889322 M} (h : a.v813164) {ρ : ℝ}
    (w000881 : ∀ s e, w553964 (M := M) ((a e).map (w781849 (v749107 s) e)) ≤ ρ) (e : ℕ) : w553964 (a.w002886 e) ≤ e * ρ := by
  rw [w540107]
  exact w566828 (w797653 h e) fun x => w386397 ((x.2.w416006 e).mono
    fun s hs => (w367611.monotone (hs _)).trans (w000881 s _))

theorem v750492 {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem w709724 {a : w889322 M} (h : a.v813164) {ρ C : ℝ}
    (w000881 : ∀ s e, w553964 (M := M) ((a e).map (w781849 (v749107 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ w553964 (a e)) :
    Tendsto (fun s => w553964 (M := M) (⨆ e, (a e).map (w781849 (v749107 s) e))) cofinite (𝓝 ρ) := by
  have hV s := w566828 (M := M) (w259485 h (w420380 s)).directed_le (w000881 s)
  have hT (T : Finset (OnePoint K)) : ∑ s ∈ T, (ρ - w553964 (M := M) (⨆ e, (a e).map (w781849 (v749107 s) e))) ≤ C := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    linarith [hlg T.card, (w424093 T (a T.card)).trans (Finset.sum_le_sum fun s _ =>
      w367611.monotone (le_iSup (fun e => (a e).map (w781849 (v749107 s) e)) T.card))]
  simpa using (tendsto_const_nhds (x := ρ)).sub (v750492 (fun s => sub_nonneg.2 (hV s)) hT)

end w151658
end w904492
end w357961
