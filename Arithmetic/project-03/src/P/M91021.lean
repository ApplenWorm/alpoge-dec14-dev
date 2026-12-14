module
public import P.M28522
public import P.M62835
public import P.M52458

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K]

private theorem w316746 (g : K → ℝ) {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) :
    ⨆ j : Fin (r + 1), g ((Fin.cons 1 (α ∘ f) : Fin (r + 1) → K) j) ≤
      ⨆ j : Fin (n + 1), g ((Fin.cons 1 α : Fin (n + 1) → K) j) := by
  have hb := (Set.finite_range fun j : Fin (n + 1) => g ((Fin.cons 1 α : Fin (n + 1) → K) j)).bddAbove
  refine ciSup_le fun j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · exact le_ciSup_of_le hb 0 (by simp)
  · exact le_ciSup_of_le hb (f j').succ (by simp)

variable [NumberField K]

private theorem w241430 {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) : w819823 (α ∘ f) ≤ w819823 α :=
  w273704 _ _ (fun w => w316746 (fun y => w y) α f)
    (fun v => w316746 (fun y => v y) α f)

private theorem w135144 {n : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ w561748 e α P :=
  add_nonneg (w355536 α) (Finset.sum_nonneg fun i _ => w355536 _)

private theorem w477427 {n r : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K)
    {f : Fin r → Fin n} (hf : Function.Injective f) : w561748 e (α ∘ f) (P ∘ f) ≤ w561748 e α P := by
  classical
  unfold w561748
  have h1 := w241430 α f
  have h2 : ∑ j, w819823 (fun i : Fin (e + 1) => ((P ∘ f) j).coeff i) ≤
      ∑ i, w819823 (fun j : Fin (e + 1) => (P i).coeff j) := by
    have w588651 := Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun i => w819823 (fun j : Fin (e + 1) => (P i).coeff j)) (fun a _ b _ h => hf h)
    simp only [Function.comp_apply] at w588651 ⊢
    rw [← w588651]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => w355536 _)
  linarith

private theorem w574778 {R : ℕ → ℕ → ℕ → ℕ} (hR : w955737 R) {n e d : ℕ}
    (hd : Module.finrank ℚ K = d) (α : Fin n → K) (P : Fin n → Polynomial K) (hα : w792472 α)
    (w795580 : ∀ i, (P i).natDegree ≤ e) {k : ℕ}
    (hk : ((w769352 R n e d : ℝ) + 1) * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) ≤ k)
    {r : ℕ} (g : Fin r → Fin n) (hg : Function.Injective g) (w713276 : ∀ j, (P (g j)).eval (k : K) ≠ 0)
    (hr : 0 < r) : ∑ j, (P (g j)).eval (k : K) * α (g j) ^ k ≠ 0 := by
  intro h0
  have hα' : w792472 (α ∘ g) :=
    ⟨fun j => hα.1 _, fun i j hij q hq => hα.2 _ _ (hg.ne hij) q hq⟩
  have hb := hR r e d K hd (α ∘ g) (P ∘ g) hα' (fun j => w795580 _) (k : ℤ)
    (by simpa [Function.comp_apply, zpow_natCast] using h0) ⟨⟨0, hr⟩, by simpa using w713276 _⟩
  have hb' : (k : ℝ) ≤ R r e d * (1 + w561748 e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) :=
    le_trans (le_of_eq (by simp)) hb
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have w907243 : (R r e d : ℝ) ≤ w769352 R n e d := by
    exact_mod_cast Finset.le_sup (f := fun n' => R n' e d) (Finset.mem_range.2 (by omega))
  have hH := w477427 e α P hg
  have w152520 := w135144 e (α ∘ g) (P ∘ g)
  have hD := w441119 (K := K)
  have h1 : (R r e d : ℝ) * (1 + w561748 e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) ≤
      w769352 R n e d * (1 + w561748 e α P + Real.log |(discr K : ℝ)|) :=
    mul_le_mul w907243 (by linarith) (by linarith) (Nat.cast_nonneg _)
  nlinarith

theorem w710639 : w646801 := by
  classical
  intro R hR K _ _ n e d hd α P hα w795580 k hk hex
  set S := Finset.univ.filter fun i => (P i).eval (k : K) ≠ 0 with hS
  let ι : Fin S.card → Fin n := fun l => (S.equivFin.symm l : Fin n)
  have hι : Function.Injective ι := Subtype.val_injective.comp S.equivFin.symm.injective
  have w713276 : ∀ l, (P (ι l)).eval (k : K) ≠ 0 := fun l => (Finset.mem_filter.1 (S.equivFin.symm l).2).2
  have hsub : ∀ J : Finset (Fin S.card), J.Nonempty → ∑ l ∈ J, w807487 α P ι k l ≠ 0 := by
    intro J w513829
    have h := w574778 hR hd α P hα w795580 hk (fun j => ι (J.equivFin.symm j))
      (hι.comp (Subtype.val_injective.comp J.equivFin.symm.injective)) (fun j => w713276 _)
      (Finset.card_pos.2 w513829)
    have heq : ∑ j, (P (ι (J.equivFin.symm j))).eval (k : K) * α (ι (J.equivFin.symm j)) ^ k =
        ∑ l ∈ J, w807487 α P ι k l := by
      rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp J.equivFin.symm]
      rfl
    rwa [heq] at h
  have hsum : ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, w807487 α P ι k l := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => (P i).eval (k : K) ≠ 0)
      (fun i _ h hz => h (by rw [hz, zero_mul]))]
    rw [← hS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin.symm]
    rfl
  obtain ⟨i₀, hi₀⟩ := hex
  have w793386 : i₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, w793386⟩
  have hu : ∑ l, w807487 α P ι k l ≠ 0 := hsub Finset.univ ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  refine ⟨S.card, ι, hι, w713276, fun i hi => ⟨S.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩,
    by simp [ι]⟩, hsum, fun l => mul_ne_zero (w713276 l) (pow_ne_zero _ (hα.1 _)), hu, ?_⟩
  set y := w807487 α P ι k with hy
  set x : Fin (S.card + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
  intro I hI w593586
  set J := Finset.univ.filter fun l : Fin S.card => l.succ ∈ I with w513829
  have hsplit : ∑ i ∈ I, x i = (if (0 : Fin (S.card + 1)) ∈ I then -(∑ l, y l) else 0) + ∑ l ∈ J, y l := by
    have h1 : ∑ i ∈ I, x i = ∑ i, if i ∈ I then x i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_succ, w513829, Finset.sum_filter]
    simp only [hx, Fin.cons_zero, Fin.cons_succ]
  rw [hsplit]
  by_cases h0 : (0 : Fin (S.card + 1)) ∈ I
  ·
    rw [if_pos h0]
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
      by_contra h
      push_neg at h
      exact w593586 (Finset.eq_univ_of_forall h)
    have w802658 : i ≠ 0 := fun h => hi (h ▸ h0)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 w802658
    have hc : (Jᶜ).Nonempty := ⟨l, by simp [w513829, hi]⟩
    have hcomp := Finset.sum_add_sum_compl J y
    have hne' := hsub _ hc
    intro hz
    apply hne'
    linear_combination hcomp - hz
  · rw [if_neg h0, zero_add]
    obtain ⟨i, hi⟩ := hI
    have w802658 : i ≠ 0 := fun h => h0 (h ▸ hi)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 w802658
    exact hsub J ⟨l, by simp [w513829, hi]⟩

end w439130.v447140.v804606
