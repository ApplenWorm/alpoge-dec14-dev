import P.M99403

set_option autoImplicit false
noncomputable section
namespace w258468.w232366
open MvPolynomial IntermediateField Set w341306.w618655
open Filter hiding map
open Function (Injective)
variable {ι μ L : Type} [Fintype ι] [Fintype μ] [Field L] {s : ι → μ} {b b' : ℕ} {y : ι → L} {z : μ → L} {t : L}

theorem w876644 (i : Injective s) {P : MvPolynomial ι ℤ} (h : w689164 b P) : w689164 b (rename s P) := by
  classical
  obtain ⟨a, l, rfl⟩ := h
  have j : Injective fun w : Fin b → Option ι => Option.map s ∘ w := (Option.map_injective i).comp_left
  refine ⟨Function.extend (fun w : Fin b → Option ι => Option.map s ∘ w) a 0, fun w => ?_, ?_⟩
  · rw [Function.extend_def]
    split_ifs
    exacts [l _, Nat.zero_le b]
  · rw [v116123, v116123, map_sum]
    refine Fintype.sum_of_injective _ j _ _ (fun w n => by rw [Function.extend_apply' _ _ _ n]; simp) fun w => ?_
    rw [j.extend_apply, map_mul, rename_C, map_prod]
    exact congrArg _ (Finset.prod_congr rfl fun t _ => by cases h : w t <;> simp [h])
section
variable (wd : w903617) (i : Injective s) (l : b ≤ b') (e : z ∘ s = y)
include wd i l e
theorem val : Val b y t → Val b' z t := fun ⟨P, h, q⟩ => ⟨rename s P, ((wd μ _ b).2.2 (w876644 i h)).1 b' l, by rw [aeval_rename, e, q]⟩
theorem w972899 : w787591 b y t → w787591 b' z t := fun ⟨u, u0, p, q⟩ => ⟨u, u0, val wd i l e p, val wd i l e q⟩
theorem v784864 : w851393 b y t → w851393 b' z t := fun ⟨a, a0, p, q⟩ => by
  classical
  have j := Fin.castLE_injective l
  refine ⟨Function.extend (Fin.castLE l) a 0, fun w => a0 (funext fun k => (j.extend_apply a 0 k).symm.trans (congrFun w _)), fun k => ?_,
    (Fintype.sum_of_injective _ j _ _ (fun k n => by rw [Function.extend_apply' _ _ _ n]; exact zero_mul _) fun k => by rw [j.extend_apply]; rfl).symm.trans q⟩
  rw [Function.extend_def]
  split_ifs
  exacts [val wd i l e (p _), ⟨0, (wd μ 0 b').1 (by simp) (by simp), map_zero _⟩]
theorem v485831 (v : ι → L) : v375591 b y t v → ∃ v', v' ∘ s = v ∧ v375591 b' z t v' := fun ⟨R, h, h1, h2, h3⟩ => by
  have j := Option.map_injective i
  have q : (fun o : Option μ => o.elim t z) ∘ Option.map s = fun o : Option ι => o.elim t y := funext (Option.rec rfl (congrFun e))
  obtain ⟨A, hA⟩ : ∃ A : Option μ → L, ∀ o, aeval (fun o : Option μ => o.elim t z) (pderiv o (rename (Option.map s) R)) = A o := ⟨_, fun _ => rfl⟩
  have p : ∀ o, A (Option.map s o) = aeval (fun o : Option ι => o.elim t y) (pderiv o R) := fun o => by rw [← hA, pderiv_rename j, aeval_rename, q]
  simp only [← p] at h2 h3
  have n : A none ≠ 0 := h2
  refine ⟨fun a => -A (some a) / A none, funext fun a => (div_eq_iff n).2 (neg_eq_of_add_eq_zero_right (h3 a)), rename (Option.map s) R, ((wd _ _ b).2.2 (w876644 j h)).1 b' l, ?_, ?_, fun a => ?_⟩
  · rw [aeval_rename, q, h1]
  · rwa [hA]
  · rw [hA, hA, div_mul_cancel₀ _ n, add_neg_cancel]
end

variable [CharZero L] {T : Set L} {K : ℕ → IntermediateField ℚ L}
theorem w053718 (h : ∀ x ∈ T, ∀ᶠ n in atTop, x ∈ K n) (m : t ∈ adjoin ℚ T) : ∀ᶠ n in atTop, t ∈ K n := by
  induction m using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c => exact .of_forall fun n => (K n).algebraMap_mem c
  | add x y _ _ p q => exact (p.and q).mono fun _ m => add_mem m.1 m.2
  | inv x _ p => exact p.mono fun _ m => inv_mem m
  | mul x y _ _ p q => exact (p.and q).mono fun _ m => mul_mem m.1 m.2
theorem w508400 (h : ∀ x ∈ T, ∀ᶠ n in atTop, x ∈ K n) (m : IsAlgebraic (adjoin ℚ T) t) : ∃ n, IsAlgebraic (K n) t := by
  obtain ⟨P, P0, w⟩ := m
  obtain ⟨n, hn⟩ := ((eventually_all_finset P.support).2 fun i _ => w053718 h (P.coeff i).2).exists
  obtain ⟨Q, q⟩ := (Polynomial.mem_lifts (f := algebraMap (K n) L) (P.map (algebraMap _ L))).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => by
    rw [Polynomial.coeff_map]
    by_cases m : i ∈ P.support
    exacts [⟨⟨_, hn i m⟩, rfl⟩, ⟨0, by rw [Polynomial.notMem_support_iff.1 m]; rfl⟩])
  exact ⟨n, Q, fun u => Polynomial.map_ne_zero (f := algebraMap _ L) P0 (by rw [← q, u, Polynomial.map_zero]),
    by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, q, ← Polynomial.eval₂_eq_eval_map]; exact w⟩
theorem w557934 (wd : w903617) (sz : v686540) (e : ℕ → L) : (t ∈ adjoin ℚ (range e) → ∀ᶠ n in atTop, w787591 n (fun i : Fin n => e i) t) ∧
    (IsAlgebraic (adjoin ℚ (range y ∪ range e)) t → ∀ᶠ n in atTop, w851393 n (Sum.elim y fun i : Fin n => e i) t) := by
  refine ⟨fun m => ?_, fun m => ?_⟩
  · obtain ⟨n, h⟩ := (w053718 (T := range e) (K := fun n => adjoin ℚ (range fun i : Fin n => e i)) (fun _ ⟨i, q⟩ => (eventually_gt_atTop i).mono fun n l => subset_adjoin ℚ (range fun i : Fin n => e i) ⟨⟨i, l⟩, q⟩) m).exists
    exact (((sz _ L _ t).1 h).and (eventually_ge_atTop n)).mono fun n' a => w972899 wd (Fin.castLE_injective a.2) le_rfl rfl a.1
  · obtain ⟨n, h⟩ := w508400 (K := fun n => adjoin ℚ (range (Sum.elim y fun i : Fin n => e i))) (fun _ a => a.elim (fun ⟨i, q⟩ => .of_forall fun n => subset_adjoin _ _ ⟨.inl i, q⟩)
      fun ⟨i, q⟩ => (eventually_gt_atTop i).mono fun n l => subset_adjoin _ _ ⟨.inr ⟨i, l⟩, q⟩) m
    exact (((sz _ L _ t).2 h).1.and (eventually_ge_atTop n)).mono fun n' a =>
      v784864 wd (Function.injective_id.sumMap (Fin.castLE_injective a.2)) le_rfl (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) a.1
end w258468.w232366
