import P.M15912

set_option autoImplicit false

noncomputable section

namespace w228282.w697783.w985525
open NumberField Finset

section gen
variable {K : Type} [Field K]

theorem w782596 {ι : Type} (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → K) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) : v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w573381 _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w781233 (v : AbsoluteValue K ℝ) (u : ℤˣ) (p : K) : v (u • p) = v p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def]; simp

theorem w674709 {r : ℕ} (v : AbsoluteValue K ℝ) (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ r.factorial * ∏ j, M j := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin r), Equiv.Perm.sign σ • ∏ i, A (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin r), v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin r), ∏ j, M j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [w781233, map_prod]
        exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)
    _ = r.factorial * ∏ j, M j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

theorem w484571 {r : ℕ} (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v)
    (A : Matrix (Fin r) (Fin r) K) (M : Fin r → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hA : ∀ i j, v (A i j) ≤ M j) : v A.det ≤ ∏ j, M j := by
  rw [Matrix.det_apply]
  refine w782596 v w573381 _ _ _ (Finset.prod_nonneg fun j _ => hM j) fun σ _ => ?_
  rw [w781233, map_prod]
  exact Finset.prod_le_prod₀ (fun i _ => v.nonneg _) (fun i _ => hA (σ i) i)

theorem w193966 {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (f : Fin r → R) : v (∏ j, x j (f j)) ≤ ∏ j, ⨆ a, v (x j a) := by
  rw [map_prod]
  exact Finset.prod_le_prod₀ (fun j _ => v.nonneg _)
    (fun j _ => le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) (f j))

theorem w931843 {r : ℕ} {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (x : Fin r → R → K)
    (w713276 : ∀ j, ∃ a, x j a ≠ 0) : ∃ f : Fin r → R, ∏ j, ⨆ a, v (x j a) ≤ v (∏ j, x j (f j)) := by
  have hm : ∀ j, ∃ a, ∀ a', v (x j a') ≤ v (x j a) := by
    intro j
    obtain ⟨a0, -⟩ := w713276 j
    haveI : Nonempty R := ⟨a0⟩
    exact Finite.exists_max (fun a => v (x j a))
  choose f hf using hm
  refine ⟨f, ?_⟩
  rw [map_prod]
  refine Finset.prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_)
  · obtain ⟨a0, -⟩ := w713276 j
    exact (v.nonneg _).trans (le_ciSup (Finite.bddAbove_range (fun a => v (x j a))) a0)
  · obtain ⟨a0, -⟩ := w713276 j
    haveI : Nonempty R := ⟨a0⟩
    exact ciSup_le (hf j)

theorem w793389 {R : Type} [Fintype R] (v : AbsoluteValue K ℝ) (y : R → K) (a0 : R) (h : y a0 ≠ 0) :
    0 < ⨆ a, v (y a) := (v.pos h).trans_le (le_ciSup (Finite.bddAbove_range (fun a => v (y a))) a0)

theorem w406028 {α : Type} (f : α → ℝ) (h : ∀ a, 1 ≤ f a) : 1 ≤ ∏ᶠ a, f a :=
  finprod_induction (fun t => 1 ≤ t) le_rfl (fun _ _ hx hy => one_le_mul_of_one_le_of_one_le hx hy) h

theorem w386155 [NumberField K] (g : AbsoluteValue K ℝ → ℝ) :
    ((NumberField.multisetInfinitePlace K).map g).prod =
      ∏ w : InfinitePlace K, g w.1 ^ w.mult := by
  simp only [NumberField.multisetInfinitePlace, Multiset.map_bind, Multiset.prod_bind,
    Multiset.map_replicate, Multiset.prod_replicate]
  rfl

theorem w302540 {G H : Type} [Group G] [Fintype G] [Group H] [DecidableEq H]
    (s : G →* H) (σ : H) :
    ((Finset.univ : Finset G).filter fun e => s e = σ).card ≤ Nat.card s.ker := by
  classical
  rcases ((Finset.univ : Finset G).filter fun e => s e = σ).eq_empty_or_nonempty with h | ⟨e₀, he₀⟩
  · simp [h]
  · have hk : Nat.card s.ker = ((Finset.univ : Finset G).filter fun e => s e = 1).card := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun e => MonoidHom.mem_ker)
    rw [hk]
    refine card_le_card_of_injOn (fun e => e₀⁻¹ * e) ?_ ?_
    · intro e he
      simp only [mem_coe, Finset.mem_univ, true_and, mem_filter] at he₀ he ⊢
      rw [map_mul, map_inv, he₀, he, inv_mul_cancel]
    · intro a _ b _ hab
      exact mul_left_cancel hab

end gen

section w670872
variable {K : IntermediateField ℚ ℂ} [NumberField K]

def v602423 (τ : K ≃ₐ[ℚ] K) : K →+* ℂ := (K.val : K →+* ℂ).comp (τ : K →+* K)

theorem w065902 (τ : K ≃ₐ[ℚ] K) (y : K) :
    (InfinitePlace.mk (v602423 τ)).1 y = ‖((τ y : K) : ℂ)‖ :=
  InfinitePlace.apply _ _

theorem w956981 [IsGalois ℚ K] (g : AbsoluteValue K ℝ → ℝ) :
    ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (v602423 τ)).1 =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
  classical
  have hinj : Function.Injective (v602423 : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) := by
    intro τ τ' h
    exact AlgEquiv.ext fun y => Subtype.ext (RingHom.congr_fun h y)
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = Fintype.card (K →+* ℂ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, NumberField.Embeddings.card]
  have hb : Function.Bijective (v602423 : (K ≃ₐ[ℚ] K) → (K →+* ℂ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩
  calc ∑ τ : K ≃ₐ[ℚ] K, g (InfinitePlace.mk (v602423 τ)).1
      = ∑ φ : K →+* ℂ, g (InfinitePlace.mk φ).1 :=
        hb.sum_comp (fun φ => g (InfinitePlace.mk φ).1)
    _ = ∑ w : InfinitePlace K, ∑ φ ∈ (Finset.univ : Finset (K →+* ℂ)).filter (fun φ => InfinitePlace.mk φ = w),
          g (InfinitePlace.mk φ).1 :=
        (Finset.sum_fiberwise Finset.univ InfinitePlace.mk _).symm
    _ = ∑ w : InfinitePlace K, (w.mult : ℝ) * g w.1 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_congr rfl fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2], Finset.sum_const,
          nsmul_eq_mul, InfinitePlace.card_filter_mk_eq]

end w670872

end w228282.w697783.w985525

namespace w228282.w697783.w985525

def w373428 (r : ℕ) (R : Type) : Option (Fin r) → Type := fun o => Option.elim o (Fin r → R) (fun _ => R)

instance w585238 (r : ℕ) (R : Type) [Fintype R] : ∀ o, Fintype (w373428 r R o)
  | none => inferInstanceAs (Fintype (Fin r → R))
  | some _ => inferInstanceAs (Fintype R)

def w296434 {K : Type} {r : ℕ} {R : Type} (Y : (Fin r → R) → K) (x : Fin r → R → K) : ∀ o, w373428 r R o → K
  | none => Y
  | some j => x j

def w460306 (r : ℕ) : Option (Fin r) → ℤ := fun o => Option.elim o 1 (fun _ => -1)

end w228282.w697783.w985525

namespace w228282.w697783

open NumberField Finset w228282.w697783.w985525
open w228282.w642562 (w958879)

theorem w720873 : w228282.w642562.v019152 → w228282.w642562.w260135 := by
  intro w152520 K _ _ G R _ _ _ s d r x A η γ w795580 w557112 hη hA hx hσ
  classical
  obtain ⟨D, hD⟩ : ∃ D : K, D = A.det := ⟨_, rfl⟩
  rw [← hD] at w557112 hσ
  set w105420 : AbsoluteValue K ℝ := (InfinitePlace.mk (v602423 (1 : K ≃ₐ[ℚ] K))).1
  have w713276 : ∀ j, ∃ a, x j a ≠ 0 := by
    intro j
    by_contra hc
    push_neg at hc
    apply w557112
    rw [hD]
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    have h1 : w105420 (A i j) ≤ 0 :=
      (hA i j w105420).trans (Real.iSup_le (fun a => by rw [hc a, map_zero]) le_rfl)
    exact (AbsoluteValue.eq_zero w105420).mp (le_antisymm h1 (w105420.nonneg _))
  set n : ℕ := Module.finrank ℚ K with w910356
  have hn : 0 < n := Module.finrank_pos
  obtain ⟨Y, w850221⟩ : ∃ Y : (Fin r → R) → K, Y = fun f => ∏ j, x j (f j) := ⟨_, rfl⟩
  obtain ⟨W, w591657⟩ : ∃ W : (Fin r → R) → K, W = fun f => D⁻¹ * Y f := ⟨_, rfl⟩
  have hsup : ∀ (v : AbsoluteValue K ℝ) j, 0 < ⨆ a, v (x j a) := fun v j => by
    obtain ⟨a, ha⟩ := w713276 j
    exact w793389 v (x j) a ha
  have hY : ∀ v : AbsoluteValue K ℝ, ∃ f, ∏ j, ⨆ a, v (x j a) ≤ v (Y f) := fun v => by
    rw [w850221]; exact w931843 v x w713276
  have w651264 : ∀ (v : AbsoluteValue K ℝ) f, v (Y f) ≤ ∏ j, ⨆ a, v (x j a) := fun v f => by
    rw [w850221]; exact w193966 v x f
  have w909084 : ∀ v : AbsoluteValue K ℝ, ⨆ f, v (Y f) = ∏ j, ⨆ a, v (x j a) := by
    intro v
    obtain ⟨w085608, w029106⟩ := hY v
    haveI : Nonempty (Fin r → R) := ⟨w085608⟩
    exact le_antisymm (ciSup_le (w651264 v)) (w029106.trans (le_ciSup (Finite.bddAbove_range (fun f => v (Y f))) w085608))
  have w115446 : ∀ v : AbsoluteValue K ℝ, 0 < ∏ j, ⨆ a, v (x j a) :=
    fun v => Finset.prod_pos fun j _ => hsup v j
  have w569949 : Y ≠ 0 := by
    intro h0
    obtain ⟨f, hf⟩ := hY w105420
    rw [congrFun h0 f] at hf
    have := w115446 w105420
    simp only [Pi.zero_apply, map_zero] at hf
    linarith
  have w675665 : ∀ v : AbsoluteValue K ℝ, 0 < v D := fun v => v.pos w557112
  have w339715 : W ≠ 0 := by
    intro h0
    apply w569949
    funext f
    have h1 := congrFun h0 f
    rw [w591657] at h1
    simp only [Pi.zero_apply, mul_eq_zero, inv_eq_zero] at h1 ⊢
    exact h1.resolve_left w557112
  have hWY : ∀ (v : AbsoluteValue K ℝ) f, v (W f) = v (Y f) / v D := by
    intro v f
    rw [w591657]
    simp only [map_mul, map_inv₀]
    ring
  have hB : w958879 (fun f => (Y f : ℂ)) ≤ ∑ j, w958879 (fun a => (x j a : ℂ)) := by
    have w463900 : ∀ v : AbsoluteValue K ℝ,
        ∑ o, (w460306 r o : ℝ) * Real.log (⨆ k, v (w296434 Y x o k)) ≤ 0 := by
      intro v
      rw [Fintype.sum_option]
      simp only [w460306, w296434, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
        Finset.sum_neg_distrib]
      change Real.log (⨆ f : Fin r → R, v (Y f)) + -∑ j, Real.log (⨆ a, v (x j a)) ≤ 0
      rw [w909084 v, Real.log_prod (fun j _ => (hsup v j).ne')]
      linarith
    have h2 := w152520.2 K (Option (Fin r)) (w373428 r R) (w296434 Y x) (w460306 r) 0
      (fun o => by
        cases o with
        | none => exact w569949
        | some j =>
          intro h
          obtain ⟨a, ha⟩ := w713276 j
          exact ha (congrFun h a))
      w463900 (fun v _ => w463900 v)
    rw [Fintype.sum_option] at h2
    simp only [w460306, w296434, Option.elim, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at h2
    change w958879 (fun f : Fin r → R => (Y f : ℂ)) + -∑ j, w958879 (fun a => (x j a : ℂ)) ≤ 0 at h2
    linarith
  have w550723 : w958879 (fun f => (Y f : ℂ)) = Height.logHeight W / n := by
    refine ((w152520.1 (Fin r → R) (fun f => (Y f : ℂ))).1 (Height.logHeight W / n)
      ⟨K, inferInstance, W, (D : ℂ), by exact_mod_cast w557112, w339715, fun f => ?_, ?_⟩).1
    · have e : D * W f = Y f := by rw [w591657]; exact mul_inv_cancel_left₀ w557112 _
      show ((Y f : K) : ℂ) = (D : ℂ) * ((W f : K) : ℂ)
      rw [← e]
      norm_cast
    · rw [div_mul_cancel₀]
      exact_mod_cast hn.ne'
  have w108835 : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ f, v (W f) := by
    intro v
    obtain ⟨w085608, w029106⟩ : ∃ f, W f ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact w339715 (funext hc)
    exact w793389 v W w085608 w029106
  have w945242 : ∀ v : AbsoluteValue K ℝ,
      ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) ≤ Real.log (⨆ f, v (W f)) := by
    intro v
    obtain ⟨f, hf⟩ := hY v
    rw [← Real.log_prod (fun j _ => (hsup v j).ne'), ← Real.log_div (w115446 v).ne' (w675665 v).ne']
    apply Real.log_le_log (div_pos (w115446 v) (w675665 v))
    calc (∏ j, ⨆ a, v (x j a)) / v D ≤ v (Y f) / v D := div_le_div_of_nonneg_right hf (w675665 v).le
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have hnon : ∀ v : AbsoluteValue K ℝ, IsNonarchimedean v → 1 ≤ ⨆ f, v (W f) := by
    intro v w573381
    obtain ⟨f, hf⟩ := hY v
    have w348618 : v D ≤ ∏ j, ⨆ a, v (x j a) := by
      rw [hD]; exact w484571 v w573381 A _ (fun j => (hsup v j).le) (fun i j => hA i j v)
    calc (1 : ℝ) ≤ v (Y f) / v D := by rw [le_div_iff₀ (w675665 v), one_mul]; linarith
      _ = v (W f) := (hWY v f).symm
      _ ≤ ⨆ f, v (W f) := le_ciSup (Finite.bddAbove_range (fun f => v (W f))) f
  have w226872 : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) ≤
      Height.logHeight W := by
    unfold Height.logHeight
    rw [Height.mulHeight_eq w339715]
    have e : (Height.AdmissibleAbsValues.archAbsVal : Multiset (AbsoluteValue K ℝ)) =
      NumberField.multisetInfinitePlace K := rfl
    rw [e, w386155]
    have hP : 0 < ∏ w : InfinitePlace K, (⨆ f, w.1 (W f)) ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (w108835 _) _
    have hF : 1 ≤ ∏ᶠ v : (Height.AdmissibleAbsValues.nonarchAbsVal : Set (AbsoluteValue K ℝ)),
        ⨆ f, (v : AbsoluteValue K ℝ) (W f) :=
      w406028 _ fun v => hnon v (Height.AdmissibleAbsValues.isNonarchimedean _ v.2)
    rw [Real.log_mul hP.ne' (by linarith), Real.log_prod (fun w _ => (pow_pos (w108835 _) _).ne')]
    have := Real.log_nonneg hF
    simp only [Real.log_pow]
    linarith
  obtain ⟨w639849, hGf⟩ : ∃ w639849 : AbsoluteValue K ℝ → ℝ,
      w639849 = fun v => ∑ j, Real.log (⨆ a, v (x j a)) - Real.log (v D) := ⟨_, rfl⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have w560031 : ∑ τ : K ≃ₐ[ℚ] K, w639849 (InfinitePlace.mk (v602423 τ)).1 ≤ n * (r * η) := by
    rw [w956981]
    calc ∑ w : InfinitePlace K, (w.mult : ℝ) * w639849 w.1
        ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (⨆ f, w.1 (W f)) :=
          Finset.sum_le_sum fun w _ =>
            mul_le_mul_of_nonneg_left (by rw [hGf]; exact w945242 w.1) (Nat.cast_nonneg _)
      _ ≤ Height.logHeight W := w226872
      _ = n * w958879 (fun f => (Y f : ℂ)) := by rw [w550723]; field_simp
      _ ≤ n * (r * η) := by
          refine mul_le_mul_of_nonneg_left (hB.trans ?_) (Nat.cast_nonneg _)
          calc ∑ j, w958879 (fun a => (x j a : ℂ)) ≤ ∑ _j : Fin r, η := Finset.sum_le_sum fun j _ => hx j
            _ = r * η := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w227885 : Real.log ((r : ℝ) ^ r) = r * Real.log r := Real.log_pow _ _
  have w967578 : (0 : ℝ) < (r : ℝ) ^ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h]; simp
    · exact pow_pos (by exact_mod_cast h) _
  have w659539 : ∀ v : AbsoluteValue K ℝ, 0 ≤ w639849 v + r * Real.log r := by
    intro v
    have h1 := w674709 v A (fun j => ⨆ a, v (x j a)) (fun i j => hA i j v)
    rw [← hD] at h1
    have h2 : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
    have h3 : v D ≤ (r : ℝ) ^ r * ∏ j, ⨆ a, v (x j a) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (w115446 v).le)
    have h4 := Real.log_le_log (w675665 v) h3
    rw [Real.log_mul w967578.ne' (w115446 v).ne', w227885, Real.log_prod (fun j _ => (hsup v j).ne')] at h4
    rw [hGf]
    linarith
  have hγ : ∀ e : G, γ e ≤ w639849 (InfinitePlace.mk (v602423 (s e))).1 + r * Real.log r := by
    intro e
    have h1 := hσ e
    have hp : 0 < ∏ j, ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      have := w115446 (InfinitePlace.mk (v602423 (s e))).1
      simpa only [w065902] using this
    have w238492 : 0 < ‖((s e D : K) : ℂ)‖ := by
      have := w675665 (InfinitePlace.mk (v602423 (s e))).1
      simpa only [w065902] using this
    have hsj : ∀ j, 0 < ⨆ a, ‖((s e (x j a) : K) : ℂ)‖ := by
      intro j
      have := hsup (InfinitePlace.mk (v602423 (s e))).1 j
      simpa only [w065902] using this
    have h4 := Real.log_le_log w238492 h1
    rw [Real.log_mul (mul_pos w967578 (Real.exp_pos _)).ne' hp.ne',
      Real.log_mul w967578.ne' (Real.exp_pos _).ne', Real.log_exp, w227885,
      Real.log_prod (fun j _ => (hsj j).ne')] at h4
    rw [hGf]
    simp only [w065902]
    linarith
  set Q : (K ≃ₐ[ℚ] K) → ℝ := fun τ => w639849 (InfinitePlace.mk (v602423 τ)).1 + r * Real.log r
    with hQ
  have w307765 : ∀ τ, 0 ≤ Q τ := fun τ => w659539 _
  have w423081 : ∑ e, Q (s e) ≤ Nat.card s.ker * ∑ τ, Q τ := by
    rw [← sum_fiberwise (Finset.univ : Finset G) s (fun e => Q (s e)), mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have : ∑ e ∈ (Finset.univ : Finset G) with s e = τ, Q (s e) =
        ((Finset.univ : Finset G).filter fun e => s e = τ).card * Q τ := by
      rw [sum_congr rfl fun e he => by rw [(mem_filter.1 he).2], sum_const, nsmul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w302540 s τ) (w307765 τ)
  have w940033 : (Fintype.card (K ≃ₐ[ℚ] K) : ℝ) = n := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
  have w707410 : ∑ τ, Q τ ≤ n * (r * (η + Real.log r)) := by
    simp only [hQ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w940033]
    linarith [w560031]
  have hGcard : Nat.card G = Nat.card s.ker * Nat.card s.range := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have w725415 : ((Nat.card s.ker : ℝ) * n) ≤ d * Nat.card G := by
    have : Nat.card s.ker * n ≤ d * Nat.card G := by
      rw [hGcard]
      calc Nat.card s.ker * n ≤ Nat.card s.ker * (d * Nat.card s.range) := Nat.mul_le_mul_left _ w795580
        _ = d * (Nat.card s.ker * Nat.card s.range) := by ring
    exact_mod_cast this
  have hr0 : 0 ≤ (r : ℝ) * (η + Real.log r) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg hη (Real.log_natCast_nonneg r))
  calc ∑ e, γ e ≤ ∑ e, Q (s e) := Finset.sum_le_sum fun e _ => hγ e
    _ ≤ Nat.card s.ker * ∑ τ, Q τ := w423081
    _ ≤ Nat.card s.ker * (n * (r * (η + Real.log r))) :=
        mul_le_mul_of_nonneg_left w707410 (Nat.cast_nonneg _)
    _ = (Nat.card s.ker * n) * (r * (η + Real.log r)) := by ring
    _ ≤ d * Nat.card G * (r * (η + Real.log r)) := mul_le_mul_of_nonneg_right w725415 hr0

end w228282.w697783

end
