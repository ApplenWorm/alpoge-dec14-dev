import P.M50167
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w231710
open Matrix Complex w810138 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

theorem w264657 {e w w' a b c : ℂ} (h : a - b = w) (h' : w' = w) : e * w' + e * (b + c) = e * (a + c) := by
  rw [h', ← h]; ring
abbrev w550987 (g r M : ℕ) (X : Type) := (w570889 r × Bool × Option (Fin 4 × w529675 g M)) ⊕ X ⊕ X ⊕ X
section
variable (c₀ : w570889 r → w529675 g M) (e : X → w570889 r → ℤ)
def w321856 (T Δ : w300491 (g + r)) (S : w300491 r) (s : ℂ) : w550987 g r M X → ℂ :=
  Sum.elim (fun p => w500984 (w882505 M) (v455516 M (c₀ none) (v918804 T)) (cond p.2.1 (v974390 M (v918804 T) (c₀ none) 0 (w226452 Δ p.1)) 0)
      (fun c => w317680 M (v918804 T) c (w226452 T p.1 + s • w226452 Δ p.1) / w317680 M (v918804 T) (c₀ p.1) (w226452 T p.1 + s • w226452 Δ p.1)) p.2.2)
    (Sum.elim (fun χ => w902116 c₀ e (w754461 T Δ S s) (.inr χ)) (Sum.elim (fun χ => ∑ o, e χ o * w169090 M T Δ (c₀ o) o (v385319 S o) s)
      fun χ => ∑ o, e χ o * (v720774 M (v918804 T) (c₀ none) 0 (w226452 Δ o) + 2 * Real.pi * I * (2 * v385319 S o))))
def v687841 (𝒟 : w529675 g M → w529675 g M → w529675 g M → w785210 g M) (W : w529675 g M → w785210 g M) : w550987 g r M X → MvPolynomial (w550987 g r M X) ℚ :=
  Sum.elim (fun p => p.2.2.elim 0 fun i => ![0, 0, 0, ∑ b, MvPolynomial.rename (fun j => .inl (p.1, false, j))
      (𝒟 (c₀ p.1) i.2 b) * MvPolynomial.X (.inl (p.1, true, some (2, b)))] i.1)
    (Sum.elim (fun χ => MvPolynomial.X (.inr (.inl χ)) * MvPolynomial.X (.inr (.inr (.inl χ))))
      (Sum.elim (fun χ => ∑ o, e χ o * MvPolynomial.rename (fun j => .inl (o, true, j)) (W (c₀ o)) +
        MvPolynomial.X (.inr (.inr (.inr χ)))) fun _ => 0))
def w136914 : w247873 g r M ⊕ X → w550987 g r M X := Sum.elim (fun p => .inl (p.1, true, some (3, p.2))) fun χ => .inr (.inl χ)
variable {T Δ : w300491 (g + r)} {S : w300491 r} (hT : T ∈ w982834 g r) (hΔ : Δ.IsSymm ∧ v918804 Δ = 0) (hS : S.IsSymm)
include hT hΔ hS
omit [Fintype X] in
theorem w098676 (s : ℂ) : w321856 c₀ e T Δ S s ∘ w136914 = w902116 c₀ e (w754461 T Δ S s) := by
  funext j
  rcases j with ⟨o, c⟩ | χ
  · exact (w990285 hT hΔ hS s o c _).symm
  · rfl
omit [Fintype X] hΔ hS in
theorem w277228 {s : ℂ} {o : w570889 r} {c : w529675 g M} (h : w317680 M (v918804 T) c (w226452 T o + s • w226452 Δ o) ≠ 0) (a : ℂ) :
    HasDerivAt (w169090 M T Δ c o a) (v720774 M (v918804 T) c (w226452 T o + s • w226452 Δ o) (w226452 Δ o) + 2 * Real.pi * I * (2 * a)) s :=
  (w702348 hT.2 _ _ h).add ((((((hasDerivAt_id s).const_mul 2).mul_const a).const_add _).const_mul _).congr_deriv
    (by rw [mul_one]))
omit [Fintype X] in
theorem w025333 {s : ℂ} (h : ∀ o, w317680 M (v918804 T) (c₀ o) (w226452 T o + s • w226452 Δ o) ≠ 0) (χ : X) :
    HasDerivAt (fun s => w902116 c₀ e (w754461 T Δ S s) (.inr χ))
      (w902116 c₀ e (w754461 T Δ S s) (.inr χ) * ∑ o, e χ o * w169090 M T Δ (c₀ o) o (v385319 S o) s) s :=
  w114956 Finset.univ (fun o s => w228282.co M (w754461 T Δ S s) (o, c₀ o)) (e χ) _
    (fun o => by rw [(w329186 hT hΔ.1 hΔ.2 hS s).2]; exact mul_ne_zero (h o) (w994896.w714227 _)) fun o => w399632 hT hΔ hS (h o)
omit [Fintype X] in
theorem w064944 {𝒟 W} (w636601 : w632181 (v918804 T) (c₀ none) 𝒟 W) {s : ℂ} (h : ∀ o, w317680 M (v918804 T) (c₀ o) (w226452 T o + s • w226452 Δ o) ≠ 0) (j) :
    HasDerivAt (fun s => w321856 c₀ e T Δ S s j) (aeval (w321856 c₀ e T Δ S s) (v687841 c₀ e 𝒟 W j)) s := by
  have z := (map_zero (aeval (R := ℚ) (w321856 c₀ e T Δ S s))).symm
  rcases j with ⟨o, b, _ | ⟨i, c⟩⟩ | χ | χ | χ
  · exact (hasDerivAt_const s _).congr_deriv z
  · fin_cases i
    iterate 3 exact (hasDerivAt_const s _).congr_deriv z
    refine (w764824 hT.2 _ _ (h o) c).congr_deriv (((w636601 _ _ _ (h o)).1 c).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun b _ => ?_)).symm)
    rw [map_mul, MvPolynomial.aeval_rename, MvPolynomial.aeval_X]
    rfl
  · refine (w025333 c₀ e hT hΔ hS h χ).congr_deriv ((map_mul _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rfl
  · refine (HasDerivAt.fun_sum fun o _ => (w277228 hT (h o) _).const_mul _).congr_deriv ((map_add _ _ _).trans ?_).symm
    rw [MvPolynomial.aeval_X, map_sum]
    refine Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename]
    exact w264657 (w636601 _ _ (w226452 Δ o) (h o)).2 (congrArg (fun x => aeval x (W (c₀ o))) (funext fun _ => rfl))
  · exact (hasDerivAt_const s _).congr_deriv z
end

variable {S : w334845} {D : w704127 S (w570889 r) (w529675 g M) X} {T : ℕ → w300491 (g + r)} {𝒟 : w529675 g M → w529675 g M → w529675 g M → w785210 g M}
  {δ : D.w132905} {Δ : ℕ → w300491 (g + r)}
theorem w528174.w033404 (L : w528174 D T 𝒟) (G : w253276 T δ Δ) (h1 : ∀ o b, δ (D.w131897 δ o b) = 0) (h2 : ∀ χ, δ (D.v413562 δ χ) = 0) :
    ∃ Z : ℕ → w300491 r, (∀ m, (Z m).IsSymm) ∧ ∀ j, (fun s m => w321856 D.c₀ D.e (T m) (Δ m) (Z m) s j) ∈ w062698 δ := by
  have k : ∀ o, ∃ a : ℕ → ℂ, (o = none → a = 0) ∧
      δ (v387176 S.𝒰 fun m => w169090 M (T m) (Δ m) (D.c₀ o) o 0 0 - w169090 M (T m) (Δ m) (D.c₀ none) none 0 0) = v387176 S.𝒰 fun m =>
        v720774 M (v918804 (T m)) (D.c₀ o) (w226452 (T m) o) (w226452 (Δ m) o) + 2 * Real.pi * I * (2 * a m) -
          v720774 M (v918804 (T m)) (D.c₀ none) (w226452 (T m) none) (w226452 (Δ m) none) := fun o => by
    by_cases e : o = none
    · subst e
      refine ⟨0, fun _ => rfl, ?_⟩
      simp only [Pi.zero_apply, mul_zero, add_zero, sub_self]
      exact map_zero δ
    · obtain ⟨κ, hκ⟩ := Quot.exists_rep
        (δ (v387176 S.𝒰 fun m => w169090 M (T m) (Δ m) (D.c₀ o) o 0 0 - w169090 M (T m) (Δ m) (D.c₀ none) none 0 0))
      refine ⟨fun m => (2 * Real.pi * I)⁻¹ * (κ m - v720774 M (v918804 (T m)) (D.c₀ o) (w226452 (T m) o) (w226452 (Δ m) o) +
        v720774 M (v918804 (T m)) (D.c₀ none) (w226452 (T m) none) (w226452 (Δ m) none)) / 2, fun h => absurd h e,
        hκ.symm.trans (congrArg (v387176 S.𝒰) (funext fun m => ?_))⟩
      rw [mul_div_cancel₀ _ two_ne_zero, mul_inv_cancel_left₀ two_pi_I_ne_zero]
      ring
  choose a a0 ha using k
  choose Z w512847 hq using fun m => w165010 (a · m) (congrFun (a0 none rfl) m)
  have z : ∀ m o, w317680 M (v918804 (T m)) (D.c₀ o) (w226452 (T m) o + (0 : ℂ) • w226452 (Δ m) o) ≠ 0 :=
    fun m o => by rw [zero_smul, add_zero]; exact L.w286277.2 (L.ne m o)
  have w042989 : ∀ χ, v387176 S.𝒰 (fun m => ∑ o, D.e χ o * w169090 M (T m) (Δ m) (D.c₀ o) o (v385319 (Z m) o) 0) = D.v231836 δ (D.l χ) := fun χ => by
    rw [L.v231836 G, ← w369612]
    refine congrArg _ (funext fun m => ?_)
    rw [v232445 _ (L.sum χ)]
    simp only [w169090, mul_zero, zero_mul]
  have w459039 : ∀ χ, δ (D.v231836 δ (D.l χ)) = v387176 S.𝒰 fun m => ∑ o, D.e χ o *
      (v720774 M (v918804 (T m)) (D.c₀ o) (w226452 (T m) o) (w226452 (Δ m) o) + 2 * Real.pi * I * (2 * v385319 (Z m) o)) := fun χ => by
    rw [L.v231836 G, map_sum]
    simp only [w704127.w793675, ha, hq]
    rw [← w369612]
    exact congrArg _ (funext fun m => v232445 _ (L.sum χ) _ _)
  refine ⟨Z, w512847, ?_⟩
  rintro (⟨o, b, i⟩ | χ | χ | χ)
  · refine L.w937316 G o (fun m => cond b (v974390 M (v918804 (T m)) (D.c₀ none) 0 (w226452 (Δ m) o)) 0) (fun c => ?_) i
    cases b
    · exact map_zero δ
    · exact (congrArg δ (L.v407895 G o c)).symm.trans (h1 o c)
  · have e : w721260 S (D.l χ) = v387176 S.𝒰 fun m => w902116 D.c₀ D.e (w754461 (T m) (Δ m) (Z m) 0) (.inr χ) :=
      w254167 fun m => by rw [w486723]; exact L.l χ m
    have n : w721260 S (D.l χ) ≠ 0 := (w254167 (L.l χ)).trans_ne
      (w744861 fun m => Finset.prod_ne_zero_iff.2 fun o _ => zpow_ne_zero _ (L.ne m o))
    refine ⟨_, (congrArg δ e).symm.trans ?_, .of_forall fun m => w025333 _ _ (L.mem m) (G.1 m) (w512847 m) (z m) χ⟩
    refine Eq.trans ?_ (map_mul (v387176 S.𝒰) _ _).symm
    rw [← e, w042989, w704127.v231836, mul_inv_cancel_left₀ n]
  · refine ⟨_, (congrArg δ (w042989 χ)).trans (w459039 χ), .of_forall fun m =>
      (HasDerivAt.fun_sum fun o _ => (w277228 (L.mem m) (z m o) _).const_mul _).congr_deriv ?_⟩
    simp only [zero_smul, add_zero]
  · suffices e : v387176 S.𝒰 (fun m => ∑ o, D.e χ o * (v720774 M (v918804 (T m)) (D.c₀ none) 0 (w226452 (Δ m) o) +
        2 * Real.pi * I * (2 * v385319 (Z m) o))) = D.v413562 δ χ from
      ⟨0, ((congrArg δ e).trans (h2 χ)).trans (map_zero _).symm, .of_forall fun m => hasDerivAt_const _ _⟩
    rw [w704127.v413562, w459039]
    simp only [fun o => L.v752736 G o (L.ne · o)]
    rw [← w369612, ← map_sub]
    refine congrArg _ (funext fun m => ?_)
    rw [Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring

theorem w528174.v239065 (L : w528174 D T 𝒟) (G : w253276 T δ Δ) (flow : w499508) (K : Subfield ℂ) (hK : ∀ a ∈ K, v387176 S.𝒰 (fun _ => a) ∈ D.k₀)
    (h1 : ∀ o b, δ (D.w131897 δ o b) = 0) (h2 : ∀ χ, δ (D.v413562 δ χ) = 0) : ∃ Z : ℕ → w300491 r, (∀ m, (Z m).IsSymm) ∧
      (∀ j, (fun s m => w902116 D.c₀ D.e (w754461 (T m) (Δ m) (Z m) s) j) ∈ w062698 δ) ∧ ∀ᶠ m in (S.𝒰 : Filter ℕ),
        ∀ f : MvPolynomial (w247873 g r M ⊕ X) K, (∀ m, aeval (w902116 D.c₀ D.e (T m)) f = 0) →
          ∀ᶠ s in 𝓝 (0 : ℂ), aeval (w902116 D.c₀ D.e (w754461 (T m) (Δ m) (Z m) s)) f = 0 := by
  obtain ⟨Z, w512847, tr⟩ := L.w033404 G h1 h2
  have ci := fun m => w098676 D.c₀ D.e (L.mem m) (G.1 m) (w512847 m)
  have w875373 : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (w321856 D.c₀ D.e (T m) (Δ m) (Z m)) (fun j =>
      aeval (w321856 D.c₀ D.e (T m) (Δ m) (Z m) s) (MvPolynomial.map (algebraMap ℚ K) (v687841 D.c₀ D.e 𝒟 D.W j))) s := fun m =>
    (eventually_all.2 fun o => w584159 (L.mem m).2 _ (w226452 (Δ m) o) (L.w286277.2 (L.ne m o))).mono fun s hs =>
      hasDerivAt_pi.2 fun j => (w064944 _ _ (L.mem m) (G.1 m) (w512847 m) (L.w636601 m) hs j).congr_deriv
        (MvPolynomial.aeval_map_algebraMap K _ _).symm
  refine ⟨Z, w512847, fun j => ?_, (flow S.𝒰 K _ (fun m => w321856 D.c₀ D.e (T m) (Δ m) (Z m) 0) _ (δ.restrictScalars ℤ)
    {f | ∀ m, aeval (w321856 D.c₀ D.e (T m) (Δ m) (Z m) 0) f = 0} (fun a ha => w704127.w484959 δ (hK a ha))
    (fun j => w194181 (tr j) (.of_forall fun m => hasDerivAt_pi.1 (w875373 m).self_of_nhds j)) fun _ h => h).mono
      fun m hm f hf => ?_⟩
  · simp only [← ci]
    exact tr (w136914 j)
  · refine (hm _ (analyticAt_iff_eventually_differentiableAt.2 ((w875373 m).mono fun s h => h.differentiableAt)) rfl (w875373 m)
      (MvPolynomial.rename w136914 f) fun m => ?_).mono fun s h => ?_
    · rw [MvPolynomial.aeval_rename, ci, w486723, hf]
    · rwa [MvPolynomial.aeval_rename, ci] at h

end w228282.w642562.w231710
