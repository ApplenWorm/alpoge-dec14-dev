import P.M55184
import P.M31695
import P.M18030
import P.M15912
import P.M11620
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w984655 (g r M : ℕ) : ∃ (m : ℕ) (I : w611616 g r M m), ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : w247873 g r M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (w247873 g r M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 w911673 h7 w376869 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem w764360 {A : ℝ} (h : 2 ≤ A) : ∃ a : ℕ, 2 ≤ a ∧ A ≤ a ∧ ∀ e N : ℕ, N ≤ a ^ e → (N : ℝ) ≤ A ^ (2 * e) := by
  have a1 := Nat.le_ceil A
  have a2 := Nat.ceil_lt_add_one (by linarith : 0 ≤ A)
  refine ⟨⌈A⌉₊, by exact_mod_cast h.trans a1, a1, fun e N hN => ?_⟩
  rw [pow_mul]
  exact le_trans (by exact_mod_cast hN) (pow_le_pow_left₀ (Nat.cast_nonneg _) (by nlinarith : (⌈A⌉₊ : ℝ) ≤ A ^ 2) e)
theorem w671204 {h A : ℝ} {a n w P : ℕ} (h0 : 0 ≤ h) (A2 : 2 ≤ A) (a1 : A ≤ a) (hP : 2 * a * (n * w) < P) :
    n * (w * (h + 1) / P) ≤ h / A / 2 + 1 := by
  have p1 : (2 * a * (n * w) : ℝ) < P := by exact_mod_cast hP
  have w851052 : (0 : ℝ) ≤ n * w := by positivity
  have p2 : 2 * A * (n * w) ≤ P := by nlinarith
  have P0 : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) p1
  have e : h / A / 2 + 1 = (h + 2 * A) / (2 * A) := by field_simp
  rw [e, ← mul_div_assoc, div_le_div_iff₀ P0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ h + 1), mul_nonneg P0.le (by linarith : 0 ≤ 2 * A - 1)]

section
variable {k : w870640} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {t t' H : ℝ} {x y : k} {w w' : ℕ}
theorem w322135 (h : w654877 k P t) (e : ∀ O, Q O → P O) (ht : t ≤ t') : w654877 k Q t' := fun S hS =>
  (h S fun v w573381 => let ⟨O, a, b⟩ := hS v w573381; ⟨O, e O a, b⟩).trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
theorem w883993 (ht : 0 ≤ t) (h : ∀ O, ¬ P O) : w654877 k P t := fun S hS => by
  rw [Finset.eq_empty_of_forall_notMem fun v w573381 => let ⟨O, a, _⟩ := hS v w573381; h O a, Finset.sum_empty]; positivity
theorem w552000 {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
def w448691 (H : ℝ) (x : k) (w : ℕ) : Prop := (Module.finrank ℚ k : ℝ) ≤ H ∧ Height.logHeight₁ x ≤ w * H
theorem w448691.mono (h : w448691 H x w) (e : w ≤ w') : w448691 H x w' :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 e) ((Nat.cast_nonneg _).trans h.1))⟩
theorem w448691.v156897 (h : w448691 H x w) (e : Height.logHeight₁ y = 0) (w' : ℕ) : w448691 H y w' :=
  ⟨h.1, e ▸ mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.1)⟩
theorem w448691.mul (h : w448691 H x w) (h' : w448691 H y w') : w448691 H (x * y) (w + w') :=
  ⟨h.1, (Height.logHeight₁_mul_le _ _).trans (by push_cast; linarith [h.2, h'.2])⟩
theorem w448691.v308409 (h : w448691 H x w) : w448691 H x⁻¹ w := ⟨h.1, (Height.logHeight₁_inv x).trans_le h.2⟩
theorem w448691.v964276 (h : w448691 H x w) (h' : w448691 H y w') : w448691 H (x / y) (w + w') := div_eq_mul_inv x y ▸ h.mul h'.v308409
theorem w448691.pow (h : w448691 H x w) (n : ℕ) : w448691 H (x ^ n) (n * w) := ⟨h.1, by
  rw [Height.logHeight₁_pow, Nat.cast_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩
theorem w448691.v121055 (h : w448691 H x w) (h' : w448691 H y w') : w448691 H (x - y) (w + w' + 1) := ⟨h.1, by
  have a := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at a
  have w079641 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)) w079641
  push_cast; linarith [h.1, h.2, h'.2]⟩
theorem w448691.v227210 {ι : Type} (h : w448691 H x w) (s : Finset ι) {f : ι → k} (hf : ∀ i, w448691 H (f i) 1) : w448691 H (∏ i ∈ s, f i) s.card :=
  ⟨h.1, by simpa using (Height.logHeight₁_prod_le s f).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => (hf i).2)⟩
theorem w126813 {κ : Type} [Fintype κ] (y : κ → k) : ∃ H, (∀ i, w448691 H (y i) 1) ∧
    ∀ (m w : ℕ) (ξ : Fin m → k), (∀ i, w448691 H (ξ i) w) → ht ξ ≤ (m * w : ℕ) * (ht y + 1) := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have s : ∀ i, Height.logHeight₁ (y i) ≤ ∑ i, Height.logHeight₁ (y i) := fun i => Finset.single_le_sum
    (f := fun i => Height.logHeight₁ (y i)) (fun _ _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ i)
  refine ⟨∑ i, Height.logHeight₁ (y i) + Module.finrank ℚ k, fun i => ⟨?_, ?_⟩, fun m w ξ h => ?_⟩
  · linarith [s i, Height.zero_le_logHeight₁ (y i)]
  · push_cast; linarith [s i]
  · rw [ht, ht, div_add_one d.ne', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (h i).2).trans_eq ?_) d.le
    simp [mul_assoc]
theorem w506856 (h0 : v019152) (σ : ℂ ≃+* ℂ) (e : σ x = y) : Height.logHeight₁ y = Height.logHeight₁ x := by
  have d : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have w353116 : ∀ x : k, w958879 ![(x : ℂ), 1] = Height.logHeight₁ x / Module.finrank ℚ k := fun x =>
    ((h0.1 _ _).1 _ ⟨k, inferInstance, ![x, 1], 1, one_ne_zero, fun e => one_ne_zero (congrFun e 1),
      fun i => by fin_cases i <;> simp, by rw [← Height.logHeight₁_eq_logHeight, div_mul_cancel₀ _ d]⟩).1
  have := (h0.1 _ ![(x : ℂ), 1]).2.2.1 σ
  rw [show (fun i => σ (![(x : ℂ), 1] i)) = ![(y : ℂ), 1] from funext fun i => by fin_cases i <;> simp [e], w353116, w353116] at this
  exact (div_left_inj' d).1 this
omit [NumberField k] in
theorem w118672 {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) :
    (O.valuation.comap (algebraMap k ℂ)).IsEquiv (O'.valuation.comap (algebraMap k ℂ)) :=
  w172774 _ _ fun a => by rw [← ValuationSubring.mem_comap, ← e, ValuationSubring.mem_comap]
omit [NumberField k] in
theorem w362644 {O O' : ValuationSubring ℂ} (e : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ))
    (h : O.valuation (M : ℂ) = 1) : O'.valuation (M : ℂ) = 1 := by
  simpa using (w118672 e).eq_one_iff_eq_one (x := (M : k)).1 (by simpa using h)
theorem w734749 {O : ValuationSubring ℂ} {p : ℕ} (pp : p.Prime) (vp : O.valuation (p : ℂ) < 1) : ∃ π : k, π ≠ 0 ∧
    O.valuation (π : ℂ) < 1 ∧ (∀ x : k, O.valuation (x : ℂ) < 1 → O.valuation (x : ℂ) ≤ O.valuation (π : ℂ)) ∧
    ∀ x : k, x ≠ 0 → ∃ b : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ b := by
  obtain ⟨π, w837908, w553975, w382937, ord⟩ := w810138.w527224.w456837.w405995 _ (Nat.cast_ne_zero.2 pp.ne_zero)
    ((w810138.w527224.w456837.w559312 (algebraMap k ℂ) O (p : k)).2 (by simpa using vp))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ a : ℕ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := fun x h x0 => by
    obtain ⟨a, e⟩ := ord x h x0
    rw [← map_pow] at e
    have := le_antisymm ((w810138.w527224.w456837.w042375 _ O _ _).1 e.le) ((w810138.w527224.w456837.w042375 _ O _ _).1 e.ge)
    rw [map_pow, map_pow] at this
    exact ⟨a, this⟩
  refine ⟨π, w837908, (w810138.w527224.w456837.w559312 _ O _).1 w553975, fun x h => (w810138.w527224.w456837.w042375 _ O x π).1
    (w382937 _ ((w810138.w527224.w456837.w559312 _ O _).2 h)), fun x x0 => ?_⟩
  rcases (O.comap (algebraMap k ℂ)).mem_or_inv_mem x with h | h
  · obtain ⟨a, e⟩ := key x h x0
    exact ⟨a, by rw [e, _root_.zpow_natCast]⟩
  · obtain ⟨a, e⟩ := key _ h (inv_ne_zero x0)
    refine ⟨-a, ?_⟩
    rw [_root_.zpow_neg, _root_.zpow_natCast, ← e, ← map_inv₀]; simp
end

theorem w318180 : w886607 (w941953 r) := fun S h => by
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem w748833 (w123711 : w486896) (l : w326116) {γ : w467740 (g + r)} (h : w419489 γ) (𝔲 : Sub r) {T T₁ : w300491 (g + r)} (hT : T ∈ w982834 g r)
    (e : T₁ ∈ w228282.v460018 (v482476 g 𝔲) T) : v089970 γ.1 T₁ ∈ w228282.v460018 (v482476 g 𝔲) (v089970 γ.1 T) :=
  ((w120770 w123711 l h ((l.w207139 g r _ ((l.w051665 g r).2.2.1 γ h).1).2.1 𝔲)).2.2 T hT).2.2.1 ▸ Set.mem_image_of_mem _ e
theorem w558270 (l : w326116) {𝔲 : Sub r} (hu : w886607 𝔲) {p T : w300491 (g + r)} (hp : p ∈ w982834 g r) (h : T ∈ w228282.v460018 (v482476 g 𝔲) p) :
    w240665 𝔲 T = w240665 𝔲 p := by
  have a := (((l.w556812 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.w556812 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.w784722.1 (w208748 le_sup_right p h)
  have b' := b.w784722.1 (w208748 le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  exact le_antisymm (sup_le (a'.w731507 l) le_sup_right) (sup_le (b'.w731507 l) le_sup_right)
theorem w383961 (w123711 : w486896) (l : w326116) {X X' : ℝ} {T T₁ : w300491 (g + r)} (hT : T ∈ w982834 g r)
    (e : T₁ ∈ w228282.v460018 (v482476 g (w941953 r)) T) (h : w908730 X T₁) (hX : X ≤ X') : w908730 X' T := by
  obtain ⟨γ, N, h1, h2, h3⟩ := h
  refine ⟨γ, N, h1, h2.trans hX, ?_⟩
  have e' := w748833 w123711 l h1 _ hT e
  have m := w893910 w123711 l h1 hT
  generalize v089970 γ.1 T = p at e' m
  generalize v089970 γ.1 T₁ = p₁ at e' h3
  have w694113 := w558270 l w318180 m e'
  rw [(((l.w556812 g r).2.2 p m).2.2.2.2.2 _ w318180).2.2.2] at e'
  obtain ⟨S, hS, rfl⟩ := e'
  have w419095 : S.IsSymm := by
    clear h3 w694113
    induction hS using Submodule.span_induction with
    | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (w318180 A hA).map _
    | zero => exact isSymm_zero
    | add x y _ _ a b => exact a.add b
    | smul c x _ a => exact a.smul c
  obtain ⟨-, s, -, e⟩ := (l.w176739 g r).1 p m
  obtain ⟨-, e1, e2, -⟩ := (l.w176739 g r).2.1 (v918804 p) m.2 (w340883 p) _ (s.add w419095)
  rw [← e S] at e1 e2
  unfold v468098 at h3 ⊢
  rwa [e1, e2, w694113] at h3
theorem w473678 (w123711 : w486896) (l : w326116) (g r : ℕ) : ∃ N : ℕ, ∀ (𝔲 : Sub r) (γ : w467740 (g + r)) (X : ℝ), w419489 γ → N ≤ X →
    ∀ T ∈ w982834 g r, w775760 𝔲 X T (v089970 γ.1 T) := by
  obtain ⟨𝔭, p1, p2⟩ := (l.w556812 g r).2.1
  obtain ⟨𝔥, hh⟩ := (l.w055765 g r g r).2.2.2 𝔭 ⊥ 𝔭 (fun A => (p1 A).1) bot_le (fun A _ =>
    (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => by
      rw [(LieSubalgebra.mem_bot _).1 hy, lie_zero]; exact zero_mem _) le_rfl
  obtain ⟨N, hN⟩ := (l.w269173 (g + g) (r + r)).1 𝔥
  refine ⟨N, fun 𝔲 γ X hγ hX T hT => ?_⟩
  obtain ⟨δ, d1, -, d2⟩ := (l.w055765 g r g r).2.1 1 γ (fun j => one_mulVec _) hγ
  simp only [v834731] at d2
  obtain ⟨w643958, w391106⟩ := w648601 (g := g + g) (r := r + r) w123711 δ 𝔥
  obtain ⟨s1, -, w624511⟩ := w120770 w123711 l d1 w391106
  have a0 : w228282.w668408 𝔥 (w228578 T T) := (hh _).2 ⟨T, T, rfl, (p2 T hT).1, (p2 T hT).1, w529582 _ hT⟩
  obtain ⟨-, a1, a2, -⟩ := w624511 _ a0.1
  refine ⟨w643958, N, hX, d2 T hT T hT ▸ a1 a0, s1 N hN, fun T₀ h₀ T'' _ h => ?_⟩
  obtain ⟨Y, w223984, y2⟩ := a2.ge ((a1 a0).w784722.2 h)
  obtain ⟨S, S', rfl, w747348, w583709, w462446⟩ := (hh _).1 (a0.w784722.1 w223984)
  rw [d2 S w747348.1 S' w583709.1] at y2
  have c := fun j => (w686566 j S (v089970 γ.1 S')).symm.trans ((congrArg (fun A => A.submatrix (w899098 j) (w899098 j)) y2).trans
    (w686566 j T₀ T''))
  obtain rfl : S = T₀ := c false
  obtain rfl : v089970 γ.1 S' = T'' := c true
  refine ((w120770 w123711 l hγ (w905032 w123711 l hγ 𝔲 hT)).2.2 T hT).2.2.1.le (Set.mem_image_of_mem _ ⟨w583709.1, ?_⟩)
  rw [← sub_add_sub_cancel _ (w779923 S)]
  exact add_mem (w819045 bot_le w462446.2) (w819045 le_sup_right h₀.2)
theorem w933852 (r : ℕ) : ∃ w733006 : w570889 r → ℕ, w733006 none = 0 ∧ ∀ o, (w733006 o : ℚ) = v821038 o ⬝ᵥ v821038 o ∧ w733006 o ≤ r ∧ (o ≠ none → 0 < w733006 o) := by
  refine ⟨fun o => o.elim 0 fun p => (Finset.univ.filter fun j => j = p.1.1 ∨ j = p.1.2).card, rfl, ?_⟩
  rintro (_ | p)
  · simp [v821038, dotProduct]
  refine ⟨?_, (Finset.card_filter_le _ _).trans (by simp), fun _ => Finset.card_pos.2 ⟨p.1.1, by simp⟩⟩
  simp only [Option.elim, v821038, dotProduct, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
end w228282.w642562.w172155
