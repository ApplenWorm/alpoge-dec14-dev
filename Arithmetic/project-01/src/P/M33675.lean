import P.M96061
import P.M36615
import P.M48237
import P.M33829

open KaehlerDifferential
open scoped TensorProduct

namespace w439130.w733592.w406535

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem w001718 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : w628129 k (x * y) = w628129 k x + w628129 k y := by
  simp only [w628129, Derivation.leibniz, smul_add, smul_smul, mul_inv]
  have h1 : x⁻¹ * y⁻¹ * x = y⁻¹ := by field_simp
  have h2 : x⁻¹ * y⁻¹ * y = x⁻¹ := by field_simp
  rw [h1, h2, add_comm]

variable (k) in
noncomputable def v908891 (l : L → ℚ) (y : L) : Ω[L⁄k] × L := (w628129 k y, (l y : L))

variable {O : ValuationSubring L} {l : L → ℚ}

theorem w706672 [CharZero L] (hl : w030926 O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    v908891 k l (x * y) = v908891 k l x + v908891 k l y := by
  ext
  · simp [v908891, w001718 hx hy]
  · simp [v908891, hl.1 x y hx hy]

theorem w442823 (hl : w030926 O l) : v908891 k l (1 : L) = 0 := by
  ext
  · simp [v908891, w628129]
  · simp [v908891, hl.2 1 (by simp)]

theorem w039874 [CharZero L] (hl : w030926 O l) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    v908891 k l (x / y) = v908891 k l x - v908891 k l y := by
  have h := w706672 (k := k) hl (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  rw [h, add_sub_cancel_right]

theorem w116645 [CharZero L] (hl : w030926 O l) (s : Multiset L) (hs : ∀ x ∈ s, x ≠ 0) :
    v908891 k l s.prod = (s.map (v908891 k l)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [w442823 hl]
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have hp : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => hs' 0 h rfl
    rw [Multiset.prod_cons, w706672 hl ha hp, ih hs', Multiset.map_cons, Multiset.sum_cons]

theorem v270690 {u s b : L} (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) :
    v908891 k l u = (s / u) • v908891 k l s + (b / u) • v908891 k l b +
      (0, (l u : L) - s / u * l s - b / u * l b) := by
  ext
  · simp only [v908891, w628129, Prod.fst_add, Prod.smul_fst, smul_smul, add_zero]
    rw [h, Derivation.map_add, smul_add, ← h]
    congr 2 <;> field_simp
  · simp only [v908891, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

theorem v495018 [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L)]
  exact hk _

theorem w388799 [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : w030926 O l) {x u : L}
    (hx : x ≠ 0) (hu : u ≠ 0) (hxu : O.valuation x ≤ O.valuation u) :
    O.valuation (x / u * ((l u : L) - l x)) < 1 := by
  rcases lt_or_eq_of_le hxu with hlt | heq
  · have hq : O.valuation ((l u : L) - l x) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]
      exact O.sub_mem (v495018 hk _) (v495018 hk _)
    have hd : O.valuation (x / u) < 1 := by
      rw [map_div₀]
      exact (div_lt_one₀ ((Valuation.pos_iff _).2 hu)).2 hlt
    rw [map_mul]
    exact mul_lt_of_lt_of_le_one hd hq
  · have h1 : O.valuation (u / x) = 1 := by
      rw [map_div₀, heq, div_self]
      simpa using hu
    have h2 : l u = l x := by
      have := hl.1 x (u / x) hx (div_ne_zero hu hx)
      rw [mul_div_cancel₀ u hx, hl.2 _ h1, add_zero] at this
      exact this
    simp [h2]

theorem w805402 [CharZero k] (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : w030926 O l) {u s b : L}
    (hu : u ≠ 0) (hs : s ≠ 0) (hb : b ≠ 0) (h : u = s + b) (w905690 : O.valuation s ≤ O.valuation u) :
    O.valuation ((l u : L) - s / u * l s - b / u * l b) < 1 := by
  have hbu : O.valuation b ≤ O.valuation u := by
    have : b = u - s := by rw [h]; ring
    rw [this]
    exact (Valuation.map_sub _ _ _).trans (max_le le_rfl w905690)
  have h1 : s / u + b / u = 1 := by rw [← add_div, ← h, div_self hu]
  have h2 : (l u : L) - s / u * l s - b / u * l b =
      s / u * ((l u : L) - l s) + b / u * ((l u : L) - l b) := by
    linear_combination (-(l u : L)) * h1
  rw [h2]
  exact Valuation.map_add_lt _ (w388799 hk hl hs hu w905690) (w388799 hk hl hb hu hbu)

theorem w591109 [CharZero k] (E : IntermediateField k L) (t : L) (ht : Transcendental E t) :
    ∃ π : Ω[L⁄k] →ₗ[L] L, (∀ y ∈ E, π (D k L y) = 0) ∧ π (D k L t) = 1 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  set F := IntermediateField.adjoin E {t}
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  set t' : F := ⟨t, IntermediateField.mem_adjoin_simple_self E t⟩
  have hD : D E F t' ≠ 0 := w168639 E L t ht
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual F Ω[F⁄E], φ (D E F t') ≠ 0 := by
    by_contra! h
    exact hD ((Module.forall_dual_apply_eq_zero_iff F _).1 h)
  set w143137 : Module.Dual F Ω[F⁄E] := (φ (D E F t'))⁻¹ • φ
  have hφ1 : w143137 (D E F t') = 1 := by simp [w143137, hφ]
  set g : L ⊗[F] Ω[F⁄E] →ₗ[L] L := w143137.baseChange L
  have hg : g (1 ⊗ₜ D E F t') = 1 := by simp [g, hφ1]
  set f := KaehlerDifferential.mapBaseChange E F L
  obtain ⟨f', hf'⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (w632487 E F L))
  refine ⟨(g ∘ₗ f') ∘ₗ KaehlerDifferential.map k E L L, fun y hy => ?_, ?_⟩
  · have : D E L y = 0 := by
      rw [show y = algebraMap E L ⟨y, hy⟩ from rfl]
      exact (D E L).map_algebraMap _
    simp [KaehlerDifferential.map_D, this]
  · have hft : f (1 ⊗ₜ D E F t') = D E L t := by
      simp [f, KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.map_D, t']
    have : f' (D E L t) = 1 ⊗ₜ D E F t' := by
      rw [← hft, ← LinearMap.comp_apply, hf', LinearMap.id_apply]
    simp [KaehlerDifferential.map_D, this, hg]

variable (k) in
noncomputable def v209279 (l : L → ℚ) (π : Ω[L⁄k] →ₗ[L] L) (s : L) :
    (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L :=
  LinearMap.id - LinearMap.smulRight (s • (π ∘ₗ LinearMap.fst L _ L)) (v908891 k l s)

theorem w575752 (π : Ω[L⁄k] →ₗ[L] L) (s : L) (x : Ω[L⁄k] × L) :
    v209279 k l π s x = x - (s * π x.1) • v908891 k l s := by
  simp [v209279]

theorem w626110 (E : IntermediateField k L) {y : L} (hy : y ∈ E) (hy0 : y ≠ 0) :
    v908891 k l y ∈ w756942 k O l E :=
  Submodule.subset_span (Or.inl ⟨y, ⟨hy, hy0⟩, rfl⟩)

theorem w750850 {c : L} (E : Set L) (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ w756942 k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

end w439130.w733592.w406535

namespace w439130.w733592

open w406535

theorem w895268 : w401509 := by
  intro k L _ _ _ _ O l E _ t T hk hl ht hT
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨π, w346278, w628411⟩ := w591109 E t ht
  have hf : ∀ z : L, ∃ (c : E) (P Q : Multiset E), z ∈ T → z ≠ 0 → c ≠ 0 ∧
      z = algebraMap E L c * (P.map fun a => t - algebraMap E L a).prod /
        (Q.map fun a => t - algebraMap E L a).prod := by
    intro z
    by_cases h : z ∈ T ∧ z ≠ 0
    · obtain ⟨c, P, Q, hc, hz⟩ := w188078 E L t z (hT z h.1) h.2
      exact ⟨c, P, Q, fun _ _ => ⟨hc, hz⟩⟩
    · exact ⟨1, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c P Q w221990 using hf
  set A : Multiset E := ∑ z ∈ T, (P z + Q z)
  obtain ⟨a0, ha0⟩ : ∃ a0 : E, ∀ a ∈ A,
      O.valuation (t - algebraMap E L a0) ≤ O.valuation (t - algebraMap E L a) := by
    by_cases w713276 : A.toFinset.Nonempty
    · obtain ⟨a0, -, h⟩ := A.toFinset.exists_min_image
        (fun a : E => O.valuation (t - algebraMap E L a)) w713276
      exact ⟨a0, fun a ha => h a (Multiset.mem_toFinset.2 ha)⟩
    · exact ⟨0, fun a ha => absurd ⟨a, Multiset.mem_toFinset.2 ha⟩ w713276⟩
  have w713276 : ∀ a : E, t - algebraMap E L a ≠ 0 := fun a h =>
    ht (by rw [sub_eq_zero.1 h]; exact isAlgebraic_algebraMap a)
  set s : L := t - algebraMap E L a0 with hs
  have hs0 : s ≠ 0 := w713276 a0
  have w606562 : ∀ y ∈ E, π (w628129 k y) = 0 := fun y hy => by simp [w628129, w346278 y hy]
  have w925751 : π (w628129 k s) = s⁻¹ := by
    simp [w628129, hs, w628411, w346278 _ a0.2]
  have hfix : ∀ y ∈ E, v209279 k l π s (v908891 k l y) = v908891 k l y := fun y hy => by
    simp [w575752, v908891, w606562 y hy]
  have w830639 : ∀ μ : L, v209279 k l π s ((0 : Ω[L⁄k]), μ) = (0, μ) := fun μ => by
    simp [w575752]
  have w225853 : v209279 k l π s (v908891 k l s) = 0 := by
    simp [w575752, v908891, w925751, hs0]
  have hfac : ∀ a ∈ A, v209279 k l π s (v908891 k l (t - algebraMap E L a)) ∈ w756942 k O l E := by
    intro a ha
    by_cases w824370 : a = a0
    · rw [w824370, ← hs, w225853]
      exact zero_mem _
    set u := t - algebraMap E L a
    set b : L := algebraMap E L a0 - algebraMap E L a
    have w639603 : b ∈ E := E.sub_mem a0.2 a.2
    have w055743 : b ≠ 0 := fun h => w824370 (by
      have := sub_eq_zero.1 h
      exact ((algebraMap E L).injective this).symm)
    have hu : u = s + b := by simp only [u, s, b]; ring
    rw [v270690 (w713276 a) hs0 w055743 hu, map_add, map_add, map_smul, map_smul, w225853, smul_zero,
      zero_add, hfix b w639603, w830639]
    have w905690 := ha0 a ha
    have hbu : O.valuation (b / u) ≤ 1 := by
      have : b = u - s := by rw [hu]; ring
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 (w713276 a)), this]
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl w905690)
    refine add_mem ?_ (w750850 _ (w805402 hk hl (w713276 a) hs0 w055743 hu w905690))
    exact Submodule.smul_mem _ (⟨b / u, (O.valuation_le_one_iff _).1 hbu⟩ : O)
      (w626110 E w639603 w055743)
  refine ⟨v209279 k l π s, fun y hy c => ?_, fun z w650175 w333658 => ?_⟩
  · simp [w575752, w346278 y hy]
  · obtain ⟨hc, hz⟩ := w221990 z w650175 w333658
    show v209279 k l π s (v908891 k l z) ∈ _
    have hmem : ∀ R : Multiset E, R ≤ A →
        v209279 k l π s (v908891 k l (R.map fun a => t - algebraMap E L a).prod) ∈
          w756942 k O l E := by
      intro R hR
      have w221876 : ∀ x ∈ R.map fun a => t - algebraMap E L a, x ≠ 0 := by
        intro x hx
        obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
        exact w713276 a
      rw [w116645 hl _ w221876, map_multiset_sum, Multiset.map_map, Multiset.map_map]
      exact multiset_sum_mem _ fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact hfac a (Multiset.mem_of_le hR ha)
    have w338755 : P z + Q z ≤ A :=
      Finset.single_le_sum (f := fun z => P z + Q z) (fun _ _ => by simp) w650175
    have w239323 : P z ≤ A := (Multiset.le_add_right _ _).trans w338755
    have w556976 : Q z ≤ A := (Multiset.le_add_left _ _).trans w338755
    have hc0 : algebraMap E L (c z) ≠ 0 := (map_ne_zero _).2 hc
    have hn : ∀ R : Multiset E, (R.map fun a => t - algebraMap E L a).prod ≠ 0 := fun R =>
      Multiset.prod_ne_zero fun h => by
        obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 h
        exact w713276 a ha
    rw [hz, w039874 hl (mul_ne_zero hc0 (hn _)) (hn _), w706672 hl hc0 (hn _), map_sub, map_add,
      hfix (algebraMap E L (c z)) (c z).2]
    exact sub_mem (add_mem (w626110 E (c z).2 hc0) (hmem _ w239323)) (hmem _ w556976)

end w439130.w733592
