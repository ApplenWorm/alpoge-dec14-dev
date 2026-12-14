import P.M57935

set_option autoImplicit false
noncomputable section
namespace w803620.w975758
open MvPolynomial IntermediateField w848704 Set w803620.v893965
variable {k : Type} [Field k] {N : ℕ}

theorem w501896 {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) (b : ℕ∞) (h : ∀ i ∈ s, (f i).encard ≤ b) : (⋃ i ∈ s, f i).encard ≤ s.encard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha _ ih =>
    rw [biUnion_insert, encard_insert_of_notMem ha, add_mul, one_mul, add_comm]
    exact (encard_union_le _ _).trans (add_le_add (h _ (mem_insert _ _)) (ih fun i hi => h i (mem_insert_of_mem _ hi)))

def w861963 (Z : Set (Fin N → k)) : Ideal (MvPolynomial (Fin N) k) := ⨅ x ∈ Z, RingHom.ker (eval x)
theorem w102101 {Z : Set (Fin N → k)} {P : MvPolynomial (Fin N) k} : P ∈ w861963 Z ↔ ∀ x ∈ Z, eval x P = 0 := by
  simp only [w861963, Ideal.mem_iInf, RingHom.mem_ker]
theorem w224796 {X Z : Set (Fin N → k)} (h : w508020 X Z) : (w861963 Z).IsPrime := by
  refine ⟨fun e => ?_, fun {A B} q => ?_⟩
  · obtain ⟨x, hx⟩ := h.2.1
    simpa using w102101.1 ((Ideal.eq_top_iff_one _).1 e) x hx
  · simpa only [w102101] using h.2.2 A B (w102101.1 q)
theorem w203500 {X Z : Set (Fin N → k)} (h : w508020 X Z) : (w861963 Z).height ≤ N := by
  have := Ideal.height_le_ringKrullDim_of_ne_top (w224796 h).ne_top
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact WithBot.coe_le_coe.1 this
theorem w403479 {X Z : Set (Fin N → k)} (h : w508020 X Z) : Z ⊆ X := by
  obtain ⟨T, rfl⟩ := h.1
  exact fun _ hx => hx.1
theorem w281881 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : v893965.v468098 δ X) : v893965.v468098 δ' X := c.imp fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩
theorem w339806 {δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : v893965.w685947 δ X) : v893965.w685947 δ' X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5⟩ := c
  refine ⟨L, inferInstance, inferInstance, ξ, fun i => if q : i.1 < δ then a ⟨i, q⟩ else 0, b, W, h1, fun i => ?_, h3.trans h, h4.trans (le_antisymm ?_ ?_), h5⟩
  · by_cases q : i.1 < δ
    · simpa only [q, dite_true] using (h2 _).trans h
    · simp [q]
  · refine adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨⟨i, i.2.trans_le h⟩, ?_⟩)
    simp only [i.2, dite_true]
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    by_cases q : i.1 < δ
    · simp only [q, dite_true]
      exact subset_adjoin k _ ⟨⟨i, q⟩, rfl⟩
    · simp only [q, dite_false, map_zero, zero_div]
      exact zero_mem _

theorem v777704 (μ : ℕ → ℕ) (Q : Set k → Prop)
    (comp : ∀ δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), v893965.v468098 δ X → ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ v893965.v468098 B Z)
    (w317477 : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), v893965.v468098 δ X → v893965.w685947 δ X → ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧
      ∀ x ∈ v893965.v566686 K X, eval x P = 0) (n : ℕ) : ∀ δ, ∃ B : ℕ, ∀ K, Q K → ∀ X : Set (Fin N → k), v893965.v468098 δ X → (∀ Z, w508020 X Z → (N : ℕ∞) < (w861963 Z).height + n) →
      ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ v893965.v566686 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, w508020 X Z ∧ ∃ e ≤ B, v893965.v468098 e Z ∧ ¬ v893965.w685947 (μ e) Z := by
  induction n with
  | zero =>
    intro δ
    obtain ⟨B, hB⟩ := comp δ
    refine ⟨B, fun K _ X c h => ?_⟩
    obtain ⟨𝒵, h1, h2, h3⟩ := hB X c
    refine ⟨𝒵, h1, fun x hx => h2.ge hx.1, fun Z w512847 => ((h Z (h3 Z w512847).1).not_ge ?_).elim⟩
    simpa using w203500 (h3 Z w512847).1
  | succ n ih =>
    intro δ
    obtain ⟨B₁, h₁⟩ := comp δ
    obtain ⟨B₂, h₂⟩ := w317477 (max B₁ (μ B₁))
    obtain ⟨B₃, h₃⟩ := ih (max B₁ B₂)
    refine ⟨B₁ * (B₃ + 1) + (B₁ + B₃), fun K hK X c h => ?_⟩
    obtain ⟨𝒵, w617143, w020316, w209388⟩ := h₁ X c
    have : ∀ Z ∈ 𝒵, ∃ 𝒴 : Set (Set (Fin N → k)), 𝒴.encard ≤ (B₃ + 1 : ℕ) ∧ v893965.v566686 K Z ⊆ ⋃₀ 𝒴 ∧
        ∀ Y ∈ 𝒴, w508020 X Y ∧ ∃ e ≤ B₁ + B₃, v893965.v468098 e Y ∧ ¬ v893965.w685947 (μ e) Y := fun Z w512847 => by
      obtain ⟨iZ, w519884⟩ := w209388 Z w512847
      by_cases q : v893965.w685947 (μ B₁) Z
      · obtain ⟨P, p1, ⟨x, hx, p2⟩, w042049⟩ := h₂ K hK Z (w281881 (le_max_left _ _) w519884) (w339806 (le_max_right _ _) q)
        obtain ⟨𝒴, w223984, y2, w501625⟩ := h₃ K hK {x ∈ Z | eval x P = 0} (by
          obtain ⟨T, hT, rfl⟩ := w519884
          refine ⟨insert P T, forall_mem_insert.2 ⟨p1.trans (le_max_right _ _), fun A hA => (hT A hA).trans (le_max_left _ _)⟩, Set.ext fun y => ?_⟩
          exact and_comm.trans (forall_mem_insert (P := fun A => eval y A = 0)).symm) fun Y iY => by
            have := w224796 iZ
            have := w224796 iY
            have lt : w861963 Z < w861963 Y := ⟨fun A hA => w102101.2 fun y hy => w102101.1 hA y (w403479 iY hy).1,
              fun le => p2 (w102101.1 (le (w102101.2 fun y hy => (w403479 iY hy).2)) x hx)⟩
            refine (h Z iZ).trans_le ?_
            rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
            exact add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime lt) le_rfl
        refine ⟨𝒴, w223984.trans (Nat.cast_le.2 B₃.le_succ), fun y hy => y2 ⟨⟨hy.1, w042049 y hy⟩, hy.2⟩, fun Y hY => ?_⟩
        obtain ⟨iY, e, he, w234395, w370372⟩ := w501625 Y hY
        refine ⟨⟨?_, iY.2⟩, e, he.trans (Nat.le_add_left _ _), w234395, w370372⟩
        obtain ⟨T, -, hT⟩ := w234395
        exact ⟨T, Set.ext fun y => ⟨fun hy => ⟨w403479 iZ (w403479 iY hy).1, hT.le hy⟩, fun hy => hT.ge hy.2⟩⟩
      · refine ⟨{Z}, by rw [encard_singleton]; exact Nat.one_le_cast.2 B₃.succ_pos, fun y hy => ⟨Z, rfl, hy.1⟩, ?_⟩
        rintro _ rfl
        exact ⟨iZ, B₁, Nat.le_add_right _ _, w519884, q⟩
    choose! f f1 f2 w207706 using this
    refine ⟨⋃ Z ∈ 𝒵, f Z, (w501896 (finite_of_encard_le_coe w617143) f _ f1).trans ?_, fun x hx => ?_, fun Y hY => ?_⟩
    · refine (mul_le_mul' w617143 le_rfl).trans ?_
      rw [← Nat.cast_mul]
      exact Nat.cast_le.2 (Nat.le_add_right _ _)
    · obtain ⟨Z, w512847, w526532⟩ := w020316.ge hx.1
      obtain ⟨Y, hY, w848998⟩ := f2 Z w512847 ⟨w526532, hx.2⟩
      exact ⟨Y, mem_biUnion w512847 hY, w848998⟩
    · obtain ⟨Z, w512847, hY⟩ := mem_iUnion₂.1 hY
      obtain ⟨iY, e, he, q⟩ := w207706 Z w512847 Y hY
      exact ⟨iY, e, he.trans (Nat.le_add_left _ _), q⟩

theorem w345944 : w803620.w681986 := by
  intro comp w317477 μ k _ _ _ N δ d
  obtain ⟨B, hB⟩ := v777704 μ (fun K => ∃ t : Set k, AlgebraicIndepOn ℚ id t ∧ ∃ K' : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K' ≤ d ∧ K = K') (comp k N)
    (fun δ => (w317477 k N δ d).imp fun B hB K ⟨t, ht, K', hK, e⟩ => e ▸ hB t ht K' hK) (N + 1) δ
  exact ⟨B, fun t ht K hK X c => hB K ⟨t, ht, K, hK, rfl⟩ X c fun Z _ => (Nat.cast_lt.2 N.lt_succ_self).trans_le le_add_self⟩

end w803620.w975758
