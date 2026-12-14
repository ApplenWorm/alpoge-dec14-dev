import P.M33989
import P.M25015
import P.M27806
set_option autoImplicit false

noncomputable section
namespace w258468.w042239.W
open MvPolynomial IntermediateField Set Module w258468.W
open w803620 (w161820 w392597 ht w414510 w942054 w549013 w017923)
open w955610 (Over)
open Fintype (card)
open scoped Classical
theorem w992543 {a R W B : ℕ → ℕ} (ha : ∀ s, a s ≤ E (100 ^ 1) s) (hR : ∀ s, R s ≤ E (100 ^ 1) s) (hW : ∀ s, W s ≤ E (100 ^ 1) s) (hB : ∀ s, B s ≤ E (100 ^ 5) s) (s : ℕ) :
    ∃ c₁ s₁ s₂ s₃ s₄, (s + 2 + a s) * (a s + 1) = c₁ ∧ s * c₁ + s = s₁ ∧ s + 2 + a s + R s₁ = s₂ ∧ s * (c₁ * (W s₂ + 1)) + s = s₃ ∧ W s₂ + s₃ + R s₃ + 1 = s₄ ∧ B s₄ ≤ E (100 ^ 6) s := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have w747348 : w488775 7 100 s (a s) := w488775.mono (ha s)
  have n1 : w488775 7 102 s (s + 2 + a s) := .add (.v639272 .v570375) w747348.mono
  have c1 : w488775 7 103 s ((s + 2 + a s) * (a s + 1)) := .mul n1 (.v639272 w747348.mono)
  generalize (s + 2 + a s) * (a s + 1) = c₁ at c1 ⊢
  have s1 : w488775 7 105 s (s * c₁ + s) := .add (.mul .v570375 c1) .v570375
  have r1 : w488775 7 205 s (R (s * c₁ + s)) := w488775.mono (w488775.v987712 (hR _) s1)
  have s2 : w488775 7 206 s (s + 2 + a s + R (s * c₁ + s)) := .add n1.mono r1
  generalize s + 2 + a s + R (s * c₁ + s) = s₂ at s2 ⊢
  have w : w488775 7 306 s (W s₂) := w488775.mono (w488775.v987712 (hW _) s2)
  have w624511 : w488775 7 310 s (s * (c₁ * (W s₂ + 1)) + s) := .add (.mul .v570375 (.mul c1.mono (.v639272 w))) .v570375
  generalize s * (c₁ * (W s₂ + 1)) + s = s₃ at w624511 ⊢
  have w080042 : w488775 7 410 s (R s₃) := w488775.mono (w488775.v987712 (hR _) w624511)
  have w886459 : w488775 7 413 s (W s₂ + s₃ + R s₃ + 1) := .v639272 (.add (.add w.mono w624511.mono) w080042.mono)
  exact w488775.mono (w488775.v987712 (hB _) w886459)
section
variable {k K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K}
theorem w170323 {s s' l c : ℕ} {z : ι → K} {x : κ → K} {u : K} (h : w626960 D s l z u) (d : w806956 k z c x) (c0 : 0 < c) (e : s * c ≤ s') : ∃ u', w626960 D s' (l * c) x u' := by
  obtain ⟨w702372, u0, w884060, v⟩ := h
  obtain ⟨φ, w425015, hφ⟩ := d
  refine ⟨φ * u ^ c, Nat.mul_pos w702372 c0, mul_ne_zero w425015 (pow_ne_zero _ u0), w038827.w113447 w884060 φ c fun O o => ?_, fun j w271445 => ?_⟩
  · rw [inv_pow, mul_inv_le_iff₀ (pow_pos (w414510 z O) c), mul_comm, le_mul_inv_iff₀ (w414510 x O)]
    exact hφ O o
  · rw [mul_assoc]
    refine (v _ (Nat.mul_pos c0 w271445)).trans (Nat.pow_le_pow_left ?_ _)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ e
theorem w015032 {n s : ℕ} {z : Fin (n + 1) → K} (w131407 : n ≤ s) (tb : IsTranscendenceBasis k (z ∘ Fin.succ)) (top : adjoin k (range z) = ⊤) {P : MvPolynomial (Fin (n + 1)) k} (P0 : P ≠ 0)
    (Ps : P.totalDegree ≤ s) (w495851 : aeval z P = 0) : w258468.W.w811387 k s (z ∘ Fin.succ) (z 0) ∅ := by
  have t : adjoin k (insert (z 0) (range (z ∘ Fin.succ))) = ⊤ := (congrArg (adjoin k) (Fin.range_fin_succ z).symm).trans top
  obtain ⟨f, φ, w425015, h⟩ := hyp tb.1 t P0 Ps w495851
  refine ⟨w131407, tb, t, f, Nat.zero_le _, Finset.notMem_empty _, fun τ m => ⟨φ, w425015, fun O o => ?_⟩⟩
  obtain rfl : τ = z 0 := (Finset.mem_insert.1 m).resolve_right (Finset.notMem_empty _)
  obtain ⟨a, b⟩ := h O _ fun q e => w038827.v176317 o (z ∘ Fin.succ) e
  obtain ⟨β, rfl | ⟨i, rfl⟩, -, e⟩ := w549013 ![z 0] O
  · rwa [← e, map_one, mul_one]
  · rwa [← e, Matrix.cons_val_fin_one]
theorem w566256 (w939172 : w358022) [CharZero k] {n B : ℕ} (z : Fin (n + 1) → K) (Ξ : Finset K) (h : ∀ ξ ∈ Ξ, w806956 k (z ∘ Fin.succ) B ![ξ]) : ∃ (ι : Type) (_ : Fintype ι) (ξ : ι → K),
    card ι = n + 2 + Ξ.card ∧ 1 ∈ range ξ ∧ range z ⊆ range ξ ∧ (Ξ : Set K) ⊆ range ξ ∧ w806956 k z (card ι * (B + 1)) ξ := by
  refine ⟨Option (Fin (n + 1)) ⊕ Ξ, inferInstance, Sum.elim (·.elim 1 z) Subtype.val, by simp, ⟨.inl none, rfl⟩, range_subset_iff.2 fun i => ⟨.inl (some i), rfl⟩,
    fun a m => ⟨.inr ⟨a, m⟩, rfl⟩, ((w939172 k K _ _ z _ (B + 1) 0).2.2.1 fun i => ?_).1⟩
  have o : ∀ a ∈ insert 1 (range z), w806956 k z (B + 1) ![a] := fun a m =>
    ((w939172 k K _ _ z ![a] 1 (B + 1)).2.1 ((w939172 k K _ _ z ![a] 0 0).1 (range_subset_iff.2 fun i => by rwa [Matrix.cons_val_fin_one]))).1 (Nat.le_add_left 1 B)
  rcases i with (_ | i) | ⟨a, m⟩
  · exact o _ (.inl rfl)
  · exact o _ (.inr ⟨i, rfl⟩)
  · exact ((w939172 k K _ _ z ![a] (1 * B) (B + 1)).2.1 (((w939172 k K _ _ z (z ∘ Fin.succ) 1 B).2.1 ((w939172 k K _ _ z _ 0 0).1
      ((range_comp_subset_range _ z).trans (subset_insert _ _)))).2.2 _ _ (h a m))).1 (by omega)
end
theorem w493969 (w939172 : w258468.W.w358022) (w147498 : w258468.W.w108480) (w359568 : w258468.W.w342995) (w368114 : w258468.W.w032088) (core : w258468.W.w811879) : w258468.W.w038654 := by
  obtain ⟨a, w925231, ha⟩ := w147498
  obtain ⟨R, w595790, hR⟩ := w359568
  obtain ⟨W, w188202, hW⟩ := w368114
  obtain ⟨B, w490702, hB⟩ := core
  refine ⟨_, fun _ => le_rfl, ?_⟩
  rintro s K _ _ - n w131407 z D l u n0 w357546 top ⟨P, P0, Ps, w495851⟩ v w733006
  obtain ⟨c₁, s₁, s₂, s₃, s₄, e1, e2, w694113, w033666, w574061, fin⟩ := w992543 w925231 w595790 w188202 w490702 s
  obtain ⟨Ξ, w646064, w517936, w321856⟩ := ha s n ℂ K _ _ _ (w015032 w131407 w357546.tb top P0 Ps w495851)
  obtain ⟨ι, _, ξ, w301920, w802905, w083781, w156612, d1⟩ := w566256 w939172 z Ξ w517936
  have c0 : 0 < c₁ := e1 ▸ Nat.mul_pos (by omega) (Nat.succ_pos _)
  have cn : card (Fin n) ≤ s := (Fintype.card_fin n).trans_le w131407
  replace d1 : w806956 ℂ z c₁ ξ := ((w939172 ℂ K _ _ z ξ _ c₁).2.1 d1).1 (e1 ▸ Nat.mul_le_mul_right _ (by omega))
  have w504903 : ∀ {T : Set K}, range z ⊆ T → adjoin ℂ T = ⊤ := fun h => top_le_iff.1 (top.ge.trans (adjoin.mono _ _ _ h))
  obtain ⟨u₁, v₁⟩ := w170323 v d1 c0 (Nat.le.intro e2)
  obtain ⟨M, w397618, x, w868489, d2, tm⟩ := hW s₂ ℂ K w357546.fg _ _ D w357546 ι ξ (w504903 w083781) (by omega) w802905
    (w038827.rel (hR s₁ ℂ K w357546.fg _ _ D w357546 ι ξ (w504903 w083781) (by omega) _ _ v₁) (by omega) subset_rfl le_rfl) fun O o => by
      obtain ⟨A, β, h, p, q, r⟩ := w321856 O o
      rw [Finset.coe_empty] at r
      exact ⟨A, β, h, p.trans w156612, q, r⟩
  have d3 : w806956 ℂ z (c₁ * (W s₂ + 1)) x := ((w939172 ℂ K _ _ z ξ c₁ _).2.1 d1).2.2 _ x (((w939172 ℂ K _ _ ξ x _ _).2.1 d2).1 (Nat.le_succ _))
  have w915672 : 0 < c₁ * (W s₂ + 1) := Nat.mul_pos c0 (Nat.succ_pos _)
  generalize c₁ * (W s₂ + 1) = c₃ at d3 w915672 w033666
  obtain ⟨u₃, v₃⟩ := w170323 v d3 w915672 (Nat.le.intro w033666)
  obtain ⟨u₄, w093647⟩ := w170323 (s' := s₄) v d3 w915672 (by omega)
  refine (Nat.le_mul_of_pos_right l w915672).trans (le_trans (hB s₄ ℂ K w357546.fg _ _ D w357546 inferInstance w415405 ⟨⟨0, n0⟩⟩ M (by omega) x _ u₄ (w868489 w802905) (w504903 (w083781.trans w868489)) tm
    (w038827.rel (hR s₃ ℂ K w357546.fg _ _ D w357546 _ x (w504903 (w083781.trans w868489)) (by omega) _ _ v₃) (by omega) subset_rfl le_rfl) w093647 fun m m0 => ?_) fin)
  obtain ⟨g, w586492, hg⟩ := w733006 trivial m m0
  exact ⟨g, w586492, fun O o => (hg O o).mono ((pow_le_pow_left' (w942054 (w083781.trans w868489)) _).trans (pow_le_pow_right' (w017923 x O) (by omega)))⟩
end w258468.w042239.W
