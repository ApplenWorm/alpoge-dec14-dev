module
public import P.M07334
public import P.M48425
public import P.M54921
public import P.M10682
public import P.M65670
public import P.M36487
public import P.M28575

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)
variable {H' k : ℕ} {G : Subgroup w328301} [Fintype G]

def w064645 (hk : k ≤ H') (i : Fin k) : w.D → Fin H' := fun _ => ⟨i, lt_of_lt_of_le i.2 hk⟩

def w731575 (hk : k ≤ H') : Fin k → (Bool × (w.D → Fin H')) × G := fun i => ((false, w.w064645 hk i), 1)

theorem w824812 {Y : ℕ} (hY : 1 ≤ Y) {a : 𝓞 L} (ha : NumberField.house (a : L) ≤ (Y : ℝ) ^ 2) (i j : Fin 2) :
    NumberField.house (((!![1, -a; 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : 𝓞 L) : L) ≤ ((Y ^ 2 : ℕ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ ((Y ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hY
  have w313712 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_pow (1 : L) 0
  have w579418 : NumberField.house (0 : L) = 0 := by simp [NumberField.house]
  have hneg : NumberField.house (-(a : L)) = NumberField.house (a : L) := by simp [NumberField.house]
  fin_cases i <;> fin_cases j <;> simp [w313712, w579418, hneg] <;> push_cast <;> linarith

end w178017

namespace w178017.w874671
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}
  (T : w.w874671 ω Y ζ)
variable {H' k : ℕ} {G : Subgroup w328301} [Fintype G]

open Classical in
def w400846 (β : L ≃ₐ[ℚ] L) (hk : k ≤ H') (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Fin k → (Bool × (w.D → Fin H')) × G :=
  if Function.Injective (fun i => T.v272779 (w.w716396 β (x i).1)) then x else w.w731575 hk

theorem w306689 (β : L ≃ₐ[ℚ] L) (hD : 0 < Fintype.card w.D) (hk : k ≤ H')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    Function.Injective (fun i => T.v272779 (w.w716396 β (T.w400846 β hk x i).1)) := by
  unfold w400846
  split_ifs with h
  · exact h
  · intro i j hij
    have hs : ∑ c, w.v072991 β c ≠ 0 := by
      intro h0
      obtain ⟨c⟩ : Nonempty w.D := Fintype.card_pos_iff.mp hD
      have := Fintype.linearIndependent_iff.mp (w.v072991 β).linearIndependent (fun _ => (1 : ℤ)) (by simpa using h0) c
      exact one_ne_zero this
    have hm : (T.m₀ : 𝓞 L) ≠ 0 := by exact_mod_cast T.w373998.ne'
    simp only [w731575, w064645, w716396, w418732, w874671.v272779, Bool.false_eq_true, ite_false] at hij
    rw [← Finset.smul_sum, ← Finset.smul_sum] at hij
    have h2 := smul_left_injective ℤ hs (mul_left_cancel₀ hm hij)
    exact Fin.ext (by omega)

theorem w746813 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) : Loc (T.w174256 β N' l) := by
  obtain ⟨I₀, h₀⟩ := T.w477884 β (N' := N') 0
  obtain ⟨I₁, h₁⟩ := T.w477884 β (N' := N') 1
  refine ⟨I₀ ∪ I₁, fun x y hxy => ?_⟩
  have e0 : T.U β N' x = T.U β N' y := by
    simpa [w874671.V] using h₀ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi))
  have e1 : T.U' β N' x - T.U β N' x = T.U' β N' y - T.U β N' y := by
    simpa [w874671.V] using h₁ (fun i hi => hxy i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi))
  have e2 : T.U' β N' x = T.U' β N' y := by linear_combination e1 + e0
  unfold w874671.w174256 w874671.w249891
  rw [e0, e2]

theorem w794599 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (l : Bool × 𝓞 L) :
    w225675 (w.W.F (w142571.F (Setoid.ker (T.w174256 β N' l)))) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact w883580.Field.v690086.w067207.w627095 T β hY hN l

theorem w722590 {N' : ℕ} (hY : 2 ≤ Y) (hN : 2 ≤ N') {θ : ℝ≥0} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : w328301) :
    w225675 (w.W.F (((w142571.w747705 ⊤ (w.w451229 Y N')).v563462 θ).move g.1)) ≤
      Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2) := by
  exact w883580.Field.v690086.w067207.w982824 w hY hN hθ hθ₁ g

theorem w190950 {N' : ℕ} {θ : ℝ≥0} (hθ : 0 < θ) (g : w328301) :
    (((w142571.w747705 ⊤ (w.w451229 Y N')).v563462 θ).move g.1).v818032 := by
  exact w883580.w701817.w533065 Y (w.w116540 Y N') hθ g

def w226157 (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N')
    (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (w115161 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.v272779 (w.w716396 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (w561876 : ∀ b : Bool × (w.D → Fin H'), T.v272779 (w.w716396 β b) ≠ 0)
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    w064777 w (Y ^ 2) t (k * t) (Real.sqrt (2 * (Fintype.card w.D : ℝ) * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  w858857 i := !![1, -T.v272779 (w.w716396 β (T.w400846 β hk x i).1); 0, 1]
  det_eq i := by simp [Matrix.det_fin_two]
  w560302 i j hij h := hij (T.w306689 β hD hk x (by simpa [eq_comm] using h))
  w671160 v i j := w178017.w824812 (L := L) (by omega) (w115161 _) i j
  w685644 := rfl
  w780036 i := w142571.F (Setoid.ker (T.w174256 β N' (w.w716396 β (T.w400846 β hk x i).1)))
  w491632 i := ((w142571.w747705 ⊤ (w.w451229 Y N')).v563462 θ).move ((T.w400846 β hk x i).2 : w328301).1
  plus i := ⟨w437213 (T.w746813 β _), w874671.w190950 (w := w) (Y := Y) (N' := N') hθ _⟩
  w847700 i := ⟨T.w794599 β hY hN _, w874671.w722590 (w := w) (N' := N') hY hN hθ hθ₁ _⟩
  read i := by simpa using w561876 _

theorem w379662 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.w809109) (hd : (Fintype.card w.D : ℝ) ≤ w.w809109)
    (hζ : ζ ≤ S⁻¹ ^ 300) (hS : 100 ≤ S) (h3 : 3 * w.w809109 ^ 2 * w.w481891 Y S ≤ w.w962793 Y)
    (h2 : 2 * w.w809109 * w.w962793 Y ≤ (Y : ℝ) ^ 2) (b : Bool × (w.D → Fin (w.w481891 Y S))) :
    NumberField.house ((T.v272779 (w.w716396 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2 := by
  exact w883580.Field.v690086.w701817.w401920 T β hc1 hd hζ hS h3 h2 b

theorem w084856 (β : L ≃ₐ[ℚ] L) {S : ℝ} (hc1 : 100 ≤ w.w809109) (hd : (Fintype.card w.D : ℝ) ≤ w.w809109)
    (hS : 100 ≤ S) (hc : w.w809109 ^ 10 ≤ S) (h3 : 3 * w.w809109 ^ 2 * w.w481891 Y S ≤ w.w962793 Y)
    (b : Bool × (w.D → Fin (w.w481891 Y S))) :
    T.v272779 (w.w716396 β b) ≠ 0 := by
  exact w883580.Field.v690086.w701817.w537845 T β hc1 hd hS hc h3 b

theorem w182490 (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y)
    (hN : 2 ≤ N') (hD : 0 < Fintype.card w.D) (hk : k ≤ H') (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (w115161 : ∀ b : Bool × (w.D → Fin H'), NumberField.house ((T.v272779 (w.w716396 β b) : 𝓞 L) : L) ≤ (Y : ℝ) ^ 2)
    (w561876 : ∀ b : Bool × (w.D → Fin H'), T.v272779 (w.w716396 β b) ≠ 0) {P : Nat.Primes} {n : ℕ} (hIn : w.w231743 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {N'' : Finset (ZMod P)}
    (hoff : ∀ b : Bool × (w.D → Fin H'), ((T.v276258 P n (w.w716396 β b) : ℤ) : ZMod P) ∉ N'')
    (x : Fin k → (Bool × (w.D → Fin H')) × G) :
    (T.w226157 β N' t θ hY hN hD hk hθ hθ₁ w115161 w561876 x).w767388 P ↔
      w618067 (v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G) (v893965.w739813 (P : ℕ) N'') (T.w400846 β hk x) := by
  exact w883580.Field.v690086.w492919.w726742 (G := G) T β (T.w226157 β N' t θ hY hN hD hk hθ hθ₁ w115161 w561876 x)
    (T.w400846 β hk x) (fun _ => rfl) hIn hP hn hoff

theorem w974163 (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n : ℕ} (hk : k ≤ H') {N'' : Finset (ZMod P)}
    {x : Fin k → (Bool × (w.D → Fin H')) × G}
    (hx : w618067 (v893965.w102199 (P : ℕ) (T.v276258 P n ∘ w.w716396 β) G) (v893965.w739813 (P : ℕ) N'') x) :
    T.w400846 β hk x = x := by
  unfold w400846
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, v893965.w102199, w874671.v276258, hij]

end w178017.w874671

end w883580.Field.v690086
