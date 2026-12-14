module

public import P.M04780
public import P.M04396
public import P.M08298
public import P.M78906

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

open Classical

variable (w : w883580.w178017)

def w332475 (sc : w816080) (h η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) (lo U zc : ℝ) : Prop :=
  ∀ P : w189047, P.v364617 m k₀ k₁ →
    (∀ (Q : ℕ) [NeZero Q], lo ≤ Real.log Q → Real.log Q ≤ U → Nonempty (w.w514595 sc Q (P.w321324 h η))) ∧
      ∀ (q : ℕ) [NeZero q], zc ≤ Real.log q → Real.log q ≤ U →
        ∃ ζ : w551197 w sc q (P.w321324 h η), w648824.w464626 ζ

variable {σ : Type} [Fintype σ] [DecidableEq σ]

structure v568754 (sc : w816080) (h η : ℝ) (P : σ → w189047) (q : σ → ℕ) [∀ α, NeZero (q α)] (D R o ε : ℝ) where
  ζ : ∀ α, w551197 w sc (q α) ((P α).w321324 h η)
  good : ∀ α, w648824.w464626 (ζ α)
  y : w889322 w (Box q)
  rat : v542217 y R D o
  w305471 : w623087 y (w889322.v361912 fun α => (ζ α).tow889322) (ε * Real.sqrt (Fintype.card σ))

variable {w}

def v354363 (sc : w816080) (h η : ℝ) {q : σ → ℕ} [∀ α, NeZero (q α)] (y : w889322 w (Box q)) (P₁ : σ → w189047)
    (q₁ : σ → ℕ) [∀ α, NeZero (q₁ α)] (δ₁ : ℝ) : Prop :=
  ∀ J : ∀ α, w.w514595 sc (q₁ α) ((P₁ α).w321324 h η),
    Le w961946 y (w889322.v361912 fun α => (J α).tow223076.tow889322) (δ₁ * Real.sqrt (Fintype.card σ))

namespace w561867

variable {Pl w776805 : Type} [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ) {q : σ → ℕ}

def v046045 (v : ℤ) (X : Box q) (π : Pl) : ℤ :=
  (((X (e.up π)).val : ℤ) + v * ((X (e.lo π)).val : ℤ)) / (q (e.up π) : ℤ)

def w602819 (v : ℤ) (X : Box q) : Pl → Fin 2 := fun π => if e.v046045 v X π = 0 then 0 else 1

def w342685 (a : ℕ) (q : σ → ℕ) : σ → ℕ := fun α =>
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then a * q α else q α / a
  | Sum.inr _ => q α

def w077896 (a : ℕ) (q : σ → ℕ) : Prop := 1 ≤ a ∧ ∀ π, a ∣ q (e.lo π)

def w146183 (a : ℕ) (X' : Box (e.w342685 a q)) (π : Pl) : ℕ :=
  a * (X' (e.lo π)).val + (X' (e.up π)).val % a

def w779102 (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) (π : Pl) : ℤ :=
  (((X' (e.up π)).val / a : ℕ) : ℤ) - ((X' (e.lo π)).val : ℤ) - w * (e.w146183 a X' π : ℤ)

def ex (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then ((e.w779102 a w X' π : ℤ) : ZMod (q α)) else ((e.w146183 a X' π : ℕ) : ZMod (q α))
  | Sum.inr _ => ((X' α).val : ZMod (q α))

theorem w232563 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) :
    Fintype.card (Box (e.w342685 a q)) = Fintype.card (Box q) := by
  haveI : Fintype w776805 := Fintype.ofInjective (fun j => e (Sum.inr j)) fun j j' h => Sum.inr_injective (e.injective h)
  simp only [Box, Fintype.card_pi, ZMod.card]
  rw [← e.prod_comp (fun α => e.w342685 a q α), ← e.prod_comp (fun α => q α), Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [w342685, Equiv.symm_apply_apply, Fin.prod_univ_two]
  congr 1
  refine Finset.prod_congr rfl fun π _ => ?_
  have hd : a ∣ q (e (Sum.inl (π, 1))) := ha.2 π
  simp only [show (1 : Fin 2) ≠ 0 from by decide, if_true, if_false]
  rw [mul_comm a, mul_assoc, Nat.mul_div_cancel' hd]

theorem w615042 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q)
    (w : ℤ) : Function.Injective (e.ex (q := q) a w) := by
  intro X Y hXY
  have ha0 : 0 < a := ha.1
  have w102908 : ∀ π, e.w342685 a q (e.lo π) = q (e.lo π) / a := fun π => by
    simp [w342685, lo, Equiv.symm_apply_apply]
  have w650272 : ∀ π, e.w342685 a q (e.up π) = a * q (e.up π) := fun π => by
    simp [w342685, up, Equiv.symm_apply_apply]
  have w800715 : ∀ (Z : Box (e.w342685 a q)) (π : Pl), e.w146183 a Z π < q (e.lo π) := fun Z π => by
    have h1 : (Z (e.lo π)).val < q (e.lo π) / a := lt_of_lt_of_eq (ZMod.val_lt _) (w102908 π)
    have h2 : (Z (e.up π)).val % a < a := Nat.mod_lt _ ha0
    have h3 : a * ((Z (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a h1
    have h4 : a * (q (e.lo π) / a) ≤ q (e.lo π) := Nat.mul_div_le _ _
    simp only [w146183]
    nlinarith
  have hL : ∀ π, e.w146183 a X π = e.w146183 a Y π := fun π => by
    have h := congrFun hXY (e.lo π)
    have hs : e.symm (e.lo π) = Sum.inl (π, 1) := e.symm_apply_apply _
    simp only [ex, hs, show (1 : Fin 2) ≠ 0 from by decide, if_false] at h
    have h' := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt (w800715 X π), ZMod.val_cast_of_lt (w800715 Y π)] at h'
  have w270582 : ∀ π, (X (e.lo π)).val = (Y (e.lo π)).val ∧ (X (e.up π)).val % a = (Y (e.up π)).val % a :=
    fun π => by
      have h := hL π
      simp only [w146183] at h
      have hx : (X (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have hy : (Y (e.up π)).val % a < a := Nat.mod_lt _ ha0
      have e1 : (a * (X (e.lo π)).val + (X (e.up π)).val % a) / a = (X (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hx, add_zero]
      have e2 : (a * (Y (e.lo π)).val + (Y (e.up π)).val % a) / a = (Y (e.lo π)).val := by
        rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hy, add_zero]
      have w694113 : (X (e.lo π)).val = (Y (e.lo π)).val := by rw [← e1, ← e2, h]
      refine ⟨w694113, ?_⟩
      rw [w694113] at h
      omega
  have hU : ∀ π, (X (e.up π)).val = (Y (e.up π)).val := fun π => by
    have h := congrFun hXY (e.up π)
    have hs : e.symm (e.up π) = Sum.inl (π, 0) := e.symm_apply_apply _
    simp only [ex, hs, if_true] at h
    have w815067 := hL π
    obtain ⟨hlo, w245098⟩ := w270582 π
    simp only [w779102, w815067, hlo, Int.cast_sub] at h
    have h2 : (((X (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) = (((Y (e.up π)).val / a : ℕ) : ZMod (q (e.up π))) := by
      have h3 := sub_left_injective (sub_left_injective h)
      exact_mod_cast h3
    have w381902 : (X (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (w650272 π))
    have w427837 : (Y (e.up π)).val / a < q (e.up π) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt _) (w650272 π))
    have h4 := congrArg ZMod.val h2
    rw [ZMod.val_cast_of_lt w381902, ZMod.val_cast_of_lt w427837] at h4
    rw [← Nat.div_add_mod (X (e.up π)).val a, ← Nat.div_add_mod (Y (e.up π)).val a, h4, w245098]
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact ZMod.val_injective _ (hU π)
    · exact ZMod.val_injective _ (w270582 π).1
  · have h := congrFun hXY (e (Sum.inr j))
    simp only [ex, Equiv.symm_apply_apply] at h
    have hq : e.w342685 a q (e (Sum.inr j)) = q (e (Sum.inr j)) := by simp [w342685, Equiv.symm_apply_apply]
    have hx : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have hy : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := lt_of_lt_of_eq (ZMod.val_lt _) hq
    have h4 := congrArg ZMod.val h
    rw [ZMod.val_cast_of_lt hx, ZMod.val_cast_of_lt hy] at h4
    exact ZMod.val_injective _ h4

theorem w142416 [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.w342685 a q α)] (ha : e.w077896 a q) (w : ℤ) :
    v527728 (e.ex (q := q) a w) := by
  have hb : Function.Bijective (e.ex (q := q) a w) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨e.w615042 ha w, e.w232563 ha⟩
  exact w357961.w080701.w546029 (Equiv.ofBijective _ hb)

def w922134 (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) (π : Pl) : ℤ :=
  ((a : ℤ) * (((e.ex a w X' (e.up π)).val : ℤ) + w * ((e.ex a w X' (e.lo π)).val : ℤ)) +
      ((e.ex a w X' (e.lo π)).val : ℤ) - ((X' (e.up π)).val : ℤ)) / ((a : ℤ) * q (e.up π))

def w898953 (a : ℕ) (w : ℤ) (X' : Box (e.w342685 a q)) : Pl → Fin 3 := fun π =>
  if e.w922134 a w X' π = 0 then 0 else if e.w922134 a w X' π = 1 then 1 else 2

def w011110 {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.w417928 α then 0 else X α

def w130215 {q' : σ → ℕ} (X : Box q') : Box q' := fun α => if e.w417928 α then X α else 0

def v049779 [∀ α, NeZero (q α)] (v : ℤ) (y : w889322 w (Box q)) : w889322 w (Box q) :=
  w062687 1 (e.w602819 v) (v663963 (e.w381272 v) (e.w259327 v) y)

def w066707 [∀ α, NeZero (q α)] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (wi : ℤ) (t : ℝ≥0)
    (R : ℕ) {a : ℕ} (ha : e.w077896 a q) [∀ α, NeZero (e.w342685 a q α)] (y : w889322 w (Box q)) :
    w889322 w (Box (e.w342685 a q)) :=
  v815277 1 e.w011110 e.w130215
    (w062687 1 (e.w898953 a wi)
      (v663963 (e.ex a wi) (e.w142416 ha wi)
        (w482450 hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => e.v049779 (ν v) y)))

def v054334 (h η lam : ℝ) (k : ℤ) : ℝ≥0 := Real.toNNReal (h * Real.exp ((k + 1) * η) / lam)

def w203862 (P : σ → w189047) (f : σ → ℤ → ℕ) (φ : ℤ → ℝ≥0) : σ → w189047 := fun α j k =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        (if i = 0 then P α j k - φ k else P α j k + φ k)
      else P α j k
  | Sum.inr _ => P α j k

end w561867

end w920300.w502244
