module
public import P.M55964
import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section

namespace w387988.w648450

open UpperHalfPlane
open scoped MatrixGroups Classical

private lemma w396571 {Ω : Type} [Field Ω] [CharZero Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (E : Type) [Fintype E] (k : ℕ) :
    ∃ M : ℝ, ∀ (Λ : ℝ) (w : E → Fin k → Ω),
      (∀ l : ℕ, ∃ e, ((Λ + M : ℝ) : WithTop ℝ) ≤ ν (∑ a : Fin k, (l : Ω) ^ (a : ℕ) * w e a)) →
      ∃ e, ∀ a, (Λ : WithTop ℝ) ≤ ν (w e a) := by
  set n := Fintype.card E * k + 1
  let V : (Fin k ↪ Fin n) → Matrix (Fin k) (Fin k) ℤ := fun l =>
    Matrix.vandermonde fun i => ((l i : ℕ) : ℤ)
  have hV : ∀ l, ∃ r : ℝ, (r : WithTop ℝ) = ν ((V l).det : Ω) := fun l =>
    WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 (Int.cast_ne_zero.2
      (Matrix.det_vandermonde_ne_zero_iff.2 fun i j hij => l.injective (Fin.ext (by omega)))))
  choose r hr using hV
  obtain ⟨M, hM⟩ := (Set.finite_range r).bddAbove
  refine ⟨M, fun Λ w hw => ?_⟩
  choose f hf using hw
  obtain ⟨e, he⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun i : Fin n => f i) (n := k)
    (by simp [n])
  obtain ⟨l₀⟩ : Nonempty (Fin k ↪ {i : Fin n // f i = e}) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_subtype]; simpa using he.le)
  set l : Fin k ↪ Fin n := l₀.trans (Function.Embedding.subtype _) with hl
  refine ⟨e, fun a => ?_⟩
  have h1 : ((V l).det : Ω) * w e a = ∑ i, (∑ b : Fin k, ((l i : ℕ) : Ω) ^ (b : ℕ) * w e b) *
      ((V l).adjugate a i : Ω) := by
    have h2 : ∀ b, (if a = b then ((V l).det : Ω) else 0) =
        ∑ i, ((V l).adjugate a i : Ω) * ((l i : ℕ) : Ω) ^ (b : ℕ) := fun b => by
      have h3 := congrArg (fun X => ((X a b : ℤ) : Ω)) (Matrix.adjugate_mul (V l))
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h3
      simpa [V, Matrix.vandermonde] using h3.symm
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc _ = ∑ b, (if a = b then ((V l).det : Ω) else 0) * w e b := by simp
      _ = _ := Finset.sum_congr rfl fun b _ => by
        rw [h2, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ((Λ + M : ℝ) : WithTop ℝ) ≤ ν (((V l).det : Ω) * w e a) := by
    rw [h1]
    refine AddValuation.map_le_sum ν fun i _ => w336671 ?_ (w093132 _)
    have := hf (l i)
    rwa [show f (l i) = e from (l₀ i).2] at this
  exact w664080 ((hr l).ge.trans (WithTop.coe_le_coe.2 (hM ⟨l, rfl⟩))) h4

open Function.Periodic

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (ν : AddValuation Ω (WithTop ℝ))

private def w593476 (L : Type) [Field L] [Algebra L Ω] : Subring L where
  carrier := {y | 0 ≤ ν (algebraMap L Ω y)}
  mul_mem' ha hb := by simpa only [Set.mem_ofPred_eq, map_mul] using w336671 ha hb
  one_mem' := by simp
  add_mem' ha hb := by
    simpa only [Set.mem_ofPred_eq, map_add] using AddValuation.map_le_add ν ha hb
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

private lemma w625975 {K : Type} [Fintype K] (y : K → L) :
    ∃ δ ∈ w593476 ν L, δ ≠ 0 ∧ ∀ a, δ * y a ∈ w593476 ν L := by
  have h : ∀ a, ∃ d ∈ w593476 ν L, d ≠ 0 ∧ d * y a ∈ w593476 ν L := by
    intro a
    by_cases ha : y a ∈ w593476 ν L
    · exact ⟨1, one_mem _, one_ne_zero, by rwa [one_mul]⟩
    · have h0 : y a ≠ 0 := fun e => ha (e ▸ zero_mem _)
      refine ⟨(y a)⁻¹, ?_, inv_ne_zero h0, by rw [inv_mul_cancel₀ h0]; exact one_mem _⟩
      refine w664080 (a := algebraMap L Ω (y a)) (r := 0) (M := 0)
        (not_le.1 ha).le ?_
      rw [← map_mul, mul_inv_cancel₀ h0]
      simp
  choose d hd w579870 hdy using h
  refine ⟨∏ a, d a, prod_mem fun a _ => hd a, Finset.prod_ne_zero_iff.2 fun a _ => w579870 a,
    fun a => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a), mul_assoc]
  exact mul_mem (prod_mem fun b _ => hd b) (hdy a)

theorem w053014 {p : ℕ} [Fact p.Prime] {ι : L →+* ℂ}
    {κ : w012249 p →+* L} (hκ : ∀ z, ι (κ z) = z) (z : w012249 p) :
    0 ≤ ν (algebraMap L Ω (κ z)) := by
  have hle : w012249 p ≤ (w593476 ν L).map ι := by
    have hu : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ w012249 p := Subring.subset_closure rfl
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ⟨κ ⟨_, hu⟩, ?_, hκ _⟩)
    refine (nsmul_nonneg_iff (M := WithTop ℝ) (Fact.out : p.Prime).ne_zero).1 ?_
    have h1 : κ ⟨_, hu⟩ ^ p = 1 := ι.injective (by
      rw [map_pow, hκ, map_one ι]
      exact (AddChar.map_nsmul_eq_pow _ _ _).symm.trans (by simp))
    rw [← AddValuation.map_pow, ← map_pow, h1]
    simp
  obtain ⟨y, hy, hyz⟩ := hle z.2
  rwa [show κ z = y from ι.injective ((hκ z).trans hyz.symm)]

private lemma w140726 {ℓ : ℝ} (hℓ : 0 < ℓ) (Λ : ℝ) :
    ∃ D₀ : ℕ, ∀ x : Ω, ν x = ℓ → ∀ D, D₀ ≤ D → (Λ : WithTop ℝ) ≤ ν (x ^ (D + 1)) := by
  obtain ⟨D₀, w341762⟩ := exists_nat_gt (Λ / ℓ)
  refine ⟨D₀, fun x hx D hD => ?_⟩
  rw [AddValuation.map_pow, hx, ← WithTop.coe_nsmul, nsmul_eq_mul, WithTop.coe_le_coe]
  have h1 : (D₀ : ℝ) ≤ D := by exact_mod_cast hD
  have h2 := (div_lt_iff₀ hℓ).1 w341762
  push_cast
  nlinarith

theorem w953423 [CharZero L] (w376242 : w205310) {N : ℕ}
    (hN : 0 < N) (ι : L →+* ℂ) {c : ℕ → ℤ} (hc : w899367 1 1 w949631 fun i => (c i : ℂ))
    {τ₁ τ₂ : ℍ} {J₁ J₂ : L} (hJ₁ : ι J₁ = w949631 τ₁) (w328581 : ι J₂ = w949631 τ₂) {E K : Type} [Fintype E]
    [Fintype K] (F : E → K → ℍ → ℍ → ℂ) (b₁ b₂ : K → ℕ) (s : E → K → ℕ × ℕ → L)
    (hs : ∀ e a q, 0 ≤ ν (algebraMap L Ω (s e a q)))
    (hF : ∀ e a (τ σ : ℍ), HasSum (fun q => ι (s e a q) * qParam N τ ^ q.1 * qParam N σ ^ q.2)
      (qParam N τ ^ b₁ a * qParam N σ ^ b₂ a * F e a τ σ))
    (w063764 : ∀ γ δ : SL(2, ℤ), ∃ θ : Equiv.Perm E, ∀ e a τ σ,
      F e a (γ • τ) (δ • σ) = F (θ e) a τ σ)
    {e₀ : E} {y : K → L} (hy : ∀ a, ι (y a) = F e₀ a τ₁ τ₂) {w625884 w702705 : ℝ} (hℓ₁ : 0 < w625884)
    (hℓ₂ : 0 < w702705) (Λ : ℝ) :
    ∃ Λ' : ℝ, ∀ x₁ x₂ : Ω, ν x₁ = w625884 → ν x₂ = w702705 →
      (∃ D₀ : ℕ, ∀ D, D₀ ≤ D → (Λ' : WithTop ℝ) ≤ ν (algebraMap L Ω J₁ * x₁ ^ N -
        ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₁ ^ (N * i))) →
      (∃ D₀ : ℕ, ∀ D, D₀ ≤ D → (Λ' : WithTop ℝ) ≤ ν (algebraMap L Ω J₂ * x₂ ^ N -
        ∑ i ∈ Finset.range (D + 1), (c i : Ω) * x₂ ^ (N * i))) →
      ∃ (e : E) (D₀ : ℕ), ∀ a D, D₀ ≤ D → (Λ : WithTop ℝ) ≤
        ν (algebraMap L Ω (y a) * x₁ ^ b₁ a * x₂ ^ b₂ a -
          w502595 (algebraMap L Ω) x₁ x₂ D (s e a)) := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  let A := w593476 ν L
  let : Algebra A ℂ := (ι.comp A.subtype).toAlgebra
  have w080282 : ∀ a : A, algebraMap A ℂ a = ι a := fun _ => rfl
  let κ : A →+* Ω := (algebraMap L Ω).comp A.subtype
  have hκ : ∀ a : A, κ a = algebraMap L Ω a := fun _ => rfl
  obtain ⟨δ, hδ, w522544, w479870⟩ := w625975 ν y
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1
    ((AddValuation.ne_top_iff ν).2 ((map_ne_zero (algebraMap L Ω)).2 w522544))
  obtain ⟨B, n₁, n₂, hn₁, hn₂⟩ : ∃ (B : ℕ) (n₁ n₂ : K → ℕ),
      (∀ a, B = n₁ a + b₁ a) ∧ ∀ a, B = n₂ a + b₂ a := by
    have hb : ∀ a, b₁ a + b₂ a ≤ ∑ a, (b₁ a + b₂ a) := fun a =>
      Finset.single_le_sum (f := fun a => b₁ a + b₂ a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a)
    exact ⟨∑ a, (b₁ a + b₂ a), fun a => _ - b₁ a, fun a => _ - b₂ a,
      fun a => (Nat.sub_add_cancel (by have := hb a; omega)).symm,
      fun a => (Nat.sub_add_cancel (by have := hb a; omega)).symm⟩
  have hB : ∀ {R : Type} [CommRing R] (S T : R) a,
      S ^ B * T ^ B = S ^ n₁ a * T ^ n₂ a * (S ^ b₁ a * T ^ b₂ a) := fun S T a => by
    rw [show S ^ B = S ^ (n₁ a + b₁ a) by rw [← hn₁], show T ^ B = T ^ (n₂ a + b₂ a) by rw [← hn₂]]
    ring
  let u := (Fintype.equivFin K).symm
  obtain ⟨M, hM⟩ := w396571 ν E (Fintype.card K)
  set M' : ℝ := r + B * w625884 + B * w702705 with hM'
  set Λ' : ℝ := max (max Λ 0) (Fintype.card E * (Λ + M' + M) + 1) with w827815
  obtain ⟨D₁, w731726⟩ := w140726 ν hℓ₁ Λ'
  obtain ⟨D₂, w027689⟩ := w140726 ν hℓ₂ Λ'
  refine ⟨Λ', fun x₁ x₂ hx₁ hx₂ hj₁ hj₂ => ?_⟩
  have w681869 : 0 ≤ ν x₁ := hx₁ ▸ WithTop.coe_nonneg.2 hℓ₁.le
  have hx₂' : 0 ≤ ν x₂ := hx₂ ▸ WithTop.coe_nonneg.2 hℓ₂.le
  have w437587 : (0 : WithTop ℝ) ≤ Λ' :=
    WithTop.coe_nonneg.2 ((le_max_right _ _).trans (le_max_left _ _))
  set D := D₁ + D₂
  have h : w903936 ν κ x₁ x₂ Λ' D := ⟨fun z => z.2, w681869, hx₂', w731726 _ hx₁ _ (by omega),
    w027689 _ hx₂ _ (by omega), w437587⟩
  have h' : w903936 ν κ x₂ x₁ Λ' D := ⟨h.1, h.3, h.2, h.5, h.4, h.6⟩
  let s' : E → K → ℕ × ℕ → A := fun e a q => ⟨s e a q, hs e a q⟩
  let w : E → K → Ω := fun e a => algebraMap L Ω δ * x₁ ^ n₁ a * x₂ ^ n₂ a *
    (algebraMap L Ω (y a) * x₁ ^ b₁ a * x₂ ^ b₂ a - w502595 κ x₁ x₂ D (s' e a))
  obtain ⟨e, he⟩ := hM (Λ + M') (fun e i => w e (u i)) fun l => by
    let f : ℍ → ℍ → ℂ := fun τ σ => ∏ e, ∑ i : Fin (Fintype.card K),
      (l : ℂ) ^ (i : ℕ) * (ι δ * (ι (y (u i)) - F e (u i) τ σ))
    have hinv : ∀ (γ γ' : SL(2, ℤ)) τ σ, f (γ • τ) (γ' • σ) = f τ σ := fun γ γ' τ σ => by
      obtain ⟨θ, hθ⟩ := w063764 γ γ'
      simp only [f, hθ]
      exact Equiv.prod_comp θ fun e => ∑ i : Fin (Fintype.card K),
        (l : ℂ) ^ (i : ℕ) * (ι δ * (ι (y (u i)) - F e (u i) τ σ))
    have w752278 : w056892 ν κ x₁ x₂ Λ' D N (fun τ σ => qParam N τ ^ (B * Fintype.card E) *
        qParam N σ ^ (B * Fintype.card E) * f τ σ)
        (∏ e, ∑ i : Fin (Fintype.card K), (l : Ω) ^ (i : ℕ) * w e (u i)) := by
      refine (w056892.v227210 h Finset.univ fun e _ => w056892.v078602 h Finset.univ
        fun (i : Fin (Fintype.card K)) _ =>
          (w940543 h ((l : A) ^ (i : ℕ) * ⟨_, w479870 (u i)⟩) B B).add
          ((w940543 h (-(l : A) ^ (i : ℕ) * ⟨δ, hδ⟩) (n₁ (u i)) (n₂ (u i))).mul h
            (show w056892 ν κ x₁ x₂ Λ' D N _ (w502595 κ x₁ x₂ D (s' e (u i))) from
              ⟨s' e (u i), hF e (u i), by simp⟩))).congr (fun τ σ => ?_) ?_
      · rw [pow_mul, pow_mul, ← mul_pow, ← Finset.card_univ, ← Finset.prod_const,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc (algebraMap A ℂ _), hB _ _ (u i)]
        simp only [map_mul, map_neg, map_pow, map_natCast]
        simp only [w080282, map_mul]
        ring
      · refine Finset.prod_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc (κ _), hB _ _ (u i)]
        simp only [map_mul, map_neg, map_pow, map_natCast]
        simp only [w, hκ, map_mul]
        ring
    have hle := w056892.w256631 (f := f) w376242 (ι.injective.comp Subtype.val_injective) hN h
      (w984948 h hN hc hj₁) (w984948 h' hN hc hj₂).swap w752278
      (fun γ τ σ => by simpa using hinv γ 1 τ σ) (fun γ τ σ => by simpa using hinv 1 γ τ σ)
      fun P hP => by
        have h1 : ι (MvPolynomial.eval₂ A.subtype ![J₁, J₂] P) = 0 := by
          rw [MvPolynomial.eval₂_comp_left, show ι ∘ ![J₁, J₂] = ![w949631 τ₁, w949631 τ₂] from
            funext fun i => by fin_cases i <;> simp [hJ₁, w328581]]
          refine (hP τ₁ τ₂).symm.trans (Finset.prod_eq_zero (Finset.mem_univ e₀) ?_)
          simp [hy]
        have h2 := congrArg (algebraMap L Ω) ((map_eq_zero ι).1 h1)
        rwa [MvPolynomial.eval₂_comp_left, map_zero, show algebraMap L Ω ∘ ![J₁, J₂] =
          ![algebraMap L Ω J₁, algebraMap L Ω J₂] from
            funext fun i => by fin_cases i <;> simp] at h2
    by_contra! hlt
    have h3 := WithTop.coe_le_coe.1
      (hle.trans (w051384 Finset.univ fun e => (hlt e).le))
    have h4 := le_max_right (max Λ 0) (Fintype.card E * (Λ + M' + M) + 1)
    rw [Finset.card_univ] at h3
    linarith
  refine ⟨e, D, fun a D' hD' => ?_⟩
  have h5 : ν (algebraMap L Ω δ * x₁ ^ n₁ a * x₂ ^ n₂ a) ≤ (M' : WithTop ℝ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
      hx₁, hx₂, ← hr, ← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul, hM']
    gcongr
    · exact (hn₁ a).ge.trans' (Nat.le_add_right _ _)
    · exact (hn₂ a).ge.trans' (Nat.le_add_right _ _)
  have w911673 := he (u.symm a)
  rw [Equiv.apply_symm_apply] at w911673
  have h7 := (WithTop.coe_le_coe.2 ((le_max_left Λ 0).trans (le_max_left _ _))).trans
    (h.w550044 hD' (s' e a))
  convert AddValuation.map_le_sub ν (w664080 h5 w911673) h7 using 2
  rw [sub_sub, add_sub_cancel]
  rfl

end w387988.w648450
