import P.M30599
import P.M79053
import P.M13837
import P.M69782
import P.M80583
import P.M90030
import P.M81413

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open w541206 w541206.v476208 w541206.v228379
open HahnSeries (single)

variable {g : ℕ}

section Maps

variable {A A' : Type} [CommRing A] [CommRing A']

private theorem w889373 (C : w569116 A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).v688623 (ρ ∘ b) = (C.v688623 b).map ρ := by
  ext n
  simp [w569116.v688623, w569116.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem w367578 (w930249 : v754175) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : w371391 a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : w575226 1 Φ)
    (w412930 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : w575226 1 Ψ)
    (w124298 : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', w763155, hcomm⟩ := (((w930249.w700253 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at w763155
  have w295639 : w371391 a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, w412930, BaseChange.w611220, map_one]
  have := (w930249.root A' a (y.map ρ) ha hu' w295639).unique ⟨hΨ, w124298⟩ ⟨w763155, h1⟩
  intro z
  rw [this, hcomm]

private theorem w620428 (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem w622859 {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

end Maps

private theorem w673071 (g : ℕ) :
    small g ^ (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) ≤ 2 ^ w531275 g ∧
      (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) * (small g + 1) ≤ w531275 g := by
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set A := ex s with hA
  have sq : ∀ n : ℕ, (n + 2) ^ 2 ≤ ex n := fun n => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB : s * (s + 1) + 1 ≤ A := by
    have := sq s
    nlinarith
  have w387345 : small g ≤ A := by
    refine (w550734.w351096 g).trans ?_
    have : ex^[3] g ≤ ex^[20 * (5 * g + 2) + 9] g := w550734.w011130 (by omega) g
    rwa [show 20 * (5 * g + 2) + 9 = 1 + (20 * (5 * g + 2) + 8) by omega, Function.iterate_add_apply] at this
  have w732227 : ex A < w531275 g := by
    have e : ex A = ex^[20 * (5 * g + 2) + 10] g := by
      rw [hA, hs, show 20 * (5 * g + 2) + 10 = 20 * (5 * g + 2) + 8 + 1 + 1 by omega,
        Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8 + 1) g, Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8) g]
    rw [e]
    exact w749534.w357308 (by omega)
  constructor
  · calc small g ^ (s * (s + 1) + 1) ≤ A ^ A :=
          (Nat.pow_le_pow_left w387345 _).trans (Nat.pow_le_pow_right (by have := sq s; nlinarith) hB)
      _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ex A := rfl
      _ ≤ w531275 g := w732227.le
      _ ≤ 2 ^ w531275 g := Nat.lt_two_pow_self.le
  · calc (s * (s + 1) + 1) * (small g + 1) ≤ A * (A + 1) := Nat.mul_le_mul hB (by omega)
      _ ≤ (A + 2) ^ 2 := by nlinarith
      _ ≤ ex A := sq A
      _ ≤ w531275 g := w732227.le

theorem w860034 : w276543 := by
  intro w436464 g N S co hg hS w734129 hrange
  obtain ⟨U, _, t, w854751, ht, w792005, w702593, hsurj, huniv, w700477⟩ := w436464.w482450 g N S co hg hS hrange
  have w930249 := w436464.cells.w930249
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let w450218 := w854751.map ιB
  have hCB : w450218.v225906 := BaseChange.w121456 ιB w792005
  have w371273 : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have w120696 : w371391 (2 * g) (w450218.v688623 (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    w938072.w551201 hCB le_rfl _
  obtain ⟨w844064, ⟨w124114, w135879⟩, -⟩ := w930249.root _ (2 * g) (w450218.v688623 X) (by omega) (w620428 hg w371273) w120696
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (w854751.v812463 co p)) (Sum.elim X fun _ => ιB t)
  have w940233 : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine w041046.w624885 γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (w041046.w764089 (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  obtain ⟨w366876, w430840, w730233, w924408⟩ := w436464.norm.1 _ _ γ₀ w940233
  have w432456 := (w550734.w957384 w436464.w236842 w436464.root w854751 hg w792005 t ht co w700477 ιB X w366876 w844064 w430840
    (w730233 (Sum.inr (Sum.inr 0))) (fun p => w730233 (Sum.inl p)) (fun h => w730233 (Sum.inr (Sum.inl h))) w124114 w135879 S).1
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set B := s * (s + 1) + 1 with w332491
  have hP : ∀ l j : ℕ, ∃ P : MvPolynomial (Fin N ⊕ Fin (2 * g) ⊕ Fin 1) ℤ, v992012 B P ∧
      (l ≤ 4 * g + 1 → aeval γ₀ P = (w844064 (w450218.f l)).coeff (-(j : ℤ))) := by
    intro l j
    by_cases hl : l ≤ 4 * g + 1
    · have hB := w432456 l hl
      by_cases hj : j ≤ s
      · obtain ⟨P, hPb, hPe⟩ := w924408 ((w844064 (w450218.f l)).coeff (-(j : ℤ))) (s * (s + 1)) (by
          have h2 := hB.2 (s - j)
          rw [show ((s - j : ℕ) : ℤ) - s = -(j : ℤ) by omega] at h2
          exact h2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
        exact ⟨P, hPb, fun _ => hPe⟩
      · refine ⟨0, w049587.w231464 _, fun _ => ?_⟩
        rw [map_zero, hB.1 _ (by omega)]
    · exact ⟨0, w049587.w231464 _, fun h => absurd h hl⟩
  choose P hPb hPe using hP
  let e : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Option (Fin N ⊕ Fin (2 * g)) :=
    Sum.elim (fun p => some (Sum.inl p)) (Sum.elim (fun h => some (Sum.inr h)) fun _ => none)
  have he : Function.Injective e := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e] at hh ⊢
    · exact hh
    · exact hh
    · exact Subsingleton.elim i i'
  choose T w789912 hT using fun l j =>
    w436464.norm.2 (Fin N ⊕ Fin (2 * g)) (small g) B (rename e (P l j)) (w049587.w903527 he (hPb l j))
  obtain ⟨w462571, hsize⟩ := w673071 g
  refine ⟨B, T, w462571, fun l j => w049587.w586498 hsize (w789912 l j), ?_⟩
  intro L R _ _ _ ρ C b Φ hC hΦ w412930 l hl j
  obtain ⟨w553929, -, w177481, w376090⟩ := hC
  have w387345 : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  obtain ⟨ρ₀, rfl⟩ := huniv L C w387345 w553929 w177481 w376090
  let κ : MvPolynomial (Fin (2 * g)) U →+* R := eval₂Hom (ρ.comp ρ₀) b
  have w410963 : κ ∘ X = b := funext fun h => eval₂Hom_X' _ _ h
  have w131130 : ∀ x, κ (ιB x) = ρ (ρ₀ x) := fun x => eval₂Hom_C _ _ x
  have w357405 : w450218.map κ = (w854751.map ρ₀).map ρ := by
    show w569116.mk _ _ = w569116.mk _ _
    congr 1
    funext i
    ext n
    simp [w450218, w569116.map, HahnSeries.map_coeff, w131130]
  have w044520 : (w450218.v688623 X).map κ = ((w854751.map ρ₀).map ρ).v688623 b := by
    rw [← w889373 w450218 κ X, w410963, w357405]
  have hcomm := w367578 w930249 κ (by omega) (w620428 hg w371273) w120696 w124114 w135879 hΦ (by rw [w044520]; exact w412930)
  have hf : ((w854751.map ρ₀).map ρ).f l = (w450218.f l).map κ := by rw [← w357405]; rfl
  have w733085 : (small g : R) * ρ (ρ₀ t) = 1 := by
    rw [← map_natCast ρ, ← map_natCast ρ₀, ← map_mul, ← map_mul, ht, map_one, map_one]
  rw [hT l j R _ _ w733085, hf, hcomm, HahnSeries.map_coeff, ← hPe l j hl]
  congr 1
  refine w622859 γ₀ e _ κ ?_ (P l j)
  rintro (p | h | i)
  · exact w131130 _
  · exact eval₂Hom_X' _ _ h
  · exact w131130 _

end w439130.w705092.w494574.w911996
