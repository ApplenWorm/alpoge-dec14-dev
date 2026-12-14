import P.M10391
import P.M45235
import P.M98778
import P.M02079

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140

theorem w295436 (n d t : ℕ) : n ≤ w002529 n d t ∧ 3 ≤ w002529 n d t ∧ 4 * (d + 2) ≤ w002529 n d
    t := by
  unfold w002529 w885794
  generalize w909624 (2 * (n - 1)) (w886195 n d t) = a
  generalize w356611 n d t = b
  generalize w886195 n d t = c
  omega

theorem w684443 {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : w123670 d (κ + β) 0 C F) :
    w123670 d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

theorem w150521 {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hC : 0 ≤ C)
    (hβ : β' ≤ β)
    (h : w123670 d κ β' C F) : w123670 d κ β C F := by
  intro x y hxy hm hH
  have hL := w965034.w115591 F
  have h0 : 0 ≤ Real.log (w696871 x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

theorem w160844 {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      v285448 (Fin 3) Unit (Fin 2) n 2 (w002529 n d t) (J₀ n (w002529 n d t)) (Q n (w002529 n d t)))
    (hP : w799813 w002529 adm) (hL : w155979) (hS : w231272) :
    w110591 adm fun n d t => w836684
        (w283155 (J₀ n (w002529 n d t)) (Q n (w002529 n d t)) (w002529 n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact w684443 (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

theorem w038435 {B : ℕ → ℕ} (hB : w109773 B) (n d t : ℕ) (hn : 2 ≤ n) :
    v285448 (Fin 3) Unit (Fin 2) n 2 (w002529 n d t) (B (w002529 n d t)) (B (w002529 n d t)) :=
  hB (Fin 3) Unit (Fin 2) n 2 (w002529 n d t)
    (by rw [Fintype.card_fin]; exact (w295436 n d t).2.1)
    (by rw [Fintype.card_unit]; have := (w295436 n d t).2.1; omega)
    (by rw [Fintype.card_fin]; have := (w295436 n d t).2.1; omega)
    (by omega) (w295436 n d t).1 (by have := (w295436 n d t).2.1; omega)

theorem w856459 {C : ℕ → ℕ → ℕ → ℕ} (h : w179026 C) : w108769 := by
  intro n d hn hd β hβ _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hβ
  exact ⟨C n d t, fun κ hκ w444944 F hF =>
    w150521 (Nat.cast_nonneg _) ht.le (h n d t hn hd κ hκ (by linarith) F hF)⟩

theorem w153714 {C : ℕ → ℕ → ℕ} (h : w006371 C) : w483595 := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
      (h d t hd f hf hirr α hα x y hy hY)

theorem w543746 {B : ℕ → ℕ} (hB : w109773 B) (hP : w799813 w002529 w449064) (hL
    : w155979)
    (hS : w231272) :
    w179026 (w716925 B) :=
  w160844 (J₀ := fun _ k => B k) (Q := fun _ k => B k)
      (fun n d t hn _ => w038435 hB n d t hn)
    hP hL hS

theorem w397406 {B : ℕ → ℕ} (hB : w109773 B) (w528673 : w799813 w002529 w433496)
    (hL : w155979)
    (hS : w231272) (hR : w829334) : w006371 (w246411 (w716925 B)) :=
  hR _ (w160844 (J₀ := fun _ k => B k) (Q := fun _ k => B k)
    (fun n d t hn _ => w038435 hB n d t hn) w528673 hL hS)

theorem w794907 {B : ℕ → ℕ} (hB : w109773 B) (w010438 : Computable B)
    (hc : w548495)
    (w528673 : w799813 w002529 w433496) (hL : w155979) (hS : w231272)
        (hR : w829334) : w043546 :=
  ⟨_, (hc B w010438).2, w397406 hB w528673 hL hS hR⟩

theorem w699418 {B : ℕ → ℕ} (hB : w109773 B) (w010438 : Computable B)
    (hc : w548495) (hP : w799813 w002529 w449064)
    (hL : w155979) (hS : w231272) : w093181 :=
  ⟨_, (hc B w010438).1, w543746 hB hP hL hS⟩

end w403962.w926509
