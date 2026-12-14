import P.M40798
import P.M20621
import P.M25800

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492 v896959
open w439130.w906888 w439130.w906888.w487073
open Fintype (card)

private theorem w188650 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem w778085 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem w988879 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := w188650 hS.1 y
  have w759487 : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (w188650 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (w778085 hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le w759487 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem w854861 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') (y : ℕ) : G y ≤ G' y := by
  have h := w988879 hS y
  nlinarith

private theorem v022012 {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have w809222 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have w694113 : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [w694113]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have w033666 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [w033666, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem w200403 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (v022012 hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (w988879 hS y)))

private theorem w661882 (F : Type) [Field F] [NumberField F] : w370835 (0 : 𝓞 F) = 0 := by
  simp [w370835, w439130.v023688]

theorem w010710 : w455966 := by
  intro w947525 a G G' hS w560534 ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with w964859
  set b := y + k with w749989
  set c := 4 * k with w215133
  have hc : 0 < c := by omega
  have w777486 : k ≤ b := by omega
  have w966832 : k ≤ c * b := w777486.trans (Nat.le_mul_of_pos_left b hc)
  have w275887 : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := w200403 hS hk
  set Q : ℕ := (c * b + 2) ^ G y with w282223
  have w307765 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M w721173 hz hr hg hM w354958
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, w451795⟩ := w947525 F
  have w831488 : 1 ≤ w067547 (G y) F := (w451795 (G y)).1
  have hmono : w067547 (G y) F ≤ w067547 (G' y) F := (w451795 (G y)).2.2 _ (w854861 hS y)
  have w451196 := scale _ w721173
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have w632629 : 0 < J := by linarith
  have w578897 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [w215133]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have w303204 : J ≤ c * J := by nlinarith
  have w051119 : (k : ℝ) ≤ b := by exact_mod_cast w777486
  have w205450 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have w285666 : ((c * b + 2 : ℕ) : ℝ) ^ G y * w067547 (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [w282223]; push_cast; ring
    rw [e]
    nlinarith
  have hC := w560534 F ι κ n s y (c * b) (c * J) le_rfl w275887 hn (by exact_mod_cast w285666)
  obtain ⟨p, hp, σ, w729626, hkp, w532567⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans w966832, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ w168457 ((r i).coeff a) := w439130.v896959.w779849 _
      have h2 : (Q : ℝ) * w168457 ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans w303204)
    (fun j hj => by
      obtain ⟨hg1, w528902, hγ⟩ := hg j hj
      refine ⟨hg1.trans w966832, fun h0 => ?_, div_nonneg w528902 hcpos.le, ?_⟩
      · rw [h0, w661882, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (w370835 (z (u j)) / (c * J)) =
            (g j * (w370835 (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [w205450]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left w051119 hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [w205450]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) w303204 w632629.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, w729626, lt_of_le_of_lt w966832 hkp, fun P hP =>
    w532567 P (w439130.w966260.Core.w744572 p _ n w966832 hcpos _ _ γ _ s hP)⟩

end w439130.v274497

end

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492
  w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w439130.V.v801307 (specialize w363468 v861911 w094033)
open w439130.V.w618655 (v992012)
open Fintype (card)

namespace w434309

theorem w735927 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem w198533 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := w735927 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem w461747 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end w434309

open w434309 w439130.V.w618655.v477383.w093826 in
theorem w182511 : w434309 := by
  intro hL a G G' w424931 w378697 bound w652370 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := w424931.1
  have hmono := hG.1
  have w795580 : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have w237745 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, w225853⟩ := w378697 n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', w348608, hk'⟩ := w225853 k κ A
  set w648733 : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ w648733 := by omega
  obtain ⟨ρ, hρ, w137697⟩ := w652370 γ α β σ den num e u n (max k k') A A κ E w648733 Q r hσ hn hsize
    (w586498 hden (by omega)) (fun l => w586498 (hnum l) (by omega)) hr
  have h1 := w198533 hG g
  have h2 := w198533 hG (G g)
  have h3 := w198533 hG (G (G g))
  have h4 := w198533 hG (G (G (G g)))
  have h5 := w198533 hG (G (G (G (G g))))
  have w911673 := w198533 hG (G (G (G (G (G g)))))
  have h7 := w198533 hG (G (G (G (G (G (G g))))))
  have w376869 := w198533 hG (G (G (G (G (G (G (G g)))))))
  have w004267 := w198533 hG (G (G (G (G (G (G (G (G g))))))))
  have w342257 : t ≤ G (G g) := ht.trans (hmono (by omega))
  have w427030 : A ≤ G (G (G g)) := (w461747 (by omega) w342257).trans (w735927 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have w175717 : E + k' ≤ G (G (G (G (G g)))) := w348608.trans (hmono hsum)
  have w253273 : w648733 ≤ G (G (G (G (G (G g))))) := by omega
  have w616420 : G w648733 ≤ G' g := by
    refine (hmono w253273).trans (le_trans ?_ (w424931.2 g))
    have w089285 : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [w089285]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G w648733 := by positivity
  have w401770 : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) w616420) w401770.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm w887369
  have w513829 : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.w630835)) w401770.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (v896959.w779849 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have w532320 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine w137697 F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (w906888.w487073.w451509.w059584.w688881 hL hP (le_max_left _ _) w616420 w513829.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp w729626 w594804
    exact w942385 (hk' p (w080701.w702044 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (w795580 _ _)
          (fun l => w237745 l _ _) w594804 hτ
      (w887369 p s (lt_of_le_of_lt (le_max_left _ _) hp) w729626)) (le_max_right _ _)

end w439130.v274497

end

noncomputable section
namespace w439130.v274497
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w439130.V w439130.V.v817492
open w439130.w966260.v542217 v896959
open w439130.w906888 w439130.w906888.w487073
open w351061 (ht)
open w439130.V.v801307 (specialize v861911 w094033 v810589 v834387 w807485)
open w439130.V.w618655 (v992012 w332159)
open w439130.V.w618655.v477383.w467986 (w241222 w586498 w344077 w249338)
open Fintype (card)

private theorem w923573 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem w631619 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem w282528 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem w297627 {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (w694965 : 1 ≤ P ^ E * ρ') (w162930 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have w647901 : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have w790002 : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (w282528 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have w953708 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have w404670 : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ w404670, mul_min_of_nonneg _ _ w404670, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right w790002 w953708.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left w694965 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right w790002 hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right w647901 (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left w162930 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem w906508 : w068078 := by
  intro levels conclusion scale denominator a G G' hS w729032 merge w215121 input w839683 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn w057238 w694876 w694793 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have w522544 : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := w923573 (s := g + a) (by omega)
  obtain ⟨den, cof, num, w105987, w510651, w658450, hpres⟩ :=
    w215121 γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (w344077 hcover (by omega))
  obtain ⟨w015617, w249795⟩ : ∃ w015617 : ℕ, w015617 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = w241222 G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, w729139, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G w015617 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨w285131, w998494⟩ : ∃ w285131 : ℕ, w285131 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have w378092 := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ w729139)
  rw [← w249795, ← hk', ← w998494] at w378092
  have w335495 : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have w376869 := w631619 (g + a)
  obtain ⟨ρ', w846097, w049457⟩ := w729032 (Option γ) (v810589 (σ ⊕ ν) φ) (v834387 ζ φ) (Option σ)
    den num v810589.v412643 (.inr (.inr 0)) n k' e w285131 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (w586498 w105987 (by omega)) (fun l => w586498 (w658450 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have w405464 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact w297627 (by linarith [Nat.cast_nonneg (α := ℝ) Q]) w846097 hδ w378092
  have w953708 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G w285131 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have w921895 : (0 : ℝ) < card γ + 3 := by positivity
  have w633376 : (0 : ℝ) < 4 * N + 1 := by positivity
  have w401770 : 0 < ρ := by rw [hρ]; positivity
  have w653026 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have w440662 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ w921895).mp h1
    linarith
  have w013169 : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ w633376).mp h1
    linarith
  have w839977 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have w424746 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 w522544.le]
  refine ⟨ρ, w405464, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G w015617) (G w285131) (G' g) N den
    cof num δ C H r ρ ρ' hpres w694793 ?_ hN w049457 ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) w839977 (by omega) w424746 w401770 w653026 w440662 w013169⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e w015617 den cof num hn hW hpres (by omega)
      (w344077 hcover (by omega)) (w586498 w105987 (by omega))
      (w586498 w510651 (by omega)) (fun l => w586498 (w658450 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ w513829 hc ht' w370961
    have hcov := w344077 hcover (show g ≤ g + a by omega)
    have w632629 : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left w632629 (by linarith)
    have w413845 : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this w632629
    rw [hH]
    exact ⟨fun f i => w249338 quot (hcov.2.2.1 f i) hcov.1 hcard w513829 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans w413845) (w370961.trans w413845),
      fun f => w249338 quot (hcov.2.2.2 f) hcov.1 hcard w513829 c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans w413845) (w370961.trans w413845)⟩

end w439130.v274497

end
