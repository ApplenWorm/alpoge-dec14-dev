import P.M72632
import P.M55637
import P.M83699
import P.M84299

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

theorem w150241 (h : w407550) : w620208 :=
  fun F _ _ a u hu => h F a u hu

theorem w004617 (hT : w249830) (hR : w407550) (hP : w118186) (hV : w148616) (w428503 : w316820)
    (w419093 : w380016) (hK : w158038) (hU : w644991) : w958914 := by
  intro B hA F _ _ ι κ _ _ n s k J hι hκ hn hnk hs w513829 z ρ u g τ γ M hz hρ hu w646646 w354958
  classical
  obtain ⟨-, hmono, w112245, -, -⟩ := hT F
  obtain ⟨hι', hκ', -, hn', hs', w058584, w578897⟩ :=
    w439130.E.w735106.w686411 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have w896707 : B (w093005 k) + 1 ≤ E.w295084 B k := by
    unfold E.w295084 w093005
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have w281186 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le w896707) ((w112245 _).trans w513829)
  have w890153 : (1 : ℝ) ≤ w885182 k := by exact_mod_cast (show 1 ≤ w885182 k by unfold w885182; omega)
  have hJ' : v088870 (B (w093005 k)) F ≤ w885182 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le w896707)).trans w513829).trans (le_mul_of_one_le_left w281186.le w890153)
  obtain ⟨w551961, hτ', w618899, w759163, w643666⟩ := hP F ι n s k hι hn hnk hs J z u g τ γ M w281186 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) w646646 w354958
  obtain ⟨q, hq, w423175, w264725⟩ := hA F (w056039 ι Unit s) (w844196 κ Unit s) n s (w093005 k) (w885182 k * J) hι' hκ' hn hn' hs' hJ'
    (w829441 s) (fun j => z (u j)) g (w716883 n k τ u) (w451514 k γ) (w744622 s z u M) hτ'
    (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.2.1, (w618899 j hj).2.2.2.1, (w618899 j hj).2.2.2.2.1, (w618899 j hj).2.2.2.2.2.1⟩)
    w759163 w643666
  have hDiv := w150241 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (w529005 n k q J + w986759 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ v200100 F * w (z (u j) : F) := by
    intro j hj w
    have h := (w618899 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have w285666 : v088870 ((10 ^ 4 * k ^ 8 * (B (w093005 k) + 1)) ^ 2) F ≤ J := w513829
  obtain ⟨hadm, -⟩ := hV hT F ι n s k hι hn hnk hs (B (w093005 k)) J z u τ q c w285666 hz
    (fun j hj => ⟨(w618899 j hj).2.1, (hu j hj).2.1⟩) hq w423175 hc
  have w843468 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨w551961 l, (hz l).2⟩
  obtain ⟨hrel, w188509⟩ := w428503 F ι κ n s k hι hκ hn hnk hs (E.w295084 B k) (B (w093005 k)) J z ρ u τ q c w281186 w896707 w843468 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, w225853⟩ := w264725 (w696057 n k q J z u c) (w859413 n k q J τ z u)
    (w126728 n k τ (w479713 n k τ ρ) ρ u) hadm hrel w188509
  obtain ⟨w705934, w396826⟩ := hU p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : w056039 ι Unit s → v608917 p := fun l => (↑w705934⁻¹ : v608917 p) ^ w859413 n k q J τ z u l * σ (w696057 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : v608917 p) ^ w859413 n k q J τ z u l * z' l = σ (w696057 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← w396826, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have w428092 := w419093 F ι κ n s k τ ρ u (v608917 p) σ w843468 (fun i => (hρ i).1.1)
  have hK2 : w546075 p n s (w093005 k) z' (w126728 n k τ (w479713 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (w829441 s) g (w716883 n k τ u) (w451514 k γ) := by
    have e : (fun i => MvPolynomial.map σ (w126728 (s := s) n k τ (w479713 n k τ ρ) ρ u i)) =
        w126728 n k τ (w479713 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext w428092.1
    rw [← e]
    exact w225853 z' hz'
  have hmt : ((q : ℕ) : v608917 p) ^ w529005 n k q J * z' w568198 = 1 := (hz' w568198).trans (map_one σ)
  have w053404 := hK ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (w479713 n k τ ρ) w843468
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (w618899 j hj).2.2.2.2.2.2⟩) w428092.2 _ z' hmt hK2
  have w167635 : (fun l => (((q : ℕ) : v608917 p) ^ w529005 n k q J) ^ w927159 n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [w167635] at w053404
  refine ⟨p, hp, σ, ?_, w058584.trans hkp, w053404⟩
  have e : σ (w744622 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [w744622, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end w439130.w906888.w735106
