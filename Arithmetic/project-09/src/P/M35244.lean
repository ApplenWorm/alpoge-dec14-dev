module
public import P.M35996

@[expose] public section

namespace w439130.w056610.w142954
open w439130.V.w618655

variable {G G' : ℕ → ℕ}

theorem w462602 (hG : w767388 G) {g n M t : ℕ} (hn : n ≤ g) (hM : M ≤ g) (ht : t ≤ g) :
    n + M + 2 * t + t ^ n + 2 ≤ G^[8] g := by
  have h0 : ∀ {x : ℕ}, x ≤ g → x ≤ G^[0] g := fun hx => hx
  have w462571 : t ^ n ≤ G^[1] g := hG.v049081 (h0 ht) (h0 hn)
  have htwo : 2 ≤ G^[1] g := by
    have := hG.w188650 g
    rw [Function.iterate_one]
    omega
  have w715728 : n + M ≤ G^[2] g :=
    hG.v707039 (hG.up (h0 hn) (by norm_num)) (hG.up (h0 hM) (by norm_num))
  have h2t : 2 * t ≤ G^[2] g := hG.v904578 htwo (hG.up (h0 ht) (by norm_num))
  have hs₁ : n + M + 2 * t ≤ G^[3] g := hG.v707039 w715728 h2t
  have hs₂ : t ^ n + 2 ≤ G^[3] g := hG.v707039 (hG.up w462571 (by norm_num)) (hG.up htwo (by norm_num))
  have hs : n + M + 2 * t + (t ^ n + 2) ≤ G^[4] g := hG.v707039 hs₁ hs₂
  have := hG.up hs (j := 8) (by norm_num)
  omega

theorem w434158 (hL : Lift G G') {g n t c : ℕ} (hn : n ≤ g) (ht : t ≤ g)
    (hc : c ≤ t ^ n) :
    c + (G (G^[8] g)).factorial ≤ G' g ∧ G (G (G^[8] g)) ≤ G' g ∧ G (G^[8] g) ≤ G' g ∧
      G^[8] g ≤ G (G^[8] g) ∧ 0 < G (G^[8] g) := by
  have hG := hL.1
  have hA : G (G^[8] g) ≤ G^[9] g := (Function.iterate_succ_apply' G 8 g).ge
  have w633919 : G (G (G^[8] g)) ≤ G^[10] g := hG.v073861 hA
  have w462571 : t ^ n ≤ G^[1] g := hG.v049081 (i := 0) ht hn
  have hc' : c ≤ G^[10] g := hG.up (hc.trans w462571) (by norm_num)
  have hfac : (G (G^[8] g)).factorial ≤ G^[10] g := hG.v435866 hA
  refine ⟨hL.le (hG.v707039 hc' hfac) (by norm_num), hL.le w633919 (by norm_num), hL.le hA (by norm_num),
    (hG.v269580 _).le, lt_of_le_of_lt (Nat.zero_le _) (hG.v269580 _)⟩

end w439130.w056610.w142954
