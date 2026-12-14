module
public import P.M94570
public import P.M90933
public import P.M51912
import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w607049

section w057328
variable {G : ℕ → ℕ}

private theorem w845441 {x b : ℕ} (h : x ≤ b) : x ≤ G^[0] b := h

private theorem w623239 (hG : w439130.V.w618655.w767388 G) {c : ℕ} (hc : c ≤ 10 ^ 9) (b : ℕ) :
    c ≤ G^[3] b :=
  hc.trans (hG.w001703 b)

private theorem w938487 (hG : w439130.V.w618655.w767388 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  hG.v707039 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem w969648 (hG : w439130.V.w618655.w767388 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  hG.v904578 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem w344327 (hG : w439130.V.w618655.w767388 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  hG.v049081 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem w699740 (hG : w439130.V.w618655.w767388 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : max x y ≤ G^[max i j] b :=
  max_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

variable (hG : w439130.V.w618655.w767388 G) {m S : ℕ} (hm : m ≤ S)
include hG hm

private theorem w188650 : m + 2 ≤ G^[4] S :=
  hG.up (w938487 hG (w845441 hm)
    (w623239 hG (by norm_num) S)) (by norm_num)

private theorem w259034 : w618655.w673006 m ≤ G^[6] S :=
  have h := w188650 hG hm
  hG.up (w344327 hG h (w344327 hG h h)) (by norm_num)

private theorem w758674 : w618655.w742150 G m ≤ G^[9] S :=
  hG.v073861 (hG.v073861 (hG.v073861 (w259034 hG hm)))

private theorem w785047 : w618655.w742150 G m + 1 ≤ G^[10] S :=
  hG.up (w938487 hG (w758674 hG hm) (w623239 hG (by norm_num) S))
    (by norm_num)

private theorem w378933 {c : ℕ} (hc : c ≤ 10 ^ 9) :
    c * (m + 1) ^ 3 * (w618655.w742150 G m + 1) ≤ G^[11] S :=
  hG.up (w969648 hG (w969648 hG (w623239 hG hc S)
    (w344327 hG ((w188650 hG hm).trans' (by omega))
      (w623239 hG (by norm_num) S))) (w785047 hG hm)) (by norm_num)

private theorem w991249 : w618655.w294428 G m ≤ G^[11] S :=
  w378933 hG hm (by norm_num)

private theorem w749648 : w618655.w394852 G m ≤ G^[13] S :=
  hG.up (w938487 hG (hG.v073861 (w991249 hG hm))
    (hG.v073861 (w699740 hG (w259034 hG hm) (hG.v073861 (w259034 hG hm)))))
    (by norm_num)

private theorem w332095 : w618655.w762873 (w618655.w394852 G) m ≤ G^[15] S := by
  have h : w618655.w394852 G m + 1 ≤ G^[14] S :=
    hG.up (w938487 hG (w749648 hG hm) (w623239 hG (by norm_num) S))
      (by norm_num)
  exact hG.up (w699740 hG (w845441 hm) (w344327 hG h h))
    (by norm_num)

private theorem w931172 {d : ℕ} (hd : d ≤ S) :
    w618655.w322070 G (w439130.V.w618655.w300917 G) m d ≤ G^[99] S := by
  have hc : w439130.V.w618655.w300917 G (w618655.w294428 G m) d ≤ G^[13] S :=
    hG.up (hG.v073861 (w938487 hG (w991249 hG hm) (w845441 hd)))
      (by norm_num)
  have hq : (w618655.w742150 G m + m + 2) ^ 2 ≤ G^[12] S :=
    hG.up (w344327 hG (w938487 hG
      (w938487 hG (w758674 hG hm) (w845441 hm))
      (w623239 hG (by norm_num) S)) (w623239 hG (by norm_num) S))
      (by norm_num)
  have he : (w618655.w742150 G m + m + 2) ^ 2 * (d + 1) ≤ G^[13] S :=
    hG.up (w969648 hG hq (w938487 hG (w845441 hd)
      (w623239 hG (by norm_num) S))) (by norm_num)
  exact hG.up (w969648 hG (w378933 hG hm (by norm_num))
    (w938487 hG hc he)) (by norm_num)

private theorem w532306 {g d : ℕ} (hg : g ≤ S) (hd : d ≤ S) :
    (g + 2) * G m * d ≤ G^[99] S :=
  hG.up (w969648 hG (w969648 hG (w938487 hG
    (w845441 hg) (w623239 hG (by norm_num) S))
    (hG.v073861 (w845441 hm))) (w845441 hd)) (by norm_num)

end w057328

private theorem w669741 {G : ℕ → ℕ} (hG : w439130.V.w618655.w767388 G) (m B : ℕ) :
    w618655.w762873 (w618655.w394852 G) m + B ≤ G^[99] (m + B) :=
  hG.up (w938487 hG (w332095 hG (Nat.le_add_right m B))
    (w845441 (Nat.le_add_left B m))) (by norm_num)

theorem w429341 {G G' : ℕ → ℕ} (w513829 : w439130.V.w618655.v383889 4 G G') (g d j : ℕ) (hj : j ≤ g + 1) :
    w618655.w322070 G (w439130.V.w618655.w300917 G) ((w618655.w762873 (w618655.w394852 G))^[j] (w618655.w988167 g))
        d ≤ w439130.V.w618655.w300917 G' g d ∧
      (g + 2) * G ((w618655.w762873 (w618655.w394852 G))^[j] (w618655.w988167 g)) * d ≤
        w439130.V.w618655.w300917 G' g d := by
  have hG := w513829.1
  set m := (w618655.w762873 (w618655.w394852 G))^[j] (w618655.w988167 g)
  have key : G^[99] (m + (g + d)) ≤ w439130.V.w618655.w300917 G' g d := by
    refine (hG.w230601 (n := j)
      (x := fun i => (w618655.w762873 (w618655.w394852 G))^[i] (w618655.w988167 g) + (g + d)) ?_ ?_ ?_
      ).trans ((hG.w375972 1 3 (g + d)).trans (w513829.2 (g + d)))
    · exact (by omega : j ≤ g + d + 97).trans (hG.w877084 97 (g + d))
    · change (g + 2) ^ 2 + (g + d) ≤ G^[99] (g + d)
      exact hG.up (w938487 hG (w344327 hG (w938487 hG
        (w845441 (Nat.le_add_right g d)) (w623239 hG (by norm_num) _))
        (w623239 hG (by norm_num) _)) (w845441 le_rfl)) (by norm_num)
    · intro i _
      simp only [Function.iterate_succ_apply']
      exact w669741 hG _ _
  have hS : ∀ x ≤ g + d, x ≤ m + (g + d) := fun x hx => by omega
  exact ⟨(w931172 hG (Nat.le_add_right _ _) (hS d (Nat.le_add_left d g))).trans key,
    (w532306 hG (Nat.le_add_right _ _) (hS g (Nat.le_add_right g d))
      (hS d (Nat.le_add_left d g))).trans key⟩

end w387988.w607049
