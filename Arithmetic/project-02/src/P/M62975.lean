import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w701508 : w255702 := by
  intro hC hM hA L Ω F _ _ _ _ _ _ t hb hg X b S M hm j G k hr β hβ φ φ' c η h1 h2 h3 h4 hc hη
  have hV := hm.tow398337
  have one : ∀ β ∈ S.v259673, ∀ φ, (G.π ^ k) β = β → G.w588642 k β.1 φ → (G.σ ^ k) (S.w224517 β).1 = (S.w224517 β).1 →
      ∀ x, M.Over x β → x.v494659 0 (j.σ (M.par β) / M.par β) ∧
        b.1 (x.val (j.σ (M.par β) / M.par β) - algebraMap L Ω (w645499 φ β.2)) < 1 := by
    intro β hβ φ h1 h3 h5
    obtain ⟨p1, p2, w042049⟩ := hm.par β
    obtain ⟨c, c0, -, hc⟩ := w042049 hβ
    have w713276 : M.par β * M.par (S.w224517 β) ≠ 0 := hc ▸ (_root_.map_ne_zero _).2 c0
    have x0 := left_ne_zero_of_mul w713276
    have w253539 := right_ne_zero_of_mul w713276
    have w271445 : j.σ (M.par β) ≠ 0 := (_root_.map_ne_zero _).2 x0
    have w802905 : ∀ x, M.Over x β → x.v121985 (M.par β) = 0 := fun x hx => by
      have a1 := (x.w428718 x0).1 (p1.1 x hx)
      have a2 := (x.w428718 w253539).1 ((hm.par (S.w224517 β)).1.1 x (M.w506214.2 hx))
      have a3 := hC.w633397 Ω F x _ _ x0 w253539
      rw [hc, hC.w041664 Ω F x c c0] at a3
      omega
    have w538570 : ∀ x, M.Over x β → x.v494659 0 (j.σ (M.par β) / M.par β) := fun x hx => by
      right
      rw [x.w620740 hC.w633397 w271445 x0, w802905 x hx]
      obtain ⟨x, rfl⟩ := (w877358.w455234 j).2 x
      rw [(hC.w716734 Ω F F j x _).1, w802905 x ((hr.cls β x).1 (by rwa [h1]))]
      rfl
    have v1 := (hM.coord L Ω F t hb X b S M hm.pre β).2.2.1
    have v2 := hr.v β.1 (M.par β)
    have v3 := hr.v (S.w224517 β).1 (M.par β)
    rw [h3.1] at v2
    rw [h5] at v3
    have hO : j.σ (M.par β) / M.par β ∈ M.v129527 β :=
      ⟨w538570, by rw [map_div₀, v2]; exact div_self_le_one _, by rw [map_div₀, v3]; exact div_self_le_one _⟩
    have r1 := hr.red β.1 β.1 (M.par β) (fun i => M.red i (M.par β)) h3.1 v1.le rfl
    rw [h3.2.1] at r1
    have ha : v089970 φ β.2 = β.2 := by
      have := (h3.2.2 β.2).symm.trans h1
      obtain ⟨i, P⟩ := β
      simpa using this
    have r2 := ((((hA L _ (S.X β.1)).2.2 φ φ).2.2.2.2.2.2 β.2 ha).1 _ ((hV.w978195 v1.le).1 v1)).2
    rw [p2, zpow_one, r1, ← hV.w902229 (v2.trans v1).le v1] at r2
    exact fun x hx => ⟨w538570 x hx, r2 ▸ (hm.value β _ hO).2 x hx⟩
  obtain ⟨x, hx⟩ := hm.w571671 β
  obtain ⟨a1, a2⟩ := one β hβ φ h1 h3 h4.1 x hx
  obtain ⟨a3, w560602⟩ := one _ (S.w093545.2 hβ) φ' h2 h4 (by rw [S.w460929]; exact h3.1) x (M.w506214.2 hx)
  have w531508 := x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 a1 a3
  rw [div_mul_div_comm, ← map_mul, hc, j.comm, ← map_div₀,
    x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526] at w531508
  rw [w531508] at hη
  generalize x.val (j.σ (M.par β) / M.par β) = A at *
  generalize x.val (j.σ (M.par (S.w224517 β)) / M.par (S.w224517 β)) = A' at *
  generalize w645499 φ β.2 = r at *
  generalize w645499 φ' (S.w224517 β).2 = r' at *
  by_contra h
  have e1 : algebraMap L Ω (r * r' - η) = (A * A' - algebraMap L Ω η) -
      ((A - algebraMap L Ω r) * (A' - algebraMap L Ω r') + algebraMap L Ω r * (A' - algebraMap L Ω r') +
        algebraMap L Ω r' * (A - algebraMap L Ω r)) := by
    rw [map_sub, map_mul]
    ring
  refine (b.v328374 (sub_ne_zero.2 h)).not_lt ?_
  rw [e1]
  refine b.1.map_sub_lt hη (b.1.map_add_lt (b.1.map_add_lt ?_ ?_) ?_) <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right a2.le zero_le w560602
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.v179990 _) zero_le w560602
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.v179990 _) zero_le a2

end w439130.w902588.w526801
