module

public import P.M42797
public import P.M30559

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w740556

variable {F : Flat} {I : Finset w656522} {x : w142571 w656522} {j : ℕ}

theorem w333860 (I : Finset w656522) : ∀ᶠ j in (v706521 : Filter ℕ), Nonempty (w731238 I j) :=
  ((eventually_ge_atTop #I).mono fun _ => w731238.v221347).filter_mono Nat.hyperfilter_le_atTop

theorem w381936 [Nonempty (w731238 I j)] (x : w142571 w656522) : ∃ ω, (w928243 I j x).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty (w731238 I j)›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (w928243 I j x).T ω (Option.rec ω fun e => ω.w501155 (x e)) = 0 := congrFun h _
  simp [w928243, w936871] at h1

theorem w308341 (I : Finset w656522) (x : w142571 w656522) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun j => ((w928243 I j x).v563462 a).w570589) atTop (𝓝 0) := by
  simpa only [v879065.w283652 _ ha, mul_zero] using (w957591 I x).const_mul a

theorem w930101 (hF : F.w735106) (hx : x.v818032) (w573381 : w495768 F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (v908891 s (v879065.v425603 _) ((w928243 I j x).v563462 (s * a))).ex F s) v706521
      (𝓝 (Real.exp (a ^ 2 * w894781 I x ^ 2 / 2))) := by
  refine (w573381.one a ha).congr fun j => ?_
  have h := w930260.w069271 F (G := 1) hF (v908891 1 (v879065.v425603 _) ((w928243 I j x).v563462 a)) hs
  rw [← w575474, w644428, w429633, mul_one] at h
  rw [h]
  exact le_antisymm (w930260.w671985.w222813 F (w264072 (v879065.w671985.v419109 _) (w810723 hx ha).1) one_pos)
    (w930260.w671985.w222813 F (w264072 (v879065.w671985.v419109 _) (w810723 hx ha).2) one_pos)

theorem w766370 (hF : F.w735106) (hx : x.v818032) (w573381 : w495768 F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) :
    Tendsto (fun j => (v908891 s (v879065.v425603 _) ((w928243 I j x).v563462 (s * a))).w830936 F) v706521
      (𝓝 (s * (a ^ 2 * w894781 I x ^ 2 / 2))) := by
  have h := ((w930101 hF hx w573381 hs ha).log (Real.exp_pos _).ne').const_mul s
  rw [Real.log_exp] at h
  refine h.congr' ((w333860 I).mono fun j hj => ?_)
  beta_reduce
  rw [w623490 F (w088745 s (by exact w381936 x)), Real.log_exp, mul_div_cancel₀ _ hs.ne']

theorem w479561 (hF : F.w735106) (hx : x.v818032) (w573381 : w495768 F I x) {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (β : ℝ) : Tendsto (fun j => (w828418 s ((w928243 I j x).v563462 (s * a)) (s * β)).ex F s) v706521
      (𝓝 (w761973 (a * w894781 I x) β 0)) := by
  refine (w573381.two a ha β).congr fun j => ?_
  have h := w616342 F hF hs 1 1 (fun _ : Unit => v879065.v425603 _)
    (fun o : Bool => if o then ((w928243 I j x).v563462 a).up β else v879065.v425603 _) fun _ _ => 1
  simp only [apply_ite (v879065.v563462 · s), w644428, w798042, w429633, mul_one] at h
  rw [w828418, h]
  refine le_antisymm (w930260.w671985.w222813 F (w590455 (fun _ => v879065.w671985.v419109 _) (fun o => ?_) _) one_pos)
    (w930260.w671985.w222813 F (w590455 (fun _ => v879065.w671985.v419109 _) (fun o => ?_) _) one_pos)
  · cases o
    · exact v879065.w671985.v419109 _
    · exact (w810723 hx ha).1.up le_rfl
  · cases o
    · exact v879065.w671985.v419109 _
    · exact (w810723 hx ha).2.up le_rfl

end w357961.v174784.w740556
