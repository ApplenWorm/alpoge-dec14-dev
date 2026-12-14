module

public import P.M41636
public import P.M94262

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w034888
open Flat (w844658)

variable (F : Flat) {A : Type} [Fintype A] (c u : v879065 A) (n : ℕ) (l : ℝ) (q : v297605)

def sym : w930260 :=
  { v970709 0 (w643929 c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev w513419 : (sym c u n l q).V := .inl (.inl false)

section w223371
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def v498322 : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def v989340 (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def v073241 (v : u.L) : u.X v := z (.inr v)

theorem w625279 : (sym c u n l q).T z =
    u.T (top z (v498322 z)) (v073241 z) * ∏ p, c.T (top z ((v498322 z).succAbove p)) (v989340 z p) := by
  refine (w541174 0 (w643929 c n 0 0) u z).trans ?_
  simp only [w643929, w184558, mul_assoc, w902014]
  exact mul_comm _ _

theorem w346341 : (sym c u n l q).v764731 z = u.v764731 (v073241 z) + ∑ p, c.v764731 (v989340 z p) := by
  refine (w008458 0 (w643929 c n 0 0) u (fun β α => w344779 (β = α)) z).trans ?_
  rw [add_comm]
  congr 1
  refine (congrArg (· + _) (Fintype.sum_sum_type (α₁ := Bool) (α₂ := Fin n × c.L) _)).trans ?_
  simp [v879065.v764731, w643929, v989340, Fintype.sum_prod_type, sum_add_distrib]
end w223371

variable {c u} in
theorem w526162 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, h⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨ω', h'⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h'
  refine Function.ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => (Fin.cons ω' fun _ => ω : Fin (n + 1) → A)
    | .inl (.inr p) => x p.2
    | .inr v => x' v, ?_⟩
  rw [w625279]
  refine mul_ne_zero hx' (prod_ne_zero_iff.2 fun p _ => ?_)
  exact hx

theorem w482841 (δ h : ℝ) : v970709 δ (w643929 c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine w581839 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · exact zero_add _
  · show !₂[0, h] + !₂[0, δ] = !₂[0, δ + h]
    rw [w703572, add_comm h δ]
  · exact sub_add_cancel _ _
  · rfl

theorem w373459 (δ h : ℝ) :
    (v970709 0 (w643929 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  refine w581839 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · show 0 + !₂[0, 0] + !₂[0, δ] = !₂[0, δ]
    rw [w744290, zero_add, zero_add]
  · show !₂[0, h] + !₂[0, 0] + !₂[0, δ] = !₂[0, δ + h]
    rw [w744290, add_zero, w703572, add_comm h δ]
  · show c.d _ - !₂[0, δ] + !₂[0, 0] + !₂[0, δ] = c.d _
    rw [w744290, add_zero, sub_add_cancel]
  · rfl

variable {c u} in
theorem w736294 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : v297605) :
    (sym c u n l q').w830936 F ≤ (sym c u n l q).w830936 F + dist q q' * Real.log (n + 1) := by
  refine (w274689 F (sym c u n l q) (w526162 n l q hc hu) (w513419 c u n l q) (sym c u n l q').y
    (by rintro (((_ | _) | _) | _) h <;> first | exact (h rfl).elim | rfl)).trans_eq ?_
  show _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) = _
  rw [Fintype.card_fin, Nat.cast_succ]

theorem w048217 : (sym c u n l !₂[0, l]).w671985 ((v970709 l (v879065.v425603 A) u).mul (w412903 l c n)) := by
  refine w933345 (fun z v => match v with
    | .inl v => w386586 l u (top z (v498322 z)) (v073241 z) v
    | .inr v => w411066 l c (fun p => top z ((v498322 z).succAbove p)) (v989340 z) v) ?_
    (fun z => (w625279 z).trans (congrArg₂ (· * ·) (w030558 l u _ _).symm (w401998 l c n _ _).symm))
    fun z _ => by
      rw [w190916.w974871, w346341]
      exact (congrArg₂ (· + ·) (w857544 l u (top z (v498322 z)) (v073241 z))
        (w649617 l c n (fun p => top z ((v498322 z).succAbove p)) (v989340 z))).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (v498322 x₁) = top x₂ (v498322 x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((v498322 x₁).succAbove p) = top x₂ ((v498322 x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (fun i : Fin (n + 1) => i.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
theorem w154181 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).w830936 F ≤
    (v970709 l (v879065.v425603 A) u).w830936 F + n * (v970709 l (v879065.v425603 A) c).w830936 F :=
  ((w048217 c u n l).w015842 F (w526162 n l _ hc hu)).trans_eq (by
    rw [w930260.w498572 F (w023125 l hu) (w371774 l n hc), w583631 F l n hc])

abbrev w594093 : w930260 := (sym c c n l 0).w426217 (M := Fin (n + 1)) (w513419 c c n l 0) (fun i => i) c.d

abbrev v114596 : w930260 := w930260.v791575 (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem w997845 : (w594093 c n l).w671985 ((v114596 c n).mul (w412903 l c (n + 1))) := by
  classical
  let w (z : ∀ v, (w594093 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (z (.inr v)) (z (.inl (.inr v)))
      (fun p => z (.inl (.inl (.inr (p, v))))) j
  have hw (z : ∀ v, (w594093 c n l).X v)
      (hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false)))) :
      w z (z (.inl (.inl (.inl false)))) = (fun v => z (.inl (.inr v))) ∧
        ∀ p, w z (Fin.succAbove (z (.inl (.inl (.inl false)))) p) =
          fun v => z (.inl (.inl (.inr (p, v)))) :=
    ⟨funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_same _ _ _,
      fun p => funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_succAbove _ _ _ _⟩
  refine w933345 (fun z v => match v with
    | .inl o => o.elim (z (.inl (.inl (.inl false)))) fun v => z (.inr v)
    | .inr v => w411066 l c (z (.inl (.inl (.inl true)))) (w z) v) ?_ (fun z => ?_) fun z h0 => ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have w694113 : ∀ p, x₁ (.inl (.inl (.inr (p, v)))) = x₂ (.inl (.inl (.inr (p, v)))) :=
        fun p => h _ rfl
      show w x₁ j v = w x₂ j v
      simp only [w, h (.inr v) rfl, h (.inl (.inr v)) rfl, w694113]
  · show (if _ then _ else _) = (if _ then _ else _) * (w412903 l c (n + 1)).T (w411066 l c _ (w z))
    refine Eq.trans ?_ (congrArg (_ * ·) (w401998 l c (n + 1) _ _).symm)
    split_ifs with hA hB hB
    · obtain ⟨h1, h2⟩ := hw z hA
      rw [one_mul]
      refine (w625279 _).trans ?_
      rw [Fin.prod_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
      simp only [h2]
      rfl
    · refine absurd ?_ hB
      rintro (_ | a) (_ | b)
      exacts [rfl, (hA b).symm, hA a, (hA a).trans (hA b).symm]
    · exact (hA fun v => hB (some v) none).elim
    · rw [zero_mul]
  · have hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false))) := by
      by_contra hz
      exact h0 (by
        show (if _ then _ else _) = _
        split_ifs with h <;> first | rfl | exact (hz h).elim)
    obtain ⟨h1, h2⟩ := hw z hz
    refine le_of_eq (((w930260.w587317 _ _ _ _ z).trans (w346341 _)).trans
      (Eq.trans ?_ (w190916.w974871 _ _ _).symm))
    refine Eq.trans ?_ ((congrArg (· + _)
      (by simp [v114596, w930260.v764731, w930260.v791575] : (v114596 c n).v764731 _ = 0)).trans (zero_add _)).symm
    refine Eq.trans ?_ (w649617 l c (n + 1) (z (.inl (.inl (.inl true)))) (w z)).symm
    rw [Fin.sum_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
    simp only [h2]
    rfl

variable {c} in
theorem w431928 (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.w570589 ≤ R) : (sym c c n l 0).w830936 F ≤
    (n + 1) * (v970709 l (v879065.v425603 A) c).w830936 F + Real.pi * R * Real.log (n + 1) := by
  have w221876 : 0 ≤ R := c.w806102.trans hR
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  have hV : w844658 (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (w013001 _ (fun _ => 0) w221876 ?_).trans_eq (by rw [w848425, zero_add])
    rintro (_ | v)
    · simpa using w221876
    · simpa using (c.w920438 v).trans hR
  have w713276 : (v114596 c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)), by simp [v114596, w930260.v791575]; exact one_ne_zero⟩
  have h1 := ((w930260.w946311 (sym c c n l 0) (w513419 c c n l 0) (fun i : Fin (n + 1) => i)
    c.d).trans (w997845 c n l)).w015842 F (w526162 n l 0 hc hc)
  rw [w930260.w498572 F w713276 (w371774 l (n + 1) hc), w930260.w383758 F, w583631 F l (n + 1) hc,
    Fintype.card_fin, Nat.cast_succ] at h1
  linarith [mul_le_mul_of_nonneg_right hV hL]

variable {c} in
theorem w896495 (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.v563462 s) n l !₂[0, t * l]).w830936 F ≤
      s * (sym c c n l 0).w830936 F + t * (sym c (c.v563462 0) n l !₂[0, l]).w830936 F := by
  refine le_of_eq_of_le (congrArg (w930260.w830936 F) (w581839 (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (w836250 F (sym c c n l 0) (w526162 n l 0 hc hc) _ (sym c (c.v563462 0) n l !₂[0, l]).y _
      (sym c (c.v563462 0) n l !₂[0, l]).wt _ (sym c (c.v563462 0) n l !₂[0, l]).w579066 hs ht hst)
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : v297605) + t • !₂[0, l]
      rw [smul_zero, zero_add, w738390]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show c.wt v x = s * c.wt v x + t * c.wt v x
      linear_combination (-c.wt v x) * hst
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · show (n : ℝ) * c.w579066 + s * c.w579066 = s * (n * c.w579066 + c.w579066) + t * (n * c.w579066 + 0 * c.w579066)
    linear_combination (-(n * c.w579066)) * hst

end w357961.v174784.w034888
