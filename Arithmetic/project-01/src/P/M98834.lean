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
  refine (w541174 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((w902014 (top z (v498322 z)) fun ω =>
    (∏ p, c.T (top z ((v498322 z).succAbove p)) (v989340 z p)) * u.T ω (v073241 z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (w184558 _)).trans (mul_assoc ..)

theorem w346341 : (sym c u n l q).v764731 z = u.v764731 (v073241 z) + ∑ p, c.v764731 (v989340 z p) := by
  refine (w008458 0 (w643929 c n 0 0) u (fun β α => w344779 (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.w579066) (Fintype.sum_sum_type
    fun v => (w643929 c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (w643929 c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (w643929 c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (v989340 z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [v879065.v764731, sum_add_distrib]
end w223371

variable {c u} in
theorem w526162 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', w399353⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 w399353
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (w625279 z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem w482841 (δ h : ℝ) : v970709 δ (w643929 c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine w581839 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (w703572 h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem w373459 (δ h : ℝ) :
    (v970709 0 (w643929 c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : v297605) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [w744290, add_zero]
  refine w581839 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((w703572 h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem w736294 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : v297605) :
    (sym c u n l q').w830936 F ≤ (sym c u n l q).w830936 F + dist q q' * Real.log (n + 1) := by
  have h := w274689 F (sym c u n l q) (w526162 n l q hc hu) (w513419 c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) w573381
    exacts [absurd rfl w573381, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (w513419 c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem w048217 : (sym c u n l !₂[0, l]).w671985 ((v970709 l (v879065.v425603 A) u).mul (w412903 l c n)) := by
  refine w933345 (fun z => Sum.rec (w386586 l u (top z (v498322 z)) (v073241 z))
    (w411066 l c (fun p => top z ((v498322 z).succAbove p)) (v989340 z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ v498322 x₁ = v498322 x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (w625279 z).trans (congrArg₂ (· * ·) (w030558 l u ..) (w401998 l c n ..)).symm
  · exact ((w346341 z).trans
      ((w190916.w974871 ..).trans (congrArg₂ (· + ·) (w857544 l u ..) (w649617 l c n ..))).symm).le

variable {c u} in
theorem w154181 (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).w830936 F ≤
    (v970709 l (v879065.v425603 A) u).w830936 F + n * (v970709 l (v879065.v425603 A) c).w830936 F := by
  have h := (w048217 c u n l).w015842 F (w526162 n l _ hc hu)
  rwa [w930260.w498572 F (w023125 l hu) (w371774 l n hc), w583631 F l n hc] at h

abbrev w594093 : w930260 := (sym c c n l 0).w426217 (M := Fin (n + 1)) (w513419 c c n l 0) (fun i => i) c.d

abbrev v114596 : w930260 := w930260.v791575 (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem w997845 : (w594093 c n l).w671985 ((v114596 c n).mul (w412903 l c (n + 1))) := by
  let s (z : ∀ v, (w594093 c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (w594093 c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (w594093 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (v073241 (s z) v) (fun p => v989340 (s z) p v) j
  have hw (z) (h : ∀ v, i z v = v498322 (s z)) :
      w z (v498322 (s z)) = v073241 (s z) ∧ ∀ p, w z ((v498322 (s z)).succAbove p) = v989340 (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (w594093 c n l).T z = w344779 (∀ v, i z v = v498322 (s z)) * (sym c c n l 0).T (s z) := w184558 _
  refine w933345 (fun z => Sum.rec (Option.rec (v498322 (s z)) (i z)) (w411066 l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : v073241 (s x₁) v = v073241 (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : v989340 (s x₁) p v = v989340 (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (v114596 c n).T (Option.rec (v498322 (s z)) (i z)) = w344779 (∀ v, i z v = v498322 (s z)) := by
      refine (w184558 1).trans ((mul_one _).trans (congrArg w344779 (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (w401998 l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = v498322 (s z)
    · rw [w625279, Fin.prod_univ_succAbove _ (v498322 (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [w656982 h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = v498322 (s z) := w154526.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (v114596 c n).v764731 x = 0 := (add_zero _).trans sum_const_zero
    refine (w930260.w587317 _ _ _ _ z).trans_le (ge_of_eq
      ((w190916.w974871 ..).trans ((congrArg₂ (· + ·) (hU _) (w649617 l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (v498322 (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (w346341 (s z)).symm

variable {c} in
theorem w431928 (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.w570589 ≤ R) : (sym c c n l 0).w830936 F ≤
    (n + 1) * (v970709 l (v879065.v425603 A) c).w830936 F + Real.pi * R * Real.log (n + 1) := by
  have h := ((w930260.w946311 ..).trans (w997845 c n l)).w015842 F (w526162 n l 0 hc hc)
  have h0 : 0 ≤ R := c.w806102.trans hR
  have hU : (v114596 c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((w184558 1).trans (mul_one _)).trans_ne (w154526.2 fun _ _ => rfl)⟩
  have hV : w844658 (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (w013001 _ (fun _ => 0) h0 ?_).trans_eq (by rw [w848425, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.w920438 v).trans hR)]
  rw [w930260.w498572 F hU (w371774 l _ hc), w583631 F l _ hc, w930260.w383758, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem w896495 (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.v563462 s) n l !₂[0, t * l]).w830936 F ≤
      s * (sym c c n l 0).w830936 F + t * (sym c (c.v563462 0) n l !₂[0, l]).w830936 F := by
  let b := sym c (c.v563462 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (w930260.w830936 F) (w581839 (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (w836250 F (sym c c n l 0) (w526162 n l 0 hc hc) _ b.y _ b.wt _ b.w579066 hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : v297605) + t • !₂[0, l]
      rw [smul_zero, zero_add, w738390]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.w579066 + s * c.w579066 = s * (n * c.w579066 + c.w579066) + t * (n * c.w579066 + 0 * c.w579066)
    linear_combination -(n * c.w579066) * hst

end w357961.v174784.w034888
