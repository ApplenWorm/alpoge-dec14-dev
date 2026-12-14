import P.M31693
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w399838.v999912.w173385
open MvPolynomial Matrix w399838.w693945 Set
open scoped Classical
variable {s a a' r j j' k : ℕ} {ζ : V s} {F : ℕ → ℕ} {R R' : ℕ} {ρ ρ' : ℝ}

section
variable {κ : Type} {P Q : MvPolynomial κ ℂ}
theorem w259845 : w417379 ζ 1 (1 : MvPolynomial κ ℂ) := ⟨1, ⟨by simp, fun m => by rw [coeff_one]; split_ifs <;> simp⟩, by simp⟩
theorem w194167 (h : w417379 ζ R P) (i : κ) : w417379 ζ (R + 1) (P * X i) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  refine ⟨P * X (.inr i), ⟨(totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega), fun m => ?_⟩, by simp⟩
  rw [coeff_mul_X']
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 R.le_succ)
  · rw [abs_zero]; positivity
theorem w494979 (h : w417379 ζ R P) (k : w417379 ζ R' Q) : w417379 ζ (R + R') (P - Q) := by
  obtain ⟨P, ⟨d, c⟩, rfl⟩ := h
  obtain ⟨Q, ⟨d', c'⟩, rfl⟩ := k
  refine ⟨P - Q, ⟨(totalDegree_sub _ _).trans (by omega), fun m => ?_⟩, by simp⟩
  rw [coeff_sub, Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (c m) (c' m))
theorem w139842 (h : w417379 ζ R P) (l : R ≤ R') : w417379 ζ R' P :=
  let ⟨P, ⟨d, c⟩, e⟩ := h; ⟨P, ⟨d.trans l, fun m => (c m).trans (Nat.cast_le.2 l)⟩, e⟩
theorem w594299 (i : κ) : w417379 ζ 2 (X i : MvPolynomial κ ℂ) := one_mul (X i : MvPolynomial κ ℂ) ▸ w194167 w259845 i
end
theorem w280398 (l : ρ ≤ ρ') : w544874 ρ a ⊆ w544874 ρ' a := fun _ h j => ⟨(h j).1, (h j).2.trans_le l⟩
theorem w413949 : w231743 a ⊆ w544874 1000 a := fun _ h j => ⟨(h j).1, (h j).2.trans_lt (by norm_num)⟩
theorem v780494 (i : Fin a) (x : V a) : AnalyticAt ℂ (fun y : V a => y i) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt x
theorem v361912 {f : V a → V r} {x : V a} : AnalyticAt ℂ f x ↔ ∀ i, AnalyticAt ℂ (f · i) x := analyticAt_pi_iff (f := fun i x => f x i)
theorem w412269 {φ : V a → V r} (p : w014574 ζ R ρ φ) (i : Fin r) : w822690 ζ R (w544874 ρ a) (φ · i) := by
  obtain ⟨-, -, m, -, f, -, g, e⟩ := p
  obtain ⟨l, e⟩ := e i
  obtain ⟨Q, w087246, w105579, w358612⟩ := g l
  exact ⟨Q, w087246, w105579, fun x hx => by simpa only [e x hx] using w358612 x hx⟩
theorem w878167 {S : Set (V r)} {Q : ∀ a, (V a → V r) → Prop} {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ R) (d : ι → ℕ)
    (φ : ∀ i, V (d i) → V r) (h1 : ∀ i, v476208 ζ R 1000 (φ i)) (h2 : ∀ p ∈ S, ∃ i, Q _ (φ i) ∧ ∃ x ∈ w231743 (d i), φ i x = p) : w310941 ζ R S Q := by
  let e := (Fintype.equivFin {i // Q _ (φ i)}).symm
  refine ⟨_, (Fintype.card_subtype_le _).trans c, fun n => d (e n).1, fun n => φ (e n).1, fun n => ⟨h1 _, (e n).2⟩, fun p hp => ?_⟩
  obtain ⟨i, q, x⟩ := h2 p hp
  obtain ⟨n, hn⟩ := e.surjective ⟨i, q⟩
  obtain rfl : i = (e n).1 := by rw [hn]
  exact ⟨n, x⟩

structure H (ζ : V s) (F : ℕ → ℕ) (R : ℕ) : Prop where
  (cmp : w720146) (unit : w466965) (w994276 : w770704) (ref : w689938) (ord : w453838) (L : w580223 ζ F) (B : w524132 R)
namespace H
variable (h : H ζ F R) {φ : V a → V r} {ψ : V a' → V a} {S S' : Set (V r)} {Q Q' : ∀ a, (V a → V r) → Prop} {x : ℕ}
include h
theorem le (p : x ≤ F^[j] R) (l : j ≤ k := by omega) : x ≤ F^[k] R :=
  p.trans (Function.monotone_iterate_of_id_le (fun y => (v381367 le_rfl).trans (h.L.w779923.le y)) l R)
theorem w641148 (j : ℕ) : w524132 (F^[j] R) := h.le (j := 0) h.B
theorem v512875 {i : ℕ} (p : x ≤ A i (F^[j] R)) (l : j + 1 ≤ k := by omega) (e : i ≤ 9 := by decide) : x ≤ F^[k] R :=
  h.le (((up p e).trans (h.L.w779923.le _)).trans_eq (Function.iterate_succ_apply' F j R).symm) l
theorem on {P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop} (p : w662836 k P) (j : ℕ) : P ζ (F^[j] R) (F^[k + j] R) :=
  (Function.iterate_add_apply F k j R).symm ▸ p s ζ F _ h.L (h.w641148 j)
theorem w464246 (p : w014574 ζ (F^[j] R) ρ φ) : AnalyticOnNhd ℂ φ (w544874 ρ a) := (h.on h.cmp j a r ρ φ p).1
theorem v858588 (p : w014574 ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : w014574 ζ (F^[k] R) ρ φ := (h.on h.cmp j a r ρ φ p).2.1 _ _ (h.le le_rfl l) le_rfl
theorem v510590 (p : v476208 ζ (F^[j] R) ρ φ) (l : j ≤ k := by omega) : v476208 ζ (F^[k] R) ρ φ := ⟨h.v858588 p.1 l, p.2⟩
theorem v337716 (p : v476208 ζ (F^[j] R) ρ φ) (q : v476208 ζ (F^[j] R) ρ' ψ) (m : MapsTo ψ (w544874 ρ' a') (w544874 ρ a)) : v476208 ζ (F^[4 + j] R) ρ' (φ ∘ ψ) :=
  ⟨(h.on h.cmp j a r ρ φ p.1).2.2.1 _ _ _ q.1 m, fun x hx => by
    rw [fderiv_comp x (h.w464246 p.1 _ (m hx)).differentiableAt (h.w464246 q.1 x hx).differentiableAt]
    exact (p.2 _ (m hx)).comp (q.2 x hx)⟩
theorem w022064 {r' : ℕ} (p : w014574 ζ (F^[j] R) ρ φ) (l : r' ≤ F^[j] R) (f : V a → V r') (P : Fin r' → MvPolynomial (Option (Fin r)) ℂ)
    (n : AnalyticOnNhd ℂ f (w544874 ρ a)) (z : ∀ i, w417379 ζ 9 (P i))
    (e : ∀ x ∈ w544874 ρ a, ∀ i, (v892529 (P i) (φ x)).eval (f x i) = 0 ∧ (v892529 (P i) (φ x)).derivative.eval (f x i) ≠ 0) : w014574 ζ (F^[4 + j] R) ρ f :=
  (h.on h.cmp j a r ρ φ p).2.2.2.2 r' l f P n fun i => ⟨w139842 (z i) (le_trans (by decide) (h.w641148 j)), fun x hx => e x hx i⟩
theorem v888293 (p : w310941 ζ (F^[j] R) S Q) (hs : S' ⊆ S) (hq : ∀ a ψ, Q a ψ → Q' a ψ) (l : j ≤ k := by omega) : w310941 ζ (F^[k] R) S' Q' :=
  let ⟨n, hn, d, φ, h1, h2⟩ := p
  ⟨n, h.le hn l, d, φ, fun i => ⟨h.v510590 (h1 i).1 l, hq _ _ (h1 i).2⟩, fun p hp => h2 p (hs hp)⟩
theorem v011456 {ι : Type} [Fintype ι] (c : Fintype.card ι ≤ F^[j] R) (d : ι → ℕ) (χ : ∀ i, V (d i) → V r)
    (h1 : ∀ i, v476208 ζ (F^[j] R) ρ (χ i)) (W : ∀ i a, (V a → V (d i)) → Prop)
    (hc : ∀ i, w310941 ζ (F^[j] R) (w231743 (d i)) fun a ψ => MapsTo ψ (w544874 1000 a) (w544874 ρ (d i)) ∧ W i a ψ)
    (hp : ∀ p ∈ S, ∃ i, ∃ z ∈ w231743 (d i), χ i z = p ∧ ∀ a ψ, MapsTo ψ (w544874 1000 a) (w544874 ρ (d i)) → W i a ψ → ∀ x ∈ w231743 a, ψ x = z →
      Q a (χ i ∘ ψ)) : w310941 ζ (F^[4 + j] R) S Q := by
  choose n hn b ψ h2 h3 using hc
  refine w878167 (ι := Σ i, Fin (n i)) (h.v512875 (le_trans ?_ (v665522 (j := 0) (h.w641148 j) c le_rfl))) (fun q => b q.1 q.2) (fun q => χ q.1 ∘ ψ q.1 q.2)
    (fun q => h.v337716 (h1 _) (h2 _ _).1 (h2 _ _).2.1) fun p hs => ?_
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_card_nsmul _ _ _ fun i _ => (Fintype.card_fin _).trans_le (hn i)
  · obtain ⟨i, z, hz, rfl, e⟩ := hp p hs
    obtain ⟨m, x, hx, rfl⟩ := h3 i z hz
    exact ⟨⟨i, m⟩, e _ _ (h2 _ _).2.1 (h2 _ _).2.2 x hx rfl, x, hx, rfl⟩
theorem v585129 (j : ℕ) : (1 : ℝ) ≤ F^[j] R := Nat.one_le_cast.2 (le_trans (by decide) (h.w641148 j))
theorem v224196 (j : ℕ) : 1 + 1 / (F^[j] R : ℝ) ≤ 2 := by linarith [(div_le_one (one_pos.trans_le (h.v585129 j))).2 (h.v585129 j)]
theorem w221518 (l : a ≤ F^[j] R) : w310941 ζ (F^[4 + (3 + j)] R) (w231743 a) fun a' ψ => MapsTo ψ (w544874 1000 a') (w544874 (1 + 1 / F^[j] R) a) ∧
    ∀ x ∈ w544874 1000 a', ∀ y ∈ w544874 1000 a', ∀ q : V a → ℂ, AnalyticOnNhd ℂ q (w544874 (1 + 1 / F^[j] R) a) →
      (∀ z ∈ w544874 (1 + 1 / F^[j] R) a, ‖q z‖ ≤ F^[j] R) → ‖q (ψ x) - q (ψ y)‖ < 1 / 2 := by
  obtain ⟨n, hn, d, χ, h1, h2⟩ := h.on h.ref j a l
  refine h.v011456 (ρ := 1000) ((Fintype.card_fin n).trans_le (h.le hn)) d χ (fun i => h.v510590 (h1 i).1) (fun i a ψ => MapsTo ψ (w544874 1000 a) (w544874 2 (d i)) ∧
    ∀ x ∈ w544874 1000 a, ∀ y ∈ w544874 1000 a, ‖ψ x - ψ y‖ ≤ 1 / F^[2 + j] R) (fun i => h.v888293 (h.on h.ref (2 + j) _ (h.le (h1 i).1.1.1)) subset_rfl
      fun _ _ m => ⟨m.1.mono_right (w280398 ((h.v224196 _).trans (by norm_num))), m.1.mono_right (w280398 (h.v224196 _)), m.2⟩) fun p hp => ?_
  obtain ⟨i, z, hz, e⟩ := h2 p hp
  refine ⟨i, z, hz, e, fun b ψ m w _ _ _ => ⟨(h1 i).2.1.comp m, fun x hx y hy q n c => ?_⟩⟩
  have t : w544874 3 (d i) ⊆ w544874 1000 (d i) := w280398 (by norm_num)
  have e1 := h.w994276 _ (q ∘ χ i) _ ((n.comp (h.w464246 (h1 i).1.1) (h1 i).2.1).mono t) (fun u hu => c _ ((h1 i).2.1 (t hu))) _ (w.1 hx) _ (w.1 hy)
  have e2 : 3 * (d i * F^[j] R) ≤ F^[2 + j] R := h.v512875 (v665522 (h.w641148 (1 + j)) (w220534 (h.w641148 _) (by decide))
    (v665522 (j := 0) (h.w641148 _) (h1 i).1.1.1 (h.le le_rfl)))
  have w694113 : 3 * ((d i : ℝ) * F^[j] R) ≤ F^[2 + j] R := by exact_mod_cast e2
  have w033666 := h.v585129 (2 + j)
  refine (e1.trans (mul_le_mul_of_nonneg_left (w.2 x hx y hy) (by positivity))).trans_lt ?_
  rw [mul_one_div, div_lt_iff₀ (by linarith)]
  linarith
end H

end w399838.v999912.w173385
