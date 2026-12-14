module
public import P.M37473
import P.M15416
import P.M07574
import P.M72875
import P.M69934
import P.M26432
public import P.M50171
public import P.M28058
public import P.M40593
public import P.M88393

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
variable [w439130.w181769.v080436]
open w903466
variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}
abbrev _root_.w439130.w181769.w889322 (A : v746865) (n C₀ : ℕ) (s : Sc) := ∀ p : w353565 C₀ s.J, w379801 (p := p.1) (A.res p.1) n s.lam (w439130.w181769.v066965 s)
def _root_.w439130.w181769.w076961 {s : Sc} (𝒮 : w439130.w181769.w889322 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : w353565 C₀ s.J, (w131897 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : w131897 → ℤ) : Prop :=
  w953472 ς fun p => ∀ E, w648824 s E V → dist (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E)) ≤ e
section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {lam η : ℝ} (S : w379801 w103826 n lam η)
end Inc
namespace w076961
variable {s : Sc} {𝒮 : w439130.w181769.w889322 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : w353565 C₀ s.J, (w131897 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : w131897 → ℤ}
theorem _root_.w439130.w181769.w076961.mono (h : w439130.w181769.w076961 𝒮 ς e y x V) {w424522 e' : ℝ} (w772462 : ς ≤ w424522) (he : e ≤ e') : w439130.w181769.w076961 𝒮 w424522 e' y x V :=
  w953472.mono h w772462 fun _ H E hE => (H E hE).trans he
theorem _root_.w439130.w181769.w076961.g (h : w439130.w181769.w076961 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : w328301) :
    w439130.w181769.w076961 𝒮 ς e (g • y) x (w205776 g V) := w953472.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : w131897 → Γ), w205776 g⁻¹ (w205776 g Z) = Z ∧ w205776 g (w205776 g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.w205776 (hV.w205776 g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, w379801.w787094, w484024, _root_.dist_smul]
  exact H _ hat
end w076961
private theorem _root_.w439130.w181769.w334566 (n C₀ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ p : w353565 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [w439130.w181769.w659038,
    w439130.w181769.w861565 (n * (C₀ + 1)) 1 (w439130.w181769.w671588 n C₀) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w580555,
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num))] with s w946225 hl ⟨ht, _, w513829⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * (w439130.w181769.v594492 s)) := by gcongr; exact this.trans (mul_le_mul_of_nonneg_left w946225 (by positivity))
    _ = n * (C₀ + 1) * (w439130.w181769.v594492 s) ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans w513829
set_option linter.unusedVariables false in
theorem _root_.w439130.w181769.w802824 (h₀ : 10 ≤ C₀) (c : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] (w297025 : 4 * c + 5 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : w131897 → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (w851296 (𝒮 p).W)) → w323743 s n C₀ V' →
    v780494 (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → w439130.w181769.w076961 𝒮 ς e y x V → w439130.w181769.w076961 𝒮 ς (e + s.w109547 c) y x V' := by
  filter_upwards [w439130.w181769.w213420 (c + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w334566 n C₀,
    w439130.w181769.w163605 4 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 4 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s w176568 card w513829 hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx w104601 w260862 h
  clear w297025
  refine w953472.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, w405995, w305471⟩ := w104601.2 p
  have w271445 : 0 ≤ s.J⁻¹ := by positivity
  have w437510 : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : w648824 s E₀ V := by
    refine ⟨w405995, (w181844.w268309 w305471 w260862 fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, w398963, w398963, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left w437510 (pow_nonneg w271445 4)]
  have w560302 : v780494 (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (w181844.w268309 w305471 hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left w437510 (pow_nonneg w271445 4), mul_le_mul_of_nonneg_left w437510 (pow_nonneg w271445 3),
        pow_nonneg w271445 3]
  have w755921 : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ w271445 w437510 3).trans (by norm_num)
  have le : w838105 0 (x p) fun E => (1 : ℝ≥0) • w851296 (𝒮 p).W E := by simpa only [one_smul] using v171196.1 (hx p).2
  have move := w670055 (hx p).1 le w405995 hE.1 w560302 w755921
  have w353121 := (w176568 _ _ (pow_nonneg w271445 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [w379801.w739804]
  refine move.trans (le_trans ?_ w353121)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr
variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.w439130.w181769.w769984 (c : ℕ)
    (w297025 : 4 * c + 5 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : w131897 → ℤ),
    (∀ p E, w369767 E → w523772 (x p E) ∧ w225675 (x p E) ≤ 1 ∧ (x p E).v463997 = 0) → w323743 s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → w439130.w181769.w076961 𝒮 ς e y x V →
    ∃ y', IsRat d y' ((w439130.w181769.v594492 s) + 1) B ∧ w439130.w181769.w076961 𝒮 ς (e + s.w109547 c) y' x V := by
  filter_upwards [w439130.w181769.w067572 (c + 1) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w600892,
    w439130.w181769.w759494 h₀,
    w439130.w181769.w028810 100 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w580555,
    w439130.w181769.w665127 2 0 0 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s clip hat hn ht ⟨_, w344057, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx w104601 w772462 he hy h
  clear w297025
  set a := (w439130.w181769.v594492 s).toNNReal
  have ha : (a : ℝ) = (w439130.w181769.v594492 s) := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √(w439130.w181769.v594492 s) ≤ (w439130.w181769.v594492 s) := by
    have : 10 ≤ √(w439130.w181769.v594492 s) := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ (w439130.w181769.v594492 s) by linarith)]
  have w305471 : ∀ p E, w369767 E → dist (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E)) ≤ e →
      dist (A.w420401 p.1 (y.v311397 a)).w219048 ((𝒮 p).v133105 (x p E)) ≤ e + s.w109547 (c + 1) ∧
        |(y.v311397 a).v463997| ≤ e + s.w109547 (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (w344057.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (w560912.w743507 a).dist_le_mul (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E))
    rw [← w379801.w739804, w379801.w380733, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← v746865.w757567] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := w473092 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.w420401 p.1 (y.v311397 a))
      (((𝒮 p).w839020 _).1.trans mean)
    rw [v746865.w194888] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := w953472.w284972 h w772462 hn
  obtain ⟨E, hE⟩ := hat w104601 p
  have mean := (w305471 p E hE.1 (hp E hE)).2
  have w755921 : s.w109547 (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.w109547, Sc.w109547, pow_zero] at small
    rw [Sc.w109547, Sc.w109547] at this
    rw [Sc.w109547]
    linarith
  refine ⟨_, (hy.v311397 hA a).mono (by linarith) le_rfl, w953472.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.w767305]
  exact (w305471 p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem _root_.w439130.w181769.w625418 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 30 * c + 49 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 30 * c + 47 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) {Γ : Type} (Z : w131897 → Γ) (v : A.M.F)
    (R B : ℝ) (w170323 : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (w831599 Z v) ≤ s.w109547 c ∧ w953472 (s.w109547 c) fun p =>
      dist (A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 Z (w170323 p))) ≤ dist (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p)) + s.w109547 c) := by
  obtain ⟨C', w382823, hC'⟩ := w439130.w181769.w319040 hA h₀ (c + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    w439130.w181769.w665127 3 0 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B w170323 w512847 w573381 hR hB
  clear w297025 w382823
  rw [pow_zero, mul_one, add_zero] at small
  have w416359 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.w933342 w512847 v w416359).and
    (eventually_all.2 fun p => Lift.w933342 w512847 (w170323 p) w416359)).exists
  have := Lift.w107745 Z I
  obtain ⟨w, hw, w305471, w610937⟩ := mean (Lift.w790105 Z I) v R B w573381 (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add w305471 hI).trans (by linarith)),
    w610937.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.w099553 (Lift.w790105 Z I) (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p))
  have h₃ := hIP p
  rw [← w379801.w739804, w379801.w623993] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem _root_.w439130.w181769.w073250 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 30 * c + 79 ≤ w439130.w181769.v080436.be) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) (v : A.M.F) (R B : ℝ) (w170323 : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → w953472 (s.w109547 c) fun p =>
      w225675 (w962033 (w170323 p)) ≤ dist (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p)) + s.w109547 c := by
  obtain ⟨C', w382823, hC'⟩ := w439130.w181769.w625418 (n := n) hA h₀ (c + 1) (w439130.w181769.v836415 (by intro _ _; omega))
  filter_upwards [hC',
    w439130.w181769.w665127 2 0 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w194841 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B w170323 w573381 hR hB
  clear w297025 w382823
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, w305471, w610937⟩ := proj 𝒮 (fun _ => ()) v R B w170323 ⟨∅, fun _ _ _ => rfl⟩ w573381
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [w487753, (w999140 v).1 (w518011 w573381.mean)] at w305471
  refine w610937.mono (anti c.le_succ) fun p h => ?_
  rw [w487753] at h
  have := dist_triangle_left ((𝒮 p).v133105 (w962033 (w170323 p))) 0 (A.w420401 p.1 w)
  rw [← w225675, ← w225675, ((𝒮 p).w839020 _).2, (w194888 p.1 w).2, w225675.eq_1 w] at this
  linarith
theorem _root_.w439130.w181769.w552447 (c : ℕ)
    [w439130.w181769.w488775 (C : ℝ)] (w297025 : 36 * c + 183 ≤ w439130.w181769.v080436.be) : ∃ C' : ℕ, C' = 36 * c + 183 ∧ (∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (𝒮 : w439130.w181769.w889322 A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (w226452 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ (w439130.w181769.v594492 s) ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, v050344 (v908891 B.X B.Y) (w226452 p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * (w439130.w181769.v594492 s) ^ 2) (3 * D + s.lam ^ C') ∧ dist w (w831599 B.X w) ≤ s.w109547 c ∧
      w225675 w ≤ 3 * w225675 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ w953472 (s.w109547 c) fun p =>
        let e := 3 * dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) + 20
        let u := w430135 (w938979 (w439130.w181769.v066965 s) s.lam) B (w226452 p)
        dist (B.g 6 • A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 B.w864864 u)) ≤ e ∧ w225675 (w962033 u) ≤ e ∧ w225675 (w962033 (w831599 B.w864864 u)) ≤ e) := by
  obtain ⟨C₁, w382823, pre⟩ := w439130.w181769.w271423 hA h₀ (c + 3) (w439130.w181769.v836415 (by intro _ _; omega))
  obtain ⟨C₂, w104022, proj⟩ := w439130.w181769.w625418 (n := n) hA h₀ (c + 3) (w439130.w181769.v836415 (by intro _ _; omega))
  set m := C₁ + C₂
  refine ⟨m + 1, by omega, ?_⟩
  filter_upwards [pre,
    proj,
    w439130.w181769.w073250 (n := n) hA h₀ (c + 3) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w819090 h₀,
    w439130.w181769.w194841 18 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w861565 1 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w028810 1 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w687751 3 m (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w665127 5 0 c (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w705811]
    with s pre proj w073250 w023496 hl w344057 ht hm w513829 small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D w226452 hq hq' w536605 hz hR hD fix
  clear w297025 w382823 w104022
  have h1 : 1 ≤ s.lam := by linarith
  have w857491 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have w565506 : s.w109547 (c + 3) ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le (c + 3))
  have w000307 : 5 * s.w109547 (c + 3) ≤ s.w109547 c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨w857491 (by omega), w857491 (by omega), by positivity⟩
  have low : 18 ≤ s.lam * (w439130.w181769.v594492 s) ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * (w439130.w181769.v594492 s) ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), w857491 (show c + 1 ≤ c + 2 by omega), w857491 (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left w344057 (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.w048583 B hq hq'] at w536605 ⊢
  obtain ⟨v, w713781, w302683, w501282⟩ := pre (fun i => B.g (w074350 i) • z) R D B.I (w938979 (w439130.w181769.v066965 s) s.lam) (fun _ => hz.g hA _)
    (hR.trans (w857491 (by omega))) hD w536605 (w439130.w181769.w608626 (by linarith))
  obtain ⟨u, w330792, w798197, w929227⟩ := proj 𝒮 (w886509 B.I) v _ _ (fun p => w512847 p.1 (fun i => (w074350 i : ℤ))
    (fun i => B.g (w074350 i) • w226452 p) 6 ⊞₂ w938979 (w439130.w181769.v066965 s) s.lam • w457746 (𝒮 p).W B.I) (w824000 _).1 w713781 (by linarith)
    (by linarith)
  have w325444 : Loc B.w864864 := Loc.w205776 ⟨_, w542097 q B.w688841⟩ _
  obtain ⟨w, w896664, w577344, w804675⟩ := proj 𝒮 B.w864864 u _ _ (fun p => w430135 (w938979 (w439130.w181769.v066965 s) s.lam) B (w226452 p)) w325444 w330792
    (by linarith) (by linarith)
  have w763732 := w073250 𝒮 u _ _ (fun p => w430135 (w938979 (w439130.w181769.v066965 s) s.lam) B (w226452 p)) w330792 (by linarith) (by linarith)
  have w024906 := w073250 𝒮 w _ _ (fun p => w831599 B.w864864 (w430135 (w938979 (w439130.w181769.v066965 s) s.lam) B (w226452 p))) w896664 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (w896664.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((w501282.v873474 w929227).v873474 w804675).v873474 w763732).v873474 w024906).mono (by linarith) ?_⟩
  ·
    have cc := (w140289 (X := A.M.F) B.w864864).1.w014900 (w140289 B.w864864).2
    rw [← _root_.dist_smul (B.g 6), w622988, smul_inv_smul]
    exact ((v767560.w655158 cc w (v767560.w441289 cc u)).trans w577344).trans (by linarith [pos (c + 3)])
  · have w902116 : ∀ (g : w328301) (y : A.M.F), w225675 (g • y) = w225675 y := fun g y => by
      rw [w225675, w225675, ← _root_.dist_smul g y, w834850]
    have h₁ := Lift.w775217 B.w864864 u
    have h₂ := Lift.w775217 (w886509 B.I) v
    simp only [w902116, Fin.sum_univ_three] at w302683 ⊢
    unfold w225675 at h₁ h₂ w302683 ⊢
    linarith [dist_triangle w (w831599 B.w864864 u) 0, dist_triangle u (w831599 (w886509 B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).v133105 (B.g (w074350 i) • w226452 p)
    rw [← Lift.w664140 B hq hq' (w023496 p) _ (fix p), w379801.w046540, w379801.w460046, w379801.w847150,
      w379801.w233226 _ (w085346 (w023496 p))] at h₂
    have w501155 : ∀ g : w328301, dist (A.w420401 p.1 (g • z)) ((𝒮 p).v133105 (g • w226452 p)) = dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) :=
      fun g => by rw [w484024, w379801.w787094, _root_.dist_smul]
    simp only [w501155, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [w484024, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩
end w357961.w080701
