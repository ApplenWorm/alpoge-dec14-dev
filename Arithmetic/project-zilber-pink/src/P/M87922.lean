module

public import P.M14040
import P.M15416
import P.M27176
import P.M72875
import P.M69934
import P.M26432

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w323743 w542097 w473092 w067572 w759494 w999140)
export _root_.w357961.w080701 (w518011 w438667 w716020 w437213 w497121 w487753)
export _root_.w357961.w080701 (w484024)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w323743
export _root_.w357961.w080701.w323743 (hat)
end w357961.w534253.w357961.w080701.w323743
namespace w357961.w534253.w357961.w080701.Lift
export _root_.w357961.w080701.Lift (w933342 w107745 w319040 w123375 w099553 w790105)
end w357961.w534253.w357961.w080701.Lift
namespace w357961.w534253.w357961.w080701.w181844
export _root_.w357961.w080701.w181844 (w268309)
end w357961.w534253.w357961.w080701.w181844
namespace w357961.w534253.w357961.w080701.w953472
export _root_.w357961.w080701.w953472 (w284972 mono)
end w357961.w534253.w357961.w080701.w953472
namespace w357961.w534253.w357961.w080701.w353565
export _root_.w357961.w080701.w353565 (v327114)
end w357961.w534253.w357961.w080701.w353565
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466

variable {A : v746865} {d : v622112 A} {C : ℝ} {n C₀ : ℕ}

abbrev w889322 (A : v746865) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : w353565 C₀ s.J, w379801 (p := p.1) (A.res p.1) n s.lam s.v066965
def w076961 {s : Sc} (𝒮 : w889322 A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : w353565 C₀ s.J, (w131897 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : w131897 → ℤ) : Prop :=
  w953472 ς fun p => ∀ E, w648824 s E V → dist (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {w103826 : w630197 p} {lam η : ℝ} (S : w379801 w103826 n lam η)
theorem w379801.w739804 (x y : S.W.M.F) : dist (S.v133105 x) (S.v133105 y) = dist x y :=
  (w322504.w483992 S.φ S.w553964).dist_eq x y
theorem w379801.w046540 (x y : S.W.M.F) : S.v133105 (x ⊞₂ y) = S.v133105 x ⊞₂ S.v133105 y :=
  w322504.w127528 _ _ x y
theorem w379801.w460046 (c : ℝ≥0) (x : S.W.M.F) : S.v133105 (c • x) = c • S.v133105 x :=
  w322504.w919229 _ _ c x
theorem w379801.w787094 (g : w328301) (x : S.W.M.F) : S.v133105 (g • x) = g • S.v133105 x :=
  S.w436187 g x
theorem w379801.w380733 (a : ℝ≥0) (x : S.W.M.F) : S.v133105 (x.v311397 a) = (S.v133105 x).v311397 a :=
  w322504.w612431 _ _ a x
theorem w379801.w839020 (x : S.W.M.F) : (S.v133105 x).v463997 = x.v463997 ∧ w225675 (S.v133105 x) = w225675 x :=
  ⟨w322504.w028751 _ _ x, w438667 _ _ x⟩
theorem w379801.w272226 : S.v133105 0 = 0 :=
  w322504.w608777 _ _
theorem w379801.w740514 {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) : S.v133105 (w851296 S.W Z) = w851296 w103826 Z :=
  S.w064779 _ (w437213 h)
theorem w379801.w847150 (I : Finset v642603) : S.v133105 (w457746 S.W I) = w457746 w103826 I :=
  S.w064779 _ (w497121 I)
theorem w379801.w623993 (Γ : Subgroup w328301) [Finite Γ] (x : S.W.M.F) :
    S.v133105 (v767560.proj {y | ∀ g ∈ Γ, g • y = y} x) =
      v767560.proj {y | ∀ g ∈ Γ, g • y = y} (S.v133105 x) := by
  have := Fintype.ofFinite Γ
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g : Γ => isometry_smul _ (g : w328301)⟩
  have : IsIsometricSMul Γ w103826.M.F := ⟨fun g : Γ => isometry_smul _ (g : w328301)⟩
  have e : ∀ (X : Type) [MulAction w328301 X],
      {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    fun _ _ => Set.ext fun y => ⟨fun h g => h g.1 g.2, fun h g hg => h ⟨g, hg⟩⟩
  have h1 : ∑ _g ∈ (Finset.univ : Finset Γ), (1 / Fintype.card Γ : ℝ) = 1 := by simp
  rw [e, e, ← v767560.w304316 x, ← v767560.w304316 (S.v133105 x)]
  refine (v767560.w864220 _ _ _ (fun _ _ => by positivity) h1
    (w322504.w483992 S.φ S.w553964)).trans ?_
  congr 1
  funext g
  exact S.w436187 (g : w328301) x
theorem w379801.w233226 {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.v133105 (w512847 p c z s) = w512847 p c (fun v => S.v133105 (z v)) s :=
  (w342852 p hc S.φ S.w553964 z s).symm
end Inc

namespace w076961
variable {s : Sc} {𝒮 : w889322 A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : w353565 C₀ s.J, (w131897 → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : w131897 → ℤ}
theorem mono (h : w076961 𝒮 ς e y x V) {w424522 e' : ℝ} (w772462 : ς ≤ w424522) (he : e ≤ e') :
    w076961 𝒮 w424522 e' y x V :=
  w953472.mono h w772462 fun _ hp E hE => (hp E hE).trans he
theorem g (h : w076961 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : w328301) :
    w076961 𝒮 ς e (g • y) x (w205776 g V) :=
  w953472.mono h le_rfl fun p hp E hE => by
    have hat : w648824 s (w205776 g⁻¹ E) V := by simpa only [w849039.w037094] using hE.w205776 (hV.w205776 g) g⁻¹
    rw [← w849039.w857777 g E, ← hx p g _ hat.1, w379801.w787094, w484024, _root_.dist_smul]
    exact hp _ hat
end w076961
private theorem w334566 (n C₀ : ℕ) : ∀ᶠ s : Sc in v620471, ∀ p : w353565 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [w028810 1, w861565 (n * (C₀ + 1)) 1, w687751 1 1, w163605 1] with s ht hl w513829 hJ1 p
  have w632629 : 0 < s.J := by linarith
  have lp : Real.log (p.1 : ℕ) ≤ Real.log 2 + C₀ * s.t := by
    rw [Sc.t, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
set_option linter.unusedVariables false in
theorem w802824 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (ς e : ℝ)
    (y : A.M.F) x (V V' : w131897 → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (w851296 (𝒮 p).W)) → w323743 s n C₀ V' →
    v780494 (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → w076961 𝒮 ς e y x V →
    w076961 𝒮 ς (e + s.w109547 c) y x V' := by
  filter_upwards [w163605 4, w194841 4, w213420 (c + 1), w334566 n C₀, w705811] with
    s w513829 hl w176568 card ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx hV' w260862 h
  refine w953472.mono h le_rfl fun p hp E hE => ?_
  obtain ⟨E₁, u₁, h₁⟩ := hV'.2 p
  have i : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) w513829
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  have k : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg i0 4]
  have hat : w648824 s E₁ V :=
    ⟨u₁, (w181844.w268309 h₁ w260862 fun ω a b => by simp_all [w398963]).trans (by linarith)⟩
  have F : w849039.w631239 (ZMod ((p.1 : ℕ) ^ n)) (2 * s.J⁻¹ ^ 4) (s.w109547 c) :=
    ⟨by nlinarith [pow_le_pow_left₀ i0 i 4], (mul_le_mul_of_nonneg_right
      (hl.trans (le_self_pow₀ (by linarith) (by omega))) (Real.sqrt_nonneg _)).trans
      ((w176568 _ _ (by positivity) (by rw [pow_succ]; nlinarith [pow_nonneg i0 3]) (card p)).trans
        (anti (by omega)))⟩
  have := F.w734719 (ϱ := 1) (hx p).1 (by simpa only [one_smul] using (hx p).2) u₁ hE.1
    (w849039.w369835 ⟨u₁, h₁.trans (by linarith [pow_nonneg i0 5])⟩ hE)
  rw [NNReal.coe_one, one_mul] at this
  linarith [dist_triangle (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E₁)) ((𝒮 p).v133105 (x p E)),
    w379801.w739804 (𝒮 p) (x p E₁) (x p E), hp E₁ hat]
variable (hA : w339979 d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem w769984 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x
    (V : w131897 → ℤ), (∀ p E, w369767 E → w523772 (x p E) ∧ w225675 (x p E) ≤ 1 ∧ (x p E).v463997 = 0) →
    w323743 s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → w076961 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ w076961 𝒮 ς (e + s.w109547 c) y' x V := by
  filter_upwards [w580555, w028810 100, w194841 2, w067572 (c + 1), w323743.hat, w759494 h₀,
    w705811] with
    s ⟨_, w326185, _⟩ w715732 w667311 clip w104601 w716020 ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx hV w772462 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have t1 : s.w109547 (c + 1) ≤ 1 / 2 := (anti (by omega : 1 ≤ c + 1)).trans
    (by rw [Sc.w109547, pow_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have w380798 : 10 ≤ √s.t := (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith)
  have step : ∀ p E, w648824 s E V → dist (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E)) ≤ e →
      dist (A.w420401 p.1 (y.v311397 a).w219048) ((𝒮 p).v133105 (x p E)) ≤ e + s.w109547 (c + 1) ∧
        |(y.v311397 a).v463997| ≤ e + s.w109547 (c + 1) := by
    intro p E hE hd
    obtain ⟨sg, n1, m0⟩ := hx p E hE.1
    have k := w473092 (show v296260 ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
      ((A.w420401 p.1 y).v311397 a) ((((𝒮 p).w839020 _).1).trans m0)
    have q := clip (x p E) a sg
      (by rw [ha, pow_succ]; nlinarith [one_le_pow₀ (by linarith : 1 ≤ s.lam) (n := c)])
      (by rw [ha]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ s.t), w603083 (x p E)])
    rw [← w379801.w739804 (𝒮 p), w379801.w380733, dist_comm] at q
    have l := (w560912.w743507 a).dist_le_mul (A.w420401 p.1 y) ((𝒮 p).v133105 (x p E))
    rw [Lift.w767305, v746865.w757567, ← (w194888 p.1 (y.v311397 a)).1, v746865.w757567]
    simp only [NNReal.coe_one, one_mul] at l
    constructor <;> linarith [k.1, k.2,
      dist_triangle ((A.w420401 p.1 y).v311397 a) (((𝒮 p).v133105 (x p E)).v311397 a) ((𝒮 p).v133105 (x p E))]
  obtain ⟨p, hp⟩ := w953472.w284972 h w772462 w716020
  obtain ⟨E, hE⟩ := w104601 hV p
  have := (step p E hE (hp E hE)).2
  exact ⟨_, (hy.v311397 hA a).mono (by rw [ha]; linarith) le_rfl, w953472.mono h le_rfl fun p hp E hE =>
    (step p E hE (hp E hE)).1.trans (by linarith [anti (by omega : c ≤ c + 1)])⟩
theorem w625418 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) {Γ : Type} (Z : w131897 → Γ)
    (v : A.M.F) (R B : ℝ) (w170323 : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c →
    B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (w831599 Z v) ≤ s.w109547 c ∧ w953472 (s.w109547 c) fun p =>
      dist (A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 Z (w170323 p))) ≤
        dist (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p)) + s.w109547 c := by
  obtain ⟨C', hC'⟩ := Lift.w319040 hA h₀ (c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', w194841 1, w665127 3 0 c, w705811] with
    s mean hl w823203 ⟨_, _, pos, anti⟩ 𝒮 Γ Z v R B w170323 w512847 w573381 hR hB
  have := w353565.v327114 C₀ s.J
  obtain ⟨I, hI, hIp⟩ := ((Lift.w933342 w512847 v (pos (c + 2))).and
    (Filter.eventually_all.2 fun p => Lift.w933342 w512847 (w170323 p) (pos (c + 2)))).exists
  have := Lift.w107745 Z I
  obtain ⟨w, hw, d₁, w072617⟩ :=
    mean (Lift.w790105 Z I) v R B w573381 (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [pow_zero, mul_one, add_zero] at w823203
  have := anti (by omega : c + 1 ≤ c + 2)
  refine ⟨w, hw, by linarith [dist_triangle w (Lift.w123375 (Lift.w790105 Z I) v) (w831599 Z v)],
    w072617.mono (by linarith [pos (c + 1)]) fun p hp => ?_⟩
  have := hIp p
  rw [← w379801.w739804 (𝒮 p), w379801.w623993] at this
  linarith [Lift.w099553 (Lift.w790105 Z I) (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p)),
    dist_triangle4 (A.w420401 p.1 w)
    (Lift.w123375 (Lift.w790105 Z I) (A.w420401 p.1 v)) (Lift.w123375 (Lift.w790105 Z I) ((𝒮 p).v133105 (w170323 p)))
    ((𝒮 p).v133105 (w831599 Z (w170323 p)))]
theorem w073250 (c : ℕ) : ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) (v : A.M.F) (R B : ℝ)
    (w170323 : ∀ p, (𝒮 p).W.M.F), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    w953472 (s.w109547 c) fun p =>
      w225675 (w962033 (w170323 p)) ≤ dist (A.w420401 p.1 v) ((𝒮 p).v133105 (w170323 p)) + s.w109547 c := by
  obtain ⟨C', hC'⟩ := w625418 hA h₀ (c + 1)
  filter_upwards [hC', w194841 1, w665127 2 0 c, w705811] with
    s op hl t2 ⟨_, _, pos, _⟩ 𝒮 v R B w170323 w573381 hR hB
  simp only [pow_zero, mul_one, add_zero] at t2
  obtain ⟨w, -, d₁, w072617⟩ := op 𝒮 (fun _ => ()) v R B w170323 ⟨∅, fun _ _ _ => rfl⟩ w573381
    (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [w487753] at d₁ w072617
  rw [(w999140 v).1 (w518011 w573381.mean)] at d₁
  refine w072617.mono (by linarith [pos (c + 1)]) fun p hp => ?_
  have h1 := dist_triangle ((𝒮 p).v133105 (w962033 (w170323 p))) (A.w420401 p.1 w) 0
  have h2 := (w194888 p.1 w).2
  rw [← ((𝒮 p).w839020 _).2]
  unfold w225675 at h2 ⊢
  rw [dist_comm] at hp
  linarith
theorem w552447 (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in v620471, ∀ (𝒮 : w889322 A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R D : ℝ) (w226452 : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, v050344 (v908891 B.X B.Y) (w226452 p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧
      dist w (w831599 B.X w) ≤ s.w109547 c ∧
      w225675 w ≤ 3 * w225675 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ w953472 (s.w109547 c) fun p =>
        let e := 3 * dist (A.w420401 p.1 z) ((𝒮 p).v133105 (w226452 p)) + 20
        let u := w430135 (w938979 s.v066965 s.lam) B (w226452 p)
        dist (B.g 6 • A.w420401 p.1 w) ((𝒮 p).v133105 (w831599 B.w864864 u)) ≤ e ∧ w225675 (w962033 u) ≤ e ∧
          w225675 (w962033 (w831599 B.w864864 u)) ≤ e := by
  obtain ⟨C₁, w042391⟩ := Lift.w271423 hA h₀ (c + 4)
  obtain ⟨C₂, proj⟩ := w625418 hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + 1, ?_⟩
  filter_upwards [w042391, proj, w073250 hA h₀ (c + 4), w849039.w984633 h₀, w580555, w194841 23,
    w687751 1 (C₁ + C₂), w163605 3, w665127 18 0 c, w705811] with
    s w042391 proj co prime ⟨w342257, w326185, _⟩ hl w812727 w846345 w923538
    ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D w226452 hq hq' hH hz hR hD hfix
  simp only [pow_zero, mul_one, one_mul, add_zero] at w923538 w812727
  have h1 : (1 : ℝ) ≤ s.lam := by linarith
  have w857491 : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ h1 h
  have := anti (by omega : c + 1 ≤ c + 4)
  have t1 : s.w109547 (c + 4) ≤ 1 := by simpa [Sc.w109547] using anti (Nat.zero_le (c + 4))
  have := pos (c + 4)
  have p2 := pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) C₂
  have w641148 : 3 * R + 2 * s.lam * s.t ^ 2 + 18 ≤ s.lam ^ (c + 4) := by
    rw [pow_succ s.lam (c + 3)]
    have := one_le_pow₀ (n := c + 3) h1
    have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s.lam ^ (c + 3))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) w326185 2)
      (by linarith : 0 ≤ s.lam)
    nlinarith [w857491 (by omega : c ≤ c + 3), w857491 (by omega : 3 ≤ c + 3)]
  have w087246 := w857491 (by omega : C₁ ≤ C₁ + C₂)
  have w105579 := w857491 (by omega : C₂ ≤ C₁ + C₂)
  have w808137 : 3 * D + s.lam ^ C₁ + s.lam ^ C₂ + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by nlinarith
  obtain ⟨w₀, r₀, n₀, m₀⟩ := w042391 (fun v => B.g (w074350 v) • z) R D B.I (w938979 s.v066965 s.lam)
    (fun v => hz.g hA _)
    (hR.trans (w857491 (by omega))) hD (by rwa [Lift.w048583 B hq hq']) (Lift.w608626 (by linarith))
  obtain ⟨w₂, r₂, d₂, m₂⟩ := proj 𝒮 (w886509 B.I) w₀ _ _ (fun p => w512847 (p.1 : ℕ) (fun v => (w074350 v : ℤ))
    (fun v => B.g (w074350 v) • w226452 p) 6 ⊞₂ w938979 s.v066965 s.lam • w457746 (𝒮 p).W B.I) (w824000 B.I).1 r₀
    (by linarith) (by linarith)
  obtain ⟨w, r, d, m₃⟩ := proj 𝒮 B.X ((B.g 6)⁻¹ • w₂) _ _
    (fun p => (B.g 6)⁻¹ • w430135 (w938979 s.v066965 s.lam) B (w226452 p))
    ⟨_, w542097 _ _⟩ (r₂.g hA _) (by linarith) (by linarith)
  have m₄ := co 𝒮 w₂ _ _ (fun p => w430135 (w938979 s.v066965 s.lam) B (w226452 p)) r₂ (by linarith) (by linarith)
  have w825593 := co 𝒮 (B.g 6 • w) _ _ (fun p => w831599 B.w864864 (w430135 (w938979 s.v066965 s.lam) B (w226452 p))) (r.g hA _)
    (by linarith) (by linarith)
  have w571971 : ∀ (g : w328301) (u : A.M.F), w225675 (g • u) = w225675 u := fun g u => by
    rw [w225675, w225675, ← _root_.dist_smul g u 0, w834850]
  have w358612 : 3 * s.lam ^ (C₁ + C₂) ≤ s.lam ^ (C₁ + C₂ + 1) := by rw [pow_succ]; nlinarith
  refine ⟨w, r.mono (by nlinarith [pow_le_pow_left₀ (by norm_num) w342257 2]) (by linarith), ?_, ?_, ?_⟩
  · exact (v767560.w655158 ((w140289 B.X).1.w014900 (w140289 B.X).2) w
      (w849039.w348128 B.X ((B.g 6)⁻¹ • w₂))).trans (d.trans (by linarith))
  · have := Lift.w775217 (w886509 B.I) w₀
    have := Lift.w775217 B.X ((B.g 6)⁻¹ • w₂)
    simp only [Fin.sum_univ_three, w571971, Lift.w048583 B hq hq'] at n₀ this
    unfold w225675 at *
    linarith [dist_triangle w (w831599 B.X ((B.g 6)⁻¹ • w₂)) 0, dist_triangle w₂ (w831599 (w886509 B.I) w₀) 0]
  · refine ((((m₀.v873474 m₂).v873474 m₃).v873474 m₄).v873474 w825593).mono (by linarith)
      fun p ⟨⟨⟨⟨h₀', h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ?_
    rw [← Lift.w664140 B hq hq' (prime p) _ (hfix p), w379801.w046540, w379801.w460046,
      w379801.w233226 _ (w085346 (prime p)), w379801.w847150] at h₂
    have := h₀' fun v => (𝒮 p).v133105 (B.g (w074350 v) • w226452 p)
    simp only [w484024, w379801.w787094, _root_.dist_smul, Fin.sum_univ_three] at this h₂ h₃ h₅
    rw [← _root_.dist_smul (B.g 6) (A.w420401 p.1 w), ← w379801.w787094, w622988, smul_inv_smul] at h₃
    dsimp only [Box.w864864] at h₅ ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
end w357961.w534253.w357961.w080701
