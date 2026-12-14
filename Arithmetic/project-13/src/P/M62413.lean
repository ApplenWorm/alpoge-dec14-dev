import P.M50401
import P.M54571
import P.M60068

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

open w517416 in
theorem w448419 : w674444 := by
  intro lim w581994 levels w394080 p _ _ W _ D S U lam m hU hI ok o ho ξ w005195 ι w920358 c t hξ w474137 w418967
      hoff hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine w581994 p W D S U lam m hU hI ok o ho ξ w005195 hξ w474137 _ _ hunif (w176953 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [w306335]⟩
    · refine ⟨0, ?_⟩
      simp only [w306335, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have w734129 : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (w702044 p)ˣ := Units.mk0 t ht
  set X := w357546 ι (v663444 1 : w617383 p m)
  set V := w523928 w920358 X 0 with hV
  set V' : Bool → w131897 → ZMod (p ^ (o + 1)) := fun b ω => w080701.v040221 p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with w681963
  set w579066 : Matrix Unit Bool (v608917 p) := w306335 ((p : v608917 p) ^ c) with hw0
  have w932893 : w369767 fun ω b => V' b ω := w095198 hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, w070485, w070265⟩, N', hN', w435227, w516984⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ w005195 ι w920358 hξ w474137 w418967 hoff hunif
  obtain ⟨C, hC⟩ := w394080 p W D S U lam m hU hI ok o ho ι c u w920358 N N' w734129 w418967 hunif w070485 w070265
      w435227 w516984
  have hint : w005195 V' w579066 e' = ξ V w579066 e :=
    w581994 p W D S U lam m hU hI ok o ho ξ w005195 hξ w474137 V w579066 hunif (w176953 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, w306335]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, w306335]⟩
  have hy : w005195 V' w579066 e' = S.G (w868153 U) (o + 1) (o + 1)
      (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have w831488 : L false = 1 := rfl
    have w908846 : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : v608917 p)) = w579066 := by
      ext _ b
      cases b <;> simp [hL, hw0, w306335]
    have hY := w248249.w773667 w932893 L w831488
    rw [← w908846, w248249.w571412 w474137.2 w932893 L w831488, w681963, S.w092956 ok.pf hY,
        Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, w523928, ite_true, Bool.false_eq_true, ite_false,
        zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [w080701.w315292 hle, w080701.w574632 hle, w080701.w659106 hle (_ ^ c), map_pow,
        map_natCast]
    ring
  have htu : ((u : (w702044 p)ˣ) : w702044 p) = t := rfl
  have hx : w775657 p (fun D => w287216 (N.tor p D (w717125 D u)) • S.G (w868153 U) (o + 1) (o + 1)
      (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : w775657 p (fun D => w287216 (N.tor p D (w717125 D u)) • ξ V w579066 e)
        (ξ V (w419834 true u w579066) e) :=
      hN.2 w579066 e u (w176953 _)
    have w890153 : w419834 true u w579066 = w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [w419834, hw0, w306335, htu, mul_comm]
    rw [w890153, ← hint, hy] at h
    exact h
  have hx' : w775657 p (fun D => w287216 (N'.tor p D (w717125 D u⁻¹)) • S.G (w868153 U)
      (o + 1) (o + 1)
      (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (w005195 V' (w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : w775657 p (fun D => w287216 (N'.tor p D (w717125 D u⁻¹)) • w005195 V' w579066 e')
        (w005195 V' (w419834 false u⁻¹ w579066) e') :=
      hN'.2 w579066 e' u⁻¹ (w176953 _)
    have hfr : w012146 (w419834 false u⁻¹ w579066) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [w419834, hw0, w306335, htu, ht] at this
    have hunit : w005195 V' (Matrix.of fun α l =>
        WittVector.teichmuller p t * w419834 false u⁻¹ w579066 α l) e' =
        w005195 V' (w419834 false u⁻¹ w579066) e' := w474137.2.unit V' (w419834 false u⁻¹ w579066) e'
            (fun _ => WittVector.teichmuller p t) w932893 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have w908846 : (Matrix.of fun α l => WittVector.teichmuller p t * w419834 false u⁻¹ w579066 α l) =
        w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [w419834, hw0, w306335, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [w419834, hw0, w306335, mul_comm]
    rw [← hunit, w908846, hy] at h
    exact h
  exact w248249.w666648 lim hx' hx ⟨C, hC⟩

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

def w682807 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n)
      (ξ : w672285 W n) (κ : ℝ)
    (Z X : w131897 → ZMod (p ^ n)) (L : ZMod (p ^ n) → w816164 W.M), w970193 ζ ξ κ → w606012 ζ ξ →
    w369767 (fun ω b => w523928 Z X 0 b ω) → (∀ z, w849707 ζ ξ (w523928 Z X z) false (L z)) →
    w860714 ξ (w523928 Z X 0) L

def w296552 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n)
    (V : Bool → w131897 → ZMod (p ^ n)) (L : ZMod (p ^ n) → w816164 W.M), p ≠ 2 → w606012 ζ ξ →
    w369767 (fun ω b => V b ω) → w860714 ξ V L → w682720 ξ V L

def w803675 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (m : ℕ) (ζ : w745122 W (m + 1))
      (ξ : w672285 W (m + 1))
    (V : Bool → w131897 → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → w816164 W.M), w606012 ζ ξ →
    w369767 (fun ω b => V b ω) → w682720 ξ V L → ∀ (z y : v608917 p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : v608917 p, (WittVector.frobenius)^[D + m] x = z →
        w623087 (w287216 (w472139 L D x) • ξ V (w306335 y) a) (ξ V (w306335 (y + z)) a) (c / (p : ℝ) ^ D)

def w043785 : Prop := w154204 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : w672285 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p))
      (X : w248723 o Ω (w025060 p (w868153 U) (w868153 U)))
    (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), w092834 S U lam o ξ →
    (∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
    w369767 (fun ω b => w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0 b ω) ∧
    ∀ z, w849707 (S.v248192 (w868153 U) (o + 1)) ξ
        (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) z) false
      ((X.w284285 z).map hφ)

def w061620 : Prop := w154204 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : w672285 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : w322504.{0} (w702044 p))
      (X : w248723 o Ω (w025060 p (w868153 U) (w868153 U)))
    (φ : Ω.tov747052.Hom W.M.tov747052) (hφ : w322504.w289513 φ), w092834 S U lam o ξ →
    (∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N) →
    ((X.w284285 0).map hφ).up =
      ξ (w523928 (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o)) 0) (w306335 0)
          (Pi.single ((), Fin.last o) 1)

def w770545 : Prop := w154204 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ w005195, w092834 S U lam o w005195) → (w551071 S U lam m fun _ => True) →
      w855795 S U lam →
    ∀ ξ, w092834 S U lam m ξ → w168363 (S.v248192 (w868153 U) (m + 1)) ξ (w025060 p (w868153 U) (w868153 U))

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

theorem w254418 (w394080 : w682807) (w132151 : w296552)
    (product : w803675) (levels : w043785) (base : w061620) :
    w154204 fun S U lam _ => w855795 S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.w868376; omega
  obtain ⟨w405995, w499190⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := w394080 p W (o + 1) _ ξ _ (w357546 ι (v663444 0 : w617383 p o)) (w357546 ι (v663444 1 : w617383 p o))
      (fun y => (X.w284285 y).map hφ)
    hξ.2 hξ.1.1 w405995 w499190
  have w265173 := w132151 p W (o + 1) _ ξ _ _ odd hξ.1.1 w405995 T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 w405995 w265173 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem w761022 (w394080 : w682807) (w132151 : w296552)
    (product : w803675) (levels : w043785) (base : w061620)
    (w572015 : w770545) :
    w074784 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact w572015 p W Dg S U lam m hU hI ok full agree
    (w254418 w394080 w132151 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w682807

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def w440630 (r : ℤ) : Matrix Bool Bool ℤ :=
  Matrix.of fun α β => if α then (if β then 1 else 0) else (if β then r else 1)

omit [Fact p.Prime] in
theorem w049522 (Z X : w131897 → ZMod (p ^ n)) (z : ZMod (p ^ n)) :
    w523928 Z X z = fun α ω => ∑ β, ((w440630 (z.val : ℤ) α β : ℤ) : ZMod (p ^ n)) * w523928 Z
        X 0 β ω := by
  funext α ω
  cases α <;> simp [w523928, w440630]
  ring

omit [Fact p.Prime] in
theorem w729520 {Z X : w131897 → ZMod (p ^ n)} (h : w369767 fun ω b => w523928 Z X 0 b ω)
    (z : ZMod (p ^ n)) :
    w369767 fun ω b => w523928 Z X z b ω :=
  h.w461396 fun ω ω' => by
    simp only [funext_iff, Bool.forall_bool, w523928, zero_mul, add_zero, Bool.false_eq_true,
        ite_false, ite_true]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h2] at h1; exact add_right_cancel h1, h2⟩

omit [NeZero p] in
theorem w145963 {w : Matrix Unit Bool (v608917 p)} (h : (w () false).coeff 0 ≠ 0) :
    w012146 w := by
  refine linearIndependent_unique_iff.2 fun h0 => h ?_
  simpa using congrFun h0 false

omit [NeZero p] in
theorem w176953 (y : v608917 p) : w012146 (w306335 y) :=
  w145963 (by simp [w306335])

omit [NeZero p] in
theorem w122554 (r : ℤ) (s : v608917 p) :
    w306335 s * (w440630 r).map (Int.cast : ℤ → v608917 p) = w306335 ((r : v608917 p) + s) := by
  refine Matrix.ext fun α β => ?_
  cases β <;> simp [Matrix.mul_apply, w306335, w440630]
  ring

end w682807

open w682807 in
theorem w565335 : w682807 := by
  intro p _ _ W n ζ ξ κ Z X L hF _ hU hL z t y a
  have w510741 := w729520 hU z
  have pull : ∀ s, ξ (w523928 Z X z) (w306335 s) a =
      ξ (w523928 Z X 0) (w306335 ((z.val : v608917 p) + s)) a := by
    intro s
    have e := hF.pull (w523928 Z X 0) (w440630 (z.val : ℤ)) (w306335 s) a hU
      (by rw [w049522 Z X z] at w510741; exact w510741) (w176953 s)
    rw [← w049522, w122554] at e
    simpa using e
  have hframe : w012146 (w419834 false t (w306335 (y - (z.val : v608917 p)))) :=
    w145963 (by simp [w419834, w306335])
  have e1 : ξ (w523928 Z X 0) (w306335 y) a =
      ξ (w523928 Z X z) (w306335 (y - (z.val : v608917 p))) a := by
    rw [pull, add_sub_cancel]
  have e2 : ξ (w523928 Z X 0) (w306335 ((z.val : v608917 p) + WittVector.teichmuller p
      ((t⁻¹ : (w702044 p)ˣ) : w702044 p) *
      (y - (z.val : v608917 p)))) a = ξ (w523928 Z X z)
          (w419834 false t (w306335 (y - (z.val : v608917 p)))) a := by
    rw [← pull, ← hF.unit (w523928 Z X z) _ a
        (fun _ => WittVector.teichmuller p ((t⁻¹ : (w702044 p)ˣ) : w702044 p)) w510741 hframe
      fun _ => (Units.isUnit _).map (WittVector.teichmuller p)]
    congr 1
    ext α β
    cases β
    · simp [w419834, w306335, ← mul_assoc, ← map_mul]
    · simp [w419834, w306335]
  have h := (hL z).2 _ a t (w176953 (y - (z.val : v608917 p)))
  beta_reduce at h ⊢
  rw [← e1, ← e2] at h
  exact h

end w439130.w906888.w565755

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w630197)

namespace w296552

theorem w295085 {p : ℕ} {L : Type} [w694147 L] {e f : ℕ → w033884 L} {x : ℕ → w560912 L}
    {y z : w560912 L}
    (h : w775657 p (fun D => e D • x D) y) (h' : w775657 p (fun D => f D • y) z) :
    w775657 p (fun D => f D • e D • x D) z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨c + c', ?_⟩
  filter_upwards [hc, hc'] with D hD hD'
  exact add_div c c' _ ▸ (hD.smul (f D)).trans hD'

variable {p : ℕ} [Fact p.Prime]

theorem w466277 (hp : p ≠ 2) : WittVector.teichmuller p (-1 : w702044 p) = -1 := by
  have sq : WittVector.teichmuller p (-1 : w702044 p) * WittVector.teichmuller p (-1 : w702044 p) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  refine (mul_self_eq_one_iff.1 sq).resolve_left fun h => ?_
  have h0 := congrArg (fun x : v608917 p => x.coeff 0) h
  simp only [WittVector.teichmuller_coeff_zero, WittVector.one_coeff_zero] at h0
  have two : ((2 : ℕ) : w702044 p) = 0 := by push_cast; linear_combination -h0
  have dvd : p ∣ 2 := (CharP.cast_eq_zero_iff (w702044 p) p 2).1 two
  exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 dvd)

theorem w019850 (D : ℕ) : w717125 D (-1 : (w702044 p)ˣ) = -1 :=
  Units.ext (by simp [w717125])

variable {W : w630197 p} {n : ℕ}

theorem w388491 (L : ZMod (p ^ n) → w816164 W.M) (D : ℕ) (w : ZMod (p ^ n)) (u : (w702044 p)ˣ) :
    w287216 (w506758 L D w (w945090 D (u : w702044 p))) =
      w287216 ((L 0).tor p D (w717125 D u⁻¹)) * w287216 ((L (w * 2⁻¹)).tor p D (w717125 D (-1))) *
        w287216 ((L 0).tor p D (w717125 D (-1))) * w287216 ((L 0).tor p D (w717125 D u)) := by
  have h : w945090 D (u : w702044 p) ≠ 0 := (w717125 D u).ne_zero
  have hu : Units.mk0 (w945090 D (u : w702044 p)) h = w717125 D u := Units.ext rfl
  have hi : w717125 D u⁻¹ = (w717125 D u)⁻¹ := map_inv (Units.map _) u
  unfold w506758
  simp only [h, ↓reduceDIte]
  rw [hu, w585824, hi, w019850]
  simp only [map_mul, map_inv, mul_assoc]

end w296552

open w296552 in
theorem w116395 : w296552 := by
  intro p _ _ W n ζ ξ V L hp w693142 hU hT w t y a
  by_cases ht : t = 0
  · subst ht
    refine ⟨0, .of_forall fun D => ?_⟩
    have root : w945090 D (0 : w702044 p) = 0 := map_zero _
    beta_reduce
    simp only [root, w229724, map_one, one_smul, zero_div, WittVector.teichmuller_zero, zero_mul,
        add_zero]
    exact w623087.v419109 _ le_rfl
  · set u := Units.mk0 t ht
    have step := w295085 (w295085
        (w295085 (hT 0 u y a) (hT 0 (-1) _ a))
      (hT (w * 2⁻¹) (-1) _ a)) (hT 0 u⁻¹ _ a)
    convert step using 1
    · funext D
      rw [show t = (u : w702044 p) from rfl, w388491, mul_smul, mul_smul, mul_smul]
    · have hframe : w012146 (w306335 (y + WittVector.teichmuller p t * (w.val : v608917 p))) := by
        refine linearIndependent_unique_iff.2 fun h => ?_
        have h1 := congrFun h false
        simp [w306335] at h1
      refine w693142.congr V _ _ a hU hframe fun _ l => ?_
      cases l
      · simp [w306335]
      · simp only [w306335, Matrix.of_apply, ite_true, ZMod.val_zero, Nat.cast_zero, sub_zero,
            zero_add, inv_inv,
          Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, inv_neg, inv_one,
              w466277 hp]
        rw [show (u : w702044 p) = t from rfl]
        have w414016 : WittVector.teichmuller p t * WittVector.teichmuller p t⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ ht, map_one]
        have hw : (p : v608917 p) ^ n ∣ (w.val : v608917 p) - 2 * ((w * 2⁻¹).val : v608917 p) := by
          have hcop : Nat.Coprime 2 (p ^ n) :=
            ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp)).pow_right n
          have h2 : (2 : ZMod (p ^ n)) * 2⁻¹ = 1 := by exact_mod_cast ZMod.coe_mul_inv_eq_one 2 hcop
          have hz : (((w.val : ℤ) - 2 * ((w * 2⁻¹).val : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by
            push_cast
            simp only [ZMod.natCast_val, ZMod.cast_id', id]
            rw [mul_left_comm, h2, mul_one, sub_self]
          have hd := map_dvd (Int.castRingHom (v608917 p))
              ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz)
          rw [Int.coe_castRingHom] at hd
          push_cast at hd
          exact hd
        convert hw.mul_left (WittVector.teichmuller p t) using 1
        linear_combination (-y) * w414016

end w439130.w906888.w565755

end

end
