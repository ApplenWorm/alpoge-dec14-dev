import P.M84916
import P.M35835

section

open Filter
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w390160

theorem w021584 {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : w844553 p} (huv : u.v341837 n v)
    (hvw : v.v341837 n w) : u.v341837 n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end w390160

theorem w694103 : w390160 := by
  intro w941772 w208568 p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := w208568 p m w hw
  exact (w941772 p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (w390160.w021584 huw hc))

end w439130.w906888.w565755.v084879

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w632659
variable {p m : ℕ}

theorem w853015 {a : w617383 p m} (ha : w820074 a) {c : ZMod (p ^ (m + 1))} (h : c • a = 0) :
    c = 0 := by
  obtain ⟨g, rfl⟩ := ha
  have e : g.1 (c • v663444 0) = g.1 0 := by rw [map_smul, map_zero]; exact h
  simpa using DFunLike.congr_fun (g.1.injective e) 0

theorem w329563 {a : w617383 p m} (h0 : a 0 = 0) (j : ℕ) : v657442 (v663444 0) ⊓ v642264 a j = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 hx₂
  have e := DFunLike.congr_fun hd 0
  simp [h0] at e
  simp [← e]

variable [Fact p.Prime]

theorem w382238 {a : w617383 p m} (h0 : a 0 = 0) (ha : w820074 a) {j : ℕ} (hj : j ≤ m + 1) :
    v657442 (v663444 0 + (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a) ⊓ v657442 (v663444 0) = v642264 (v663444 0) (m + 1 - j) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with hb
  have kill : (p : ZMod (p ^ (m + 1))) ^ j • b = 0 := by
    rw [hb, smul_smul, ← pow_add, Nat.add_sub_cancel' hj, w389867.v534788 le_rfl, zero_smul]
  rw [v642264, Nat.sub_sub_self hj]
  refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
  · obtain ⟨hx₁, hx₂⟩ := Submodule.mem_inf.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx₁
    have hcb : c • b ∈ v657442 (v663444 0) ⊓ v642264 a j := by
      refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)⟩
      have := Submodule.sub_mem _ hx₂ (Submodule.smul_mem _ c
          (Submodule.mem_span_singleton_self (v663444 0 : w617383 p m)))
      rwa [smul_add, add_sub_cancel_left] at this
    rw [w329563 h0, Submodule.mem_bot, hb, smul_smul] at hcb
    have hc := w853015 ha hcb
    rw [mul_comm, ← w389867.w541646, w389867.w011503 le_rfl, Nat.sub_sub_self hj] at hc
    obtain ⟨d, rfl⟩ := hc
    rw [smul_add, mul_comm _ d, mul_smul, mul_smul, kill, _root_.smul_zero, add_zero]
    exact Submodule.smul_mem _ d (Submodule.mem_span_singleton_self _)
  · refine Submodule.mem_inf.2 ⟨?_, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩
    have := Submodule.smul_mem (v657442 (v663444 0 + b)) ((p : ZMod (p ^ (m + 1))) ^ j)
        (Submodule.mem_span_singleton_self _)
    rwa [smul_add, kill, add_zero] at this

theorem w033663 (a : w617383 p m) (k : ℕ) :
    (w018176 ((p : ZMod (p ^ (m + 1))) ^ k • a)).v341837 (m + 1) ((p : v608917 p) ^ k • w018176 a) := by
  intro l
  set n := p ^ k * (a l).val with hn
  have cast : ((p : ZMod (p ^ (m + 1))) ^ k • a) l = (n : ZMod (p ^ (m + 1))) := by
    simp [hn]
  have e : (n : v608917 p) = ((p ^ (m + 1) : ℕ) : v608917 p) * (n / p ^ (m + 1) : ℕ) +
      (n % p ^ (m + 1) : ℕ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
  have e' : (p : v608917 p) ^ k * ((a l).val : v608917 p) = n := by simp [hn]
  refine ⟨-((n / p ^ (m + 1) : ℕ) : v608917 p), ?_⟩
  simp only [w018176, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, cast,
      ZMod.val_natCast, e', e]
  push_cast
  ring

variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w769570 {b : w617383 p m} (hb : b 0 = 0) (D : ℕ) :
    X.w857491 D (w270168 D [(b, 1)]) = X.ζ (v657442 (v663444 0 + b)) := by
  have h1 : Units.mk0 (1 : w702044 p) one_ne_zero = 1 := Units.ext rfl
  have hr : w945090 (p := p) D 1 = 1 := map_one (iterateFrobeniusEquiv (w702044 p) p D).symm
  simp only [w270168, List.map_cons, List.map_nil, hr, w248723.w857491, w248723.w942977, List.prod_cons,
      List.prod_nil, mul_one]
  rw [w248723.w868153, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.w217645 _ (Or.inl (Submodule.fg_span_singleton _)), w650187, w892202, Finsupp.single_eq_same,
        one_smul,
    Finsupp.erase_of_notMem_support (by simpa using hb)]

theorem w971033 (hL : w521680) (O : w585063 X) {a : w617383 p m} (h0 : a 0 = 0) (k : ℕ) :
    O.pt ((p : v608917 p) ^ k • w018176 a) = X.ζ (v657442 (v663444 0 + (p : ZMod (p ^ (m + 1))) ^ k • a)) := by
  set b := (p : ZMod (p ^ (m + 1))) ^ k • a with w700477
  have hb : b 0 = 0 := by simp [w700477, h0]
  have hw : (w658767 [(b, (1 : w702044 p))]).v341837 (m + 1) ((p : v608917 p) ^ k • w018176 a) := by
    simpa [w658767] using w033663 a k
  have lim := O.word [(b, 1)] _ (by simpa using hb) hw
  have const : w775657 p (fun D => X.w857491 D (w270168 D [(b, 1)])) (X.ζ (v657442 (v663444 0 + b))) :=
    ⟨0, .of_forall fun D => by dsimp only; rw [w769570 hb]; exact w623087.v419109 _ (zero_div _).ge⟩
  exact (hL p Ω _).2.1 _ _ lim const

end w632659

open w632659 in
theorem w325416 : w632659 := by
  intro hL p _ m Ω κ X O a j h0 ha hj
  set b := (p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • a with w700477
  have fg : ∀ v : w617383 p m, w480725 (v657442 v) := fun v => Or.inl (Submodule.fg_span_singleton v)
  have hE : v642264 (v663444 0 : w617383 p m) (m + 1 - j) ≤ v657442 (v663444 0) :=
    (Submodule.span_singleton_le_iff_mem _ _).2
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have w821279 := w329563 h0 j
  refine ⟨w248723.Over.zeta (X := X) (show w858603 1 0 (v642264 a j) from Or.inl
      ⟨Submodule.fg_span_singleton _, ?_⟩), ?_⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).2 (w705900.2 (by simp [h0]))
  have hLE : v642264 a j ⊓ v642264 (v663444 0 : w617383 p m) (m + 1 - j) = ⊥ :=
    eq_bot_iff.2 (w821279 ▸ le_inf (inf_le_right.trans hE) inf_le_left)
  have hsup : v642264 a j ⊔ v642264 (v663444 0 : w617383 p m) (m + 1 - j) ⊔ v657442 (v663444 0) = v657442 (v663444 0 + b) ⊔ v657442 (v663444 0) := by
    rw [sup_assoc, sup_eq_right.2 hE]
    refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) le_sup_right)
    · have := Submodule.sub_mem _ (Submodule.mem_sup_left
          (Submodule.mem_span_singleton_self (v663444 0 + b)))
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (v663444 0 : w617383 p m)) :
          (v663444 0 : w617383 p m) ∈ v657442 (v663444 0 + b) ⊔ v657442 (v663444 0))
      rwa [add_sub_cancel_left] at this
    · exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hinf : (v642264 a j ⊔ v642264 (v663444 0 : w617383 p m) (m + 1 - j)) ⊓ v657442 (v663444 0) =
      v642264 (v663444 0 : w617383 p m) (m + 1 - j) := by
    rw [sup_comm, sup_inf_assoc_of_le _ hE, inf_comm, w821279, sup_bot_eq]
  rw [X.w727006.mod (v642264 a j) (v642264 (v663444 0 : w617383 p m) (m + 1 - j)) (fg _) (fg _), hLE, X.w727006.bot, w360789,
    X.w727006.mod (v642264 a j ⊔ v642264 (v663444 0 : w617383 p m) (m + 1 - j)) (v657442 (v663444 0 : w617383 p m))
        (.inl ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))) (fg _),
    w971033 hL O h0, X.w727006.mod (v657442 (v663444 0 + b)) (v657442 (v663444 0 : w617383 p m)) (fg _) (fg _), hsup, hinf,
        w382238 h0 ha hj]

end w439130.w906888.w565755.v084879

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w139229

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem w930126 (g : w234091 p m) (c : v608917 p) (v : w844553 p) : w988010 g (c • v) =
    c • w988010 g v := by
  unfold w988010
  rw [Finsupp.sum_smul_index (h := fun l x => x • w018176 (g.1 (v663444 l))) fun _ => zero_smul _ _,
      Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem w115926 (g : w234091 p m) (hg : g.1 (v663444 0) = v663444 0) (k : ℕ) : v481252 g (v642264 (v663444 0) k) =
    v642264 (v663444 0) k := by
  rw [w295315, hg]

theorem w390649 (g : w234091 p m) (hg : g.1 (v663444 0) = v663444 0) : v481252 g (v657442 (v663444 0 : w617383 p m)) = v657442 (v663444 0) := by
  rw [v657442, w002690, Set.image_singleton, hg]

theorem w523553 {g : w234091 p m} (hg : g.1 (v663444 0) = v663444 0) (hh : v481252 g (hyp 1 0) = hyp 1 0) {N : w943200 p m}
    (h : w858603 1 0 N) : w858603 1 0 (v481252 g N) := by
  have w043798 := h.v481252 g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← w035008, hh]
  unfold w858603 at w043798 ⊢
  rw [hyp_eq] at w043798
  simp only [w080701.v099498, mul_one, hg] at w043798
  exact w043798

variable {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

theorem w195504 (g : w234091 p m) {M : w322504.{0} (w702044 p)} {Φ : Ω.tov747052.Hom M.tov747052} (h : w322504.w289513 Φ)
    (x : Ω.F) :
    w169362 h (X.a g • x) = w169362 ((X.act.w880008 g).comp h) x :=
  w560912.ext (funext fun _ => rfl)

theorem w182647 {g : w234091 p m} (hg : g.1 (v663444 0) = v663444 0) (hh : v481252 g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | w858603 1 0 N} y) : X.Over {N | w858603 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [w195504]
  refine hy M _ _ n fun N hN => ?_
  rw [← w195504, X.w217645 g (w858603.w207211 hN)]
  exact hn _ (w523553 hg hh hN)

end w139229

open w139229 in
theorem w684214 : w139229 := by
  intro p _ m Ω κ X O g v j y w573381 hg hh hy
  obtain ⟨w119464, law⟩ := hy
  refine ⟨w182647 hg hh w119464, ?_⟩
  have off : ((p : v608917 p) ^ (m + 1 - j) • v) 0 = 0 := by
    rw [Finsupp.smul_apply, w573381, _root_.smul_zero]
  have w954871 := X.w217645 g (.inl (w616680 (v663444 0) (m + 1 - j)))
  have w846178 := X.w217645 g (.inl (Submodule.fg_span_singleton (v663444 0 : w617383 p m)))
  rw [w115926 g hg] at w954871
  rw [w390649 g hg] at w846178
  rw [← w930126, ← O.move g _ off hg hh, ← w954871, ← w846178, ← w033884.w658576, ← w033884.w658576,
      ← w033884.w658576, law]

end w439130.w906888.w565755.v084879

end

end

section

open Filter
noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

private theorem w512853 (c s : v608917 p) (v : w844553 p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem w600150 {a : ℕ} (ha : a ≠ 0) {N : w943200 p m} (hN : N.FG) (h : N ≤ v657442 (v663444 0)) :
    (X.w110838 a).w746031 (X.ζ N) := by
  have w475112 := w354077.w272689 (N := N) (N' := ⊥) (a := a)
    (h.trans (w354077.w113902 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at w475112
  exact X.w834862 (.inl hN) w475112

private theorem w479025 {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (w702044 p)ˣ) {y : Ω.F}
    (hy : X.Over {N | w858603 1 0 N} y) :
    X.Over {N | w858603 1 0 N} (w287216 ((X.w110838 a).tor p D r) • y) := by
  refine w248723.Over.v791575 ?_ hy
  rw [w816164.w808315]
  refine w248723.w791260.v688623 ?_ ?_ _
  · rw [X.w778701]
    exact w248723.Over.zeta (w354077.w411773 ha).1
  · rw [X.w198644]
    exact w248723.Over.zeta (w354077.w411773 ha).2

theorem w779377 : w460633 := by
  intro lim cancel w122210 p _ m Ω κ X O a t v j y ha w961853 hj ⟨hy, w245098⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have w915716 : ∀ D, w287216 ((X.w110838 a).tor p D (w717125 D t)) • X.ζ (v642264 (v663444 0) (m + 1 - j)) =
      X.ζ (v642264 (v663444 0) (m + 1 - j)) := fun D =>
    w364233.w003958 (w600150 ha (w616680 _ _) (w354077.w803625 _ _)) D _
  have w612381 : ∀ D, w287216 ((X.w110838 a).tor p D (w717125 D t)) • X.ζ (v657442 (v663444 0)) = X.ζ (v657442 (v663444 0)) :=
      fun D =>
    w364233.w003958 (w600150 ha (Submodule.fg_span_singleton _) le_rfl) D _
  have w043798 : ∀ D, (w287216 ((X.w110838 a).tor p D (w717125 D t)) • y ⊞₂ X.ζ (v642264 (v663444 0) (m + 1 - j))) ⊞₂
      X.ζ (v657442 (v663444 0)) =
      w287216 ((X.w110838 a).tor p D (w717125 D t)) • O.pt ((p : v608917 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ
          (v657442 (v663444 0)) := by
    intro D
    calc _ = w287216 ((X.w110838 a).tor p D (w717125 D t)) •
          ((y ⊞₂ X.ζ (v642264 (v663444 0) (m + 1 - j))) ⊞₂ X.ζ (v657442 (v663444 0))) := by
          rw [w033884.w658576, w033884.w658576, w915716, w612381]
      _ = _ := by rw [w245098, w033884.w658576, w612381]
  have h0 : ((p : v608917 p) ^ (m + 1 - j) • v) 0 = 0 := by simp [w961853]
  obtain ⟨c, hc⟩ := O.w208618 a t _ ha h0
  rw [w512853] at hc
  have w755041 : ∀ᶠ D in atTop, w623087 ((w287216 ((X.w110838 a).tor p D (w717125 D t)) • y ⊞₂ X.ζ
      (v642264 (v663444 0) (m + 1 - j))) ⊞₂
      X.ζ (v657442 (v663444 0))) (O.pt ((p : v608917 p) ^ (m + 1 - j) • v.update a
          (WittVector.teichmuller p (t : w702044 p) * v a)) ⊞₂
      X.ζ (v657442 (v663444 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [w043798]
    refine (hD.box (w623087.v419109 _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, w341762⟩ := eventually_atTop.1 w755041
  have w257306 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D,
      w623087 (w287216 ((X.w110838 a).tor p D (w717125 D t)) • y)
      (w287216 ((X.w110838 a).tor p D' (w717125 D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (w479025 ha D _ hy) (w479025 ha D' _ hy) ?_
    refine ((w341762 D hD).trans (w341762 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 w257306
  refine ⟨y', ⟨w122210 p m Ω κ X _ _ y' (fun D => w479025 ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, w755041⟩
  simpa using (hD.box (w623087.v419109 (X.ζ (v642264 (v663444 0) (m + 1 - j))) le_rfl)).box
      (w623087.v419109 (X.ζ (v657442 (v663444 0))) le_rfl)

end w439130.w906888.w565755.v084879

end

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444)

namespace w823575

variable {p m : ℕ}

theorem w582491 {g : w234091 p m} {i : ℕ} {a : w617383 p m} (h0 : a 0 = 0) (hi : a i = 0)
    (hg : w151472 g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have w308160 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • v663444 (p := p) (j := m) l := by simp [v663444]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne w308160 hli]

theorem w295315 {g : w234091 p m} {i : ℕ} {a : w617383 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : w151472 g i)
    (j : ℕ) :
    v481252 g (v642264 a j) = v642264 a j := by
  rw [v481252, v642264, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul,
      w582491 h0 hi hg]

end w823575

theorem w295492 : w823575 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.w217645 g (Or.inl (w616680 a j)), w823575.w295315 h0 hi hg]

end w439130.w906888.w565755.v084879

end

noncomputable section
namespace w439130.w906888.w565755.v084879
open w357961 w357961.w560388
open w357961.w080701 (w617383 w234091 v663444)

variable {p m : ℕ}

private lemma w680854 {k l : ℕ} (w794563 : k ≠ l) : (v663444 k : w617383 p m) ∈ hyp (1 : w234091 p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 w794563, rfl⟩

private lemma w662247 {l : ℕ} {x : w617383 p m} (hx : x ∈ hyp (1 : w234091 p m) l) :
    x l = 0 := by
  have hle : hyp (1 : w234091 p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have w794563 : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [w357961.w080701.v099498, v663444, w794563]
  simpa using hle hx

private lemma w521428 {s : w234091 p m} {i : ℕ} (hs : w151472 s i) (k : ℕ)
    (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : w617383 p m) = c • v663444 k := by simp [v663444]
  rw [hk, map_smul, hs k]
  simp [v663444]

private lemma w366682 {s : w234091 p m} {i : ℕ} (hs : w151472 s i) {x : w617383 p m}
    (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have w532320 : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [w521428 hs, Equiv.swap_apply_of_ne_of_ne w532320 hki]

private lemma w534821 {g s : w234091 p m} {i : ℕ} (hs : w151472 s i) (hg0 : g.1 (v663444 0) = v663444 0)
    (hgi : g.1 (v663444 i) = v663444 i) (w767044 : v481252 g (hyp 1 0) = hyp 1 0) (hhi : v481252 g (hyp 1 i) = hyp 1 i)
    (k : ℕ) :
    s.1 (g.1 (v663444 k)) = g.1 (s.1 (v663444 k)) := by
  by_cases w532320 : k = 0
  · subst w532320
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have w992234 : g.1 (v663444 k) ∈ hyp (1 : w234091 p m) 0 := by
    rw [← w767044]; exact Submodule.mem_map_of_mem (w680854 w532320)
  have w344308 : g.1 (v663444 k) ∈ hyp (1 : w234091 p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (w680854 hki)
  rw [w366682 hs (w662247 w992234)
      (w662247 w344308), hs k,
    Equiv.swap_apply_of_ne_of_ne w532320 hki]

theorem w467470 : w034603 := by
  intro p _ m g s i hs hg0 hgi w767044 hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : w617383 p m) = c • v663444 k := by simp [v663444]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [w534821 hs hg0 hgi w767044 hhi k]

end w439130.w906888.w565755.v084879

end
