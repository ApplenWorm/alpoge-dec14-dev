import P.M89658
import P.M40766
import P.M77512
import P.M45569
import P.M88122
import P.M11882
import P.M10674

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 w439130.E
open w439130.E.w816080 (v987712)
open w439130.G (w036615 w536022)

namespace w608936

theorem w311924 {q P : Nat.Primes} (h : P ≠ q) (k : ℕ) :
    IsUnit (((q : ℕ) : ZMod ((P : ℕ) ^ k))) := by
  have w713276 : (q : ℕ) ≠ (P : ℕ) := fun e => h (Subtype.ext e.symm)
  have hc : Nat.Coprime (q : ℕ) ((P : ℕ) ^ k) :=
    Nat.Coprime.pow_right k ((Nat.coprime_primes q.2 P.2).2 w713276)
  rw [← ZMod.coe_unitOfCoprime _ hc]
  exact Units.isUnit _

end w608936

theorem w533089 : w337311 := by
  intro w869096 w803123 w265442 w460165 A n ι _ _ K dep τ hN hS R q m g hoff
  obtain ⟨w101291, -, -, -, w491173, -, -, -, -, -, -, -, -, -, -, -, -, w350770, w650012,
    -, -, -, -, w532858, -, w821163, -⟩ := w730737
  have w848975 : v234420.w834185 := v234420.w727035.w648824.w129281 w730737
  have w072722 := w803123 K dep τ hN hS
  have sl := w265442 K dep τ hN hS
  have hπ : 0 < K.π := hN.w987722.1
  let e₀ : w536022 dep × K.C ↪ w529675 K dep × K.C :=
    Function.Embedding.inr.prodMap (Function.Embedding.refl _)
  have w651147 : w931289 (R.Z ∘ e₀) (K.v687841 (v115716 K dep ∘ Sum.inr)) 0 :=
    w101291 R.Z (K.v687841 (v115716 K dep)) 0 R.w024166 e₀
  have w887369 := ((w460165 K hN).2 (R.Z ∘ e₀) (v115716 K dep ∘ Sum.inr) w651147 w072722.card.2.2).1
    (fun α => (w072722.size (.inr α)).2) 1 le_rfl
  let u : ℤ := ((q : ℕ) : ℤ) ^ m
  let L : w536022 dep × K.C → v936915 := fun β ω => v987712 (w038678 (w318681 K dep τ u)) R.Z (v929462 K dep τ β.1, β.2) ω
  have w122445 : w932892 L (w060389 g R.F) (K.π / 4) :=
    w532858 _ _ _ (w491173 _ _ _ hoff fun (β : w536022 dep × K.C) v => v (v929462 K dep τ β.1, β.2))
  change K.S.w953472 1 _
  refine (w869096 K.S).mono ((w869096 K.S).ne q) le_rfl fun P hP w158248 => ?_
  obtain ⟨E₀, w636585⟩ := w887369 P hP
  obtain ⟨E, hE, hind⟩ :=
    w848975 _ (R.Z ∘ e₀) R.I R.I' E₀ _ (fun α => R.w993046 α.1 α.2) R.w821279 w636585
  have hq : IsUnit (((q : ℕ) : ZMod ((P.1 : ℕ) ^ n))) :=
    w608936.w311924 w158248 n
  let U : (ZMod ((P.1 : ℕ) ^ n))ˣ := hq.unit ^ m
  let fs : w036615 dep → (w001217 K dep → ℤ) → ℤ := fun β => (sl.w502971 u β).choose
  let Y : w080701.w063112.w934409 R.I → K.C → w001217 K dep → ℤ :=
    fun c I x => R.Z (.inl x, I) (v973109 R.I c)
  let w : w536022 dep × K.C → (ZMod ((P.1 : ℕ) ^ n))ˣ := fun α =>
    if α.1.2 then 1 else U ^ v153280 K τ (G.w036615.v153197 α.1.1)
  let s : w080701.w063112.w934409 R.I → w536022 dep × K.C → ZMod ((P.1 : ℕ) ^ n) := fun c α =>
    if α.1.2 then 0 else ((fs α.1.1 (Y c α.2) : ℤ) : ZMod ((P.1 : ℕ) ^ n))
  let e : w080701.w063112.w934409 R.I →
      (w536022 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) ≃ (w536022 dep × K.C → ZMod ((P.1 : ℕ) ^ n)) :=
    fun c => Equiv.piCongrRight fun α => (Units.mulLeft (w α)).trans (Equiv.addLeft (s c α))
  have he : ∀ c x α, e c x α = s c α + (w α : ZMod ((P.1 : ℕ) ^ n)) * x α := fun _ _ _ => rfl
  obtain ⟨hU, hI⟩ := w080701.Indep.w381272 hE.1 hind e
  let E₁ : w536022 dep × K.C → w131897 → ZMod ((P.1 : ℕ) ^ n) := fun α ω =>
    e (w080701.w886509 R.I ω) (fun α => E α ω) α
  have key : ∀ ω, (∀ α, E α ω = ((R.Z (e₀ α) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n))) → ∀ β,
      E₁ β ω = ((L β ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
    intro ω h β
    obtain ⟨⟨β, b⟩, I⟩ := β
    cases b
    · have hl := (sl.w502971 u β).choose_spec (fun α => R.Z (α, I) ω)
      have hY : Y (w080701.w886509 R.I ω) I = (fun α => R.Z (α, I) ω) ∘ Sum.inl :=
        funext fun x => w080701.w063112.w977548 (R.w279447 x I) ω
      have hw : ((w ((β, false), I) : (ZMod ((P.1 : ℕ) ^ n))ˣ) : ZMod ((P.1 : ℕ) ^ n)) =
          ((u ^ v153280 K τ (G.w036615.v153197 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [w, U, u, Bool.false_eq_true, ite_false, Units.val_pow_eq_pow_val,
          IsUnit.unit_spec]
        push_cast
        ring
      have hs : s (w080701.w886509 R.I ω) ((β, false), I) =
          ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
        simp only [s, Bool.false_eq_true, ite_false, hY]
      calc E₁ ((β, false), I) ω = s (w080701.w886509 R.I ω) ((β, false), I) +
            (w ((β, false), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, false), I) ω := he _ _ _
        _ = ((fs β ((fun α => R.Z (α, I) ω) ∘ Sum.inl) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) +
            ((u ^ v153280 K τ (G.w036615.v153197 β) : ℤ) : ZMod ((P.1 : ℕ) ^ n)) *
              ((R.Z (Sum.inr (β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          rw [hs, hw, h ((β, false), I)]
          rfl
        _ = ((L ((β, false), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          change _ = ((w318681 K dep τ u (fun α => R.Z (α, I) ω) (v929462 K dep τ (β, false)) : ℤ) :
            ZMod ((P.1 : ℕ) ^ n))
          rw [hl]
          push_cast
          rfl
    · calc E₁ ((β, true), I) ω = s (w080701.w886509 R.I ω) ((β, true), I) +
            (w ((β, true), I) : ZMod ((P.1 : ℕ) ^ n)) * E ((β, true), I) ω := he _ _ _
        _ = ((R.Z (Sum.inr (β, true), I) ω : ℤ) : ZMod ((P.1 : ℕ) ^ n)) := by
          simp only [s, w, ite_true, Units.val_one, one_mul, zero_add, h ((β, true), I)]
          rfl
        _ = _ := rfl
  have w371426 : w395727 ((P.1 : ℕ) ^ n) L E₁ ((1 : ℕ) * K.π) := by
    refine ⟨hU, le_trans ?_ hE.2⟩
    refine MeasureTheory.measureReal_mono (fun ω hω => ?_)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨α, hα⟩ := hω
    exact hα (key ω hc α)
  have w463963 : w395727 ((P.1 : ℕ) ^ n) (w060389 g R.F) E₁ ((1 : ℕ) * K.π + K.π / 4) :=
    w350770 _ _ _ E₁ _ (K.π / 4) w371426 w122445
  have hloc : ∀ β, Loc (w060389 g R.F β) := fun β => (R.w024166.1 (v929462 K dep τ β.1, β.2)).w205776 g
  have w530396 := w650012 _ (w060389 g R.F) E₁ _ w463963 hloc g⁻¹
  have w266882 : w060389 g⁻¹ (w060389 g R.F) = R.F := by
    funext β
    change w205776 (g⁻¹ * g) (R.F β) = R.F β
    rw [inv_mul_cancel]
    rfl
  rw [w266882] at w530396
  refine ⟨fun α => w205776 g⁻¹ (E₁ α), w821163 _ _ _ _ _ w530396 (by push_cast; linarith), ?_⟩
  have hfix : (fun ω α => w205776 g ((fun α => w205776 g⁻¹ (E₁ α)) α) ω) = fun ω α => E₁ α ω := by
    funext ω α
    change w205776 (g * g⁻¹) (E₁ α) ω = E₁ α ω
    rw [mul_inv_cancel]
    rfl
  rw [hfix]
  exact hI

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560

namespace w653397
variable {A : v166225} {q : Nat.Primes}
theorem w996183 (midpoint : v646900) {c : ℝ} (w731930 : w261602 A c) {U T : A.M.F} {h : w354531}
    {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.w152852 U) (w501155 : w904492.w327685 U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * w225675 U.w219048 ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2)
    (c₁ : A.B.v345744 q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.v345744 q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.v132842 q).b T ((A.v132842 q).v885041 (μ • U)) - ε * B - 2 * θ * B * w225675 T.w219048 ≤
      (A.v132842 q).b T ((A.v132842 q).v885041 ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have w314287 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * w225675 U.w219048 := mul_nonneg μ.2 (w603083 _)
  have w858269 : 0 ≤ B := s0.trans hB
  have w043798 : ∀ y z : A.M.F, (A.v132842 q).v885041 (h • y) = h • (A.v132842 q).v885041 y ∧
      (A.v132842 q).b (h • z) (h • (A.v132842 q).v885041 y) = (A.v132842 q).b z ((A.v132842 q).v885041 y) :=
          fun y z => A.w504797 q h y z _
  have norm : w225675 (h • U).w219048 = w225675 U.w219048 := by
    rw [← (A.v132842 q).w128974, ← (A.v132842 q).w128974, (w043798 U U).1,
        ← _root_.dist_smul h ((A.v132842 q).v885041 U),
      (A.w713460 q h v887503.o).2]
  have cross : ∀ w Θ : A.M.F, A.w152852 w → A.w152852 Θ → w904492.w327685 w R → w904492.w327685 Θ R → w225675 Θ.w219048 =
      w225675 U.w219048 →
      A.B.v345744 q ((N : ℝ≥0) • w) Θ ≤ η → A.B.w299765 q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 :=
          fun w Θ f f' l l' e hc => by
    refine (w731930.cross q w Θ R N μ f f' l l' w314287).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.v132842 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.v481252 h) w501155 (w352097.w028290 w501155 h) norm c₁)
    (cross (h • U) U (fin.v481252 h) fin (w352097.w028290 w501155 h) w501155 rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + w225675 (μ • U).w219048 * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by
        ring, Real.sqrt_sq (by positivity), w560912.w500733, w889675]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2))
        (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.tow058570.w527087 h μ U).symm
  have w994276 := (abs_le.1 (((A.v132842 q).w453492 T (h • T)).2.2.2.2 ((A.v132842 q).v885041 (μ • h • U)) v887503.o
    ((A.v132842 q).w453492 _ T).2.1 (A.v132842 q).w464316)).1
  rw [(A.v132842 q).w206923, (A.v132842 q).w206923, (A.v132842 q).w128974, w560912.w500733, w889675, norm] at w994276
  have w118672 : (A.v132842 q).b (h • T) ((A.v132842 q).v885041 (μ • h • U)) =
      (A.v132842 q).b T ((A.v132842 q).v885041 (μ • U)) := by
    rw [swap, (w043798 (μ • U) T).1, (w043798 (μ • U) T).2]
  have prod := mul_le_mul ((w560912.w473092 (L := A.M.Sub Unit) A.v296260 T (h • T)).trans hT) hB s0
      (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) w858269
  have := mul_le_mul_of_nonneg_left err (w603083 T.w219048)
  rw [mul_smul, w658576 μ]
  linarith
end w653397

theorem w302977 : w613121 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, w073250⟩ := R.w427422
  have all := (gram K dep τ hN hS).all
  have w586492 : 0 ≤ w113447 K.S (v604374 K dep τ) 0 := Real.sqrt_nonneg _
  generalize w113447 K.S (v604374 K dep τ) 0 = g at w073250 all w586492
  have w828684 := hN.w955518
  have w146188 := hN.w885716
  have w197828 := hN.w317451 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.w848826
    rw [← hN.w085039]
    ring
  have w270717 : 100 * K.w485201 60 ≤ K.lam := (hN.w059576 (by norm_num)).trans_eq v479324.w306008.w962076
  have w579721 : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left w146188.le (hN.v523752 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * w225675 (R.U l).w219048 ≤
      m * (g / √2 ^ l + 2 * K.w485201 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (w073250 l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have w010263 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.w485201 29) ^ 2 := by
      rw [hB, hθ, v479324.w306008.w759747]
      field_simp
    have h₃ : 100 ≤ K.w485201 29 := le_trans (by linarith [hN.w829988 (i := 30) (by norm_num)])
      (hN.w059576 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.w224968 K.S.w890138.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.v132842 q).b T (R.v749107 q m) - l * (ε * B + 2 * θ * B * w225675 T.w219048) ≤
      (A.v132842 q).b T ((A.v132842 q).v885041 ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, v162585.v749107]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * w225675 (R.U l).w219048 ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self w586492 (root l).1]
      have step := w653397.w996183 midpoint K.S.w727006.twist (w073250 l lt.le).1.1
          (w073250 l lt.le).1.2.1 w010263
        (hθ ▸ (div_le_one (hN.w654653 25)).2 (hN.v523752 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2
            (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.v132842 q).w459121 T ((A.v132842 q).v885041 ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.v132842 q).w128974, w560912.w500733, w889675] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.w485201 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have w744651 := w603083 T.w219048
  have w271445 : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have w858269 : 0 ≤ B := hB ▸ by positivity
  have tot : (A.v132842 q).b T (R.v749107 q m) ≤ m *
      ((K.lam + 2 * K.w485201 2) * w225675 T.w219048 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left
        ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) w744651
    have h₂ := mul_le_mul_of_nonneg_right w271445 (show 0 ≤ ε * B + 2 * θ * B * w225675 T.w219048 by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * w225675 T.w219048) =
        m * (2 * K.w485201 2 * w225675 T.w219048 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, v479324.w306008.w759747]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have w222759 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.w846178.1]
  have w096418 := hN.w317451 2
  have fst : K.L * (K.lam + 2 * K.w485201 2) ≤ K.w485201 11 * K.J := by
    have h₁ : K.L * K.lam = K.w485201 13 * K.J := by rw [← v479324.w306008.w962076, v479324.w306008.w905924]
    have h₂ : K.L * K.w485201 2 = K.w485201 15 * K.J := v479324.w306008.w905924 2
    have h₃ := mul_le_mul_of_nonneg_right
        (hN.w059576 (i := 11) (j := 13) (by norm_num)) hN.w705503.le
    have h₄ := mul_le_mul_of_nonneg_right
        (hN.w059576 (i := 11) (j := 15) (by norm_num)) hN.w705503.le
    have h₅ := mul_pos (hN.w317451 11) hN.w705503
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.w485201 2) * w225675 T.w219048 +
        (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.w485201 2) * w225675 T.w219048 + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right w222759 (by positivity)
    _ = K.L * (K.lam + 2 * K.w485201 2) * w225675 T.w219048 + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.w085039]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst w744651) le_rfl

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.E (w932892 w060389)

namespace w983002

theorem w358064 {c : ℝ} (hc : 0 ≤ c) {R : ℕ} (hR : 1 ≤ R) :
    c * R * Real.log (2 * R) ≤ 2 * c * (R : ℝ) ^ 2 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have w463900 : Real.log (2 * R) ≤ 2 * R := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * R)
    linarith
  have hcR : 0 ≤ c * R := mul_nonneg hc (by positivity)
  calc c * R * Real.log (2 * R) ≤ c * R * (2 * R) := mul_le_mul_of_nonneg_left w463900 hcR
    _ = 2 * c * (R : ℝ) ^ 2 := by ring

end w983002

theorem w768730 : w553524 := by
  intro lattice w593960 A n ι _ _ K dep τ hK hS R q m hG
  obtain ⟨-, hfix, -⟩ := lattice K dep τ hK hS R q m hG
  have hvol : (A.v132842 q).w907786 (R.v749107 q m) = 0 := ((A.v132842 q).w453492 _ 0).2.1
  have w731930 := K.S.w727006.twist
  refine ⟨?_, ?_, ?_⟩
  · intro y z hy hz
    have h := w731930.box q (R.v749107 q m) y z K.S.w392597 hvol K.S.one_le hy.1 hz.1 hy.2.1 hz.2.1
    have hm := w983002.w358064 K.S.w727006.nonneg K.S.one_le
    have w575453 := hK.w894435
    simp only [v501792.w894435] at w575453
    linarith
  · intro g y hg hy
    obtain ⟨J', hdisj, w994600⟩ := hg
    have w512847 : w060389 g (R.Z ∘ Prod.map Sum.inl id) = R.Z ∘ Prod.map Sum.inl id :=
      funext fun x => w080701.Renaming.w238273 w994600 hdisj.symm (R.w279447 x.1 x.2)
    have w028350 : w932892 (w060389 g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π := by
      rw [w512847]
      have h0 : w932892 (R.Z ∘ Prod.map Sum.inl id) (R.Z ∘ Prod.map Sum.inl id) 0 := by
        simp [w932892, w080701.v780494]
      exact h0.trans hK.w987722.1.le
    have hd := hfix g w028350
    have e1 := (w731930.inv q g (g⁻¹ • R.v749107 q m)).2 y hy.1
    rw [smul_inv_smul] at e1
    have e2 := (w731930.w994276 q (g⁻¹ • R.v749107 q m) (R.v749107 q m) ((A.w713460 q g⁻¹ _).1.trans hvol) hvol).2.1 y
    have hdist : dist (g⁻¹ • R.v749107 q m) (R.v749107 q m) = dist (g • R.v749107 q m) (R.v749107 q m) := by
      rw [← dist_smul g, smul_inv_smul, dist_comm]
    have w142431 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hn : 0 ≤ w225675 y.w219048 := dist_nonneg
    have w270717 : 0 ≤ K.w485201 60 := (hK.w317451 60).le
    have w078760 : 3 * (m * Real.log ((q : ℕ) : ℝ)) ≤ K.J := by
      have h13 : (100 : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
        simpa using hK.w189020 (i := 0) (j := 13) (by norm_num)
      have hL := hK.w085039
      have hLp := hK.w848826
      have w381784 : 3 * K.L ≤ (K.Q : ℝ) ^ 13 * K.L := mul_le_mul_of_nonneg_right (by linarith) hLp.le
      linarith [hG.hi, hK.w846178.1]
    have w424931 : Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * dist (g⁻¹ • R.v749107 q m) (R.v749107 q m)) ≤
        K.w485201 60 * K.J * w225675 y.w219048 := by
      rw [hdist]
      calc Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * dist (g • R.v749107 q m) (R.v749107 q m))
          ≤ Real.log ((q : ℕ) : ℝ) * (w225675 y.w219048 * (m * (3 * K.w485201 60))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hn) w142431
        _ = K.w485201 60 * w225675 y.w219048 * (3 * (m * Real.log ((q : ℕ) : ℝ))) := by ring
        _ ≤ K.w485201 60 * w225675 y.w219048 * K.J := mul_le_mul_of_nonneg_left w078760 (mul_nonneg w270717 hn)
        _ = K.w485201 60 * K.J * w225675 y.w219048 := by ring
    rw [e1]
    have := (abs_le.1 e2).2
    linarith
  · intro y ε hy hε hh
    have hb := w593960 K dep τ hK hS R q m hG y ε hε fun l hl => hh ⟨l, hl⟩
    have hD := A.w285291 hy.1
    simp only [v166225.w781854]
    linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466
open w439130.G (w036615 w536022)

private theorem w833741 (hR : w920055) (hG : w976163) (hK' : w863981) (w467552 : w749415)
    (hB : w346647) (hD : w035077) {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : v479324 A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ) (hK : K.Std)
    (hS : v088177 K dep τ) (s t : w036615 dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.w152852 y ∧ K.w493815 y ∧ K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep s t) y (K.w485201 60) 100 1 ∧
      A.D y ≤ K.v818239 a.w975828 (G.wt dep s t) + K.w485201 60 * K.lam * K.J ∧ w225675 y.w219048 ≤ K.Q * K.lam ∧
      A.w781854 a.q a.Λ y ≤ 2 * K.w485201 9 * K.lam * K.J := by
  have hN := hK.num
  have w333706 := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).w443029 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.w955518]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.w189020 (by norm_num)
  obtain ⟨y, w181829, hrp, w173801⟩ := hK' K hK a.F a.w975828 (G.wt dep s t) a.w024166
    (fun α => (a.size α).1) w333706.card.2.2 hsum
  have w887369 : K.S.w889322 a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.w975828 a.w024166 w333706.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have w254702 := (hD K hN a.F (K.w581994 (w536022 dep)) (G.wt dep s t) (G.wt dep s t) y y (K.w485201 60) (K.w485201 60)
    100 100 1 1 w887369 hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.w695891 (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have w587241 : K.w765278 a.F (K.w581994 (w536022 dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.w485201 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (w467552 K hN a.F (K.w581994 (w536022 dep))).mono _ y _ _ _ _ _ _ hrp (hN.w841343 (by norm_num))
      (by norm_num) (hN.w078410 10)
  have w169087 := a.w464261 1 s t y one_pos hst w587241
  simp only [Nat.cast_one, one_mul] at w169087
  have w264636 : K.w485201 60 ≤ K.lam := (hN.w841343 (Nat.zero_le 60)).trans_eq v479324.w306008.w962076
  have w605702 : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.w311877, hN.w885716]
  have w280510 : K.w485201 60 * K.lam * K.J ≤ K.w485201 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.w841343 (by norm_num)) hN.w885716.le) hN.w705503.le
  refine ⟨y, hrp.1.1, w181829, hrp, w173801, ?_, ?_⟩
  · have := (abs_le.1 w254702).2
    linarith
  · unfold v166225.w781854
    linarith

theorem w703825 : w703409 := by
  intro hR hG hK' w467552 hB hD w506021 hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : w036615 dep → ℝ≥0, ∃ y : A.M.F, A.w152852 y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.w493815 y ∧ K.w765278 a.F (K.w581994 (w536022 dep)) (G.wt dep s t) y (K.w485201 60) 100 1 ∧
      A.D y ≤ K.v818239 a.w975828 (G.wt dep s t) + K.w485201 60 * K.lam * K.J ∧ w225675 y.w219048 ≤ K.Q * K.lam ∧
      A.w781854 a.q a.Λ y ≤ 2 * K.w485201 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := w833741 hR hG hK' w467552 hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (w506021 K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : w036615 dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.w485201 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.w485201 4 * K.J) ≤ A.w389865 a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.w829988 (i := 4) (by norm_num)
      linarith
  choose w499190 w388534 w005566 w432601 using hl
  exact ⟨⟨x, w499190, hxf, hxr, fun s t b => ⟨w388534 s t b, w005566 s t b⟩, w432601⟩⟩

end w439130.w906888.w682013.v992012

end

end
