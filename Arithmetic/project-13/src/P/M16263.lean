import P.M50448
import P.M29182
import P.M29223
import P.M87965
import P.M53991
import P.M33876
import P.M41117
import P.M79485
import Mathlib.NumberTheory.Primorial
import P.M46226
import P.M14641
import P.M80816
import P.M04379
import P.M41442
import P.M17151
import P.M61438
import P.M64825
import P.M00463
import P.M04402
import P.M25236
import P.M15526
import P.M30180

namespace w439130.v274497.w710782

theorem w876460 : w100131 :=
  w906508 w313507 w539272

theorem w201008 : w034114 := fun w483221 w235343 =>
  w588719 w492531 w204321 w351971 (w254838 w483221 w204321) w093086
      (w786555 w235343) (w859456 w235343)

theorem w780524 : w903060 := fun w483221 minor w683356 w426872 row =>
  w439308 minor w683356 row (w915424 w063338 w492531)
      (w605808 w483221 v262029.w988133.v625783.w916947)
    (w080781 w683356 w123356 w577524) (w980844 w683356 w577524 w426872) w678661

end w439130.v274497.w710782

noncomputable section
namespace w439130.v274497.w434779
open NumberField w439130.V w439130.V.v817492 w439130.One Real
variable {F : Type} [Field F]

theorem w338128 (w : AbsoluteValue F ℝ) {u x : F} {W : ℕ} (u0 : u ≠ 0) (hx : x ≠ 0)
    (hu : 0 < -log (w u))
    (h : |log (w x)| ≤ W * -log (w u)) :
    ∃ e : ℤ, e.natAbs ≤ W ∧ w (x / 1 * u ^ (-e)) ≤ 1 ∧ w (1 / x * u ^ (e + 1)) ≤ 1 := by
  have p₁ := w.pos hx
  have p₂ := w.pos u0
  have h₁ := (le_div_iff₀ hu).1 (Int.floor_le (-log (w x) / -log (w u)))
  have h₂ := (div_lt_iff₀ hu).1 (Int.lt_floor_add_one (-log (w x) / -log (w u)))
  generalize ⌊-log (w x) / -log (w u)⌋ = e at h₁ h₂
  have h₃ : (e : ℝ) ≤ W := le_of_mul_le_mul_right (by linarith [(abs_le.1 h).1]) hu
  have h₄ : (-W : ℝ) < e + 1 := lt_of_mul_lt_mul_right (by linarith [(abs_le.1 h).2]) hu.le
  have h₅ : e ≤ W := by exact_mod_cast h₃
  have h₆ : -(W : ℤ) < e + 1 := by exact_mod_cast h₄
  refine ⟨e, by omega, ?_, ?_⟩ <;> rw [← log_nonpos_iff (w.nonneg _), map_mul, map_zpow₀, map_div₀,
      map_one,
    log_mul (by positivity) (by positivity), log_zpow, log_div (by positivity) (by positivity),
        log_one] <;>
    push_cast <;> linarith

variable [NumberField F]

def w724445 (w : FinitePlace F) : ℝ := log (Ideal.absNorm w.maximalIdeal.asIdeal)

theorem w719291 (w : FinitePlace F) : 0 < w724445 w :=
  log_pos (Nat.one_lt_cast.2 (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))

theorem w105172 (w : FinitePlace F) {x : F} (hx : x ≠ 0) : log (w x) =
    -(order w x * w724445 w) := by
  have w573381 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
      WithZeroMulInt.toNNReal_neg_apply _ w573381,
    NNReal.coe_zpow, NNReal.coe_natCast, log_zpow, order, WithZero.toAdd_unzero_eq_log,
        Int.cast_neg, neg_mul, neg_neg,
    w724445]

theorem w146428 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  have h := FinitePlace.norm_le_one F w.maximalIdeal x
  rwa [FinitePlace.norm_embedding_eq] at h

theorem w562421 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by simpa using w146428 w n

theorem w443284 (w : FinitePlace F) {W : ℕ} (h : w (primorial W : F) = 1) {e : ℤ}
    (h₀ : e ≠ 0)
    (he : e.natAbs ≤ W) : w (e : F) = 1 := by
  have nat : ∀ m : ℕ, w (m : F) ≤ 1 := fun m => by simpa using w562421 w m
  have key : ∀ m : ℕ, m ≠ 0 → m ≤ W → w (m : F) = 1 := fun m => by
    induction m using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p m hp ih =>
      intro h₁ h₂
      have m0 : m ≠ 0 := right_ne_zero_of_mul h₁
      obtain ⟨c, hc⟩ : p ∣ primorial W :=
          Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right p m0.bot_lt).trans h₂)), hp⟩)
      rw [hc, Nat.cast_mul, map_mul] at h
      rw [Nat.cast_mul, map_mul, ih m0 ((Nat.le_mul_of_pos_left m hp.pos).trans h₂), mul_one]
      exact le_antisymm (nat p) (h.ge.trans (mul_le_of_le_one_right (apply_nonneg _ _) (nat c)))
  have := key e.natAbs (Int.natAbs_ne_zero.2 h₀) he
  rcases Int.natAbs_eq e with h' | h' <;> rw [h']
  · simpa using this
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (w.1.map_neg _).trans this

theorem w941083 (y : F) : (Function.support fun w : FinitePlace F => log (w y)).Finite := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · exact (FinitePlace.hasFiniteMulSupport hy).subset fun w h e =>
        h ((congrArg log e).trans log_one)

theorem w320726 {y : F} (hy : y ≠ 0) (T : Finset (FinitePlace F))
    (h : (Function.support fun w : FinitePlace F => log (w y)) ⊆ T) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * log (v y) + ∑ w ∈ T, log (w y) = 0 :=
  v665907.w111065 y hy T fun w hw =>
    eq_one_of_pos_of_log_eq_zero (w.1.pos hy) (by_contra fun e => hw (h e))

theorem w706914 (y : F) (T : Finset (FinitePlace F)) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * |log (v y)| + ∑ w ∈ T, |log (w y)| ≤
        2 * (Module.finrank ℚ F * w351061.ht y) := by
  have one : ∀ t : F, ∑ v : InfinitePlace F, (v.mult : ℝ) * posLog (v t) + ∑ w ∈ T, posLog (w t) ≤
      Height.logHeight₁ t := fun t => by
    classical
    obtain ⟨fin, le⟩ := v756704.w099184 F Unit (fun _ => t) (fun _ => ()) fun _ => ()
    rw [finsum_eq_sum_of_support_subset (s := T ∪ fin.toFinset) _ fun w
        h => by simpa using Or.inr (by simpa using h),
      Fintype.sum_unique fun _ : Unit => Height.logHeight₁ t] at le
    exact le_trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left
      fun _ _ _ => posLog_nonneg)) le
  have := add_le_add (one y) (one y⁻¹)
  rw [w351061.ht, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]
  simp only [abs_log_eq_posLog_add_posLog_inv, mul_add, Finset.sum_add_distrib]
  simp only [map_inv₀, Height.logHeight₁_inv] at this
  linarith

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {s r r' : ℕ} {𝓛 : v963597 σ r} {c₀ : 𝓛.γ → F}
  (ε : Fin s ≃ σ) {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F}

theorem w196662 (w552858 : w588642 𝓛 c₀ x V A) (w : AbsoluteValue F ℝ) (w568087 : w289150 σ s 𝓛.s r)
    (u : Bool × Bool → Fˣ) (D l' : ℕ)
    {W : ℕ} (w803705 : w568087.w225876 W) (hu : ∀ b, w (u (b, w568087.real)) ≤ 1)
    (hw : if w568087.real then w 2 = 2 else IsNonarchimedean w)
    (hk : w568087.kind = 1 → w (w568087.e w568087.i₀) = 1 ∧ ∀ l, w (w568087.e l) ≤ 1)
    (hx : ∀ l, w (x l / 1 * (u (false, w568087.real) : F) ^ (-w568087.e l)) ≤ 1 ∧
      w (1 / x l * (u (false, w568087.real) : F) ^ (w568087.e l + if w568087.kind = 2 then 1 else 0)) ≤ 1)
    (hB : (A.submatrix id w568087.B).det ≠ 0 ∧ ∀ b y, (∀ j, (ν b + Matrix.vecMul y A) (w568087.B j) = 0) →
      ∀ l, w (u (true, w568087.real) * ((ν b + Matrix.vecMul y A) l / x l)) ≤ 1) {O : ℝ}
    (hO : ∀ C : Matrix σ σ F, C.det ≠ 0 →
        (∀ a, ∃ ρ : F, w (u (false, w568087.real) * ρ) ≤ 1 ∧ (w568087.kind ≠ 1 → ρ = 0) ∧
      ∀ l, w ((C * V) a l / x l - ρ * w568087.e l) ≤ 1) → O ≤ -log (w C.det)) :
    ∃ κ : w289150 σ s 𝓛.s r, κ.v703907 (w426520 ε x V A ν) W ∧
      (∀ i, w (v687809 u κ.real (κ.v493246 (w426520 ε x V A ν) i)) ≤ 1) ∧
      log (w (v687809 u κ.real (κ.w464261 (w426520 ε x V A ν) D W l'))) + l' * O ≤
        D * log (w (∏ l, x l)) - l' * log (w (∏ i, x (.inl i))) -
          (Fintype.card (σ ⊕ Fin r) * (D + 1) : ℕ) * log (w (u (true, w568087.real))) +
          (w568087.v798554 D W - if w568087.kind = 1 then (l' : ℝ) else 0) * -log (w (u (false, w568087.real))) := by
  have x0 := w552858.ne_zero
  have hV : ∀ a b, (w426520 ε x V A ν).x (.inl (ε b)) * (w426520 ε x V A ν).V (.inl (ε b)) a =
      if a = b then 1 else 0 :=
    fun a b => (mul_div_cancel₀ _ (x0 _)).trans ((w552858.dual _ _).trans (by simp))
  have base : w568087.v929462 (w426520 ε x V A ν) ≠ 0 := by
    refine ne_of_eq_of_ne ?_ (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) =>
      inv_ne_zero (x0 (w568087.B i))) hB.1)
    rw [← Matrix.det_transpose, ← Matrix.det_mul_column]
    exact congrArg Matrix.det (Matrix.ext fun i j => div_eq_inv_mul _ _)
  have col : ∀ a c l, (w426520 ε x V A ν).ν l a + ∑ k, (w426520 ε x V A ν).A l k * c k =
      (ν a + Matrix.vecMul c A) l / x l := fun a c l => by
    simp only [w426520, Pi.add_apply, Matrix.vecMul, dotProduct, add_div, Finset.sum_div]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  obtain ⟨τ, p0, he, C, hC, hρ⟩ := w553231 w w568087 (w426520 ε x V A ν) ε
      (u (false, w568087.real)).ne_zero (hu false)
    (hu true) hV hw hk hx base fun a c h l => by
      rw [col]
      exact hB.2 a c (fun j => (div_eq_zero_iff.1 ((col a c _).symm.trans (h j))).resolve_right
          (x0 _)) l
  refine ⟨{w568087 with τ := τ}, ⟨w803705, base.isUnit, fun i => (p0 i).isUnit⟩, he, ?_⟩
  have h₁ := congrArg log (w289150.w878818 {w568087 with τ := τ} _ w ε (fun h => (hk h).1) hV)
  have h₂ := congrArg (fun y => log (w y)) hC
  have C0 := right_ne_zero_of_mul_eq_one hC
  have h₃ := hO (C.submatrix ε.symm ε.symm) (by rwa [Matrix.det_submatrix_equiv_self]) fun a => by
    obtain ⟨ρ, ρ₁, ρ₂, w803245⟩ := hρ (ε.symm a)
    refine ⟨ρ, ρ₁, ρ₂, fun l => (congrArg (fun y => w (y - _)) ?_).trans_le (w803245 l)⟩
    simp [Matrix.mul_apply, ← ε.sum_comp, Finset.sum_div, w426520, mul_div_assoc]
  have w570589 : (w289150.w049674 {w568087 with τ := τ} (s + r) : ℝ) * l' = if w568087.kind =
      1 then (l' : ℝ) else 0 := by
    simp [w289150.w049674]
  have a₁ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 l)
  have a₂ := w.pos (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => x0 (.inl l))
  have a₃ := w.pos (p0 (Fin.last _))
  have a₄ := w.pos (p0 ⟨s, by omega⟩)
  have a₅ := w.pos (u (false, w568087.real)).ne_zero
  have a₆ := w.pos (u (true, w568087.real)).ne_zero
  have a₇ := w.pos C0
  clear hO hB hx hk hw hu hρ he col base hV w803705 hC
  rw [Matrix.det_submatrix_equiv_self] at h₃
  replace h₁ := (log_mul a₃.ne' a₂.ne').symm.trans (h₁.trans log_one)
  simp only [map_mul, map_zpow₀, map_one, log_one] at h₂
  rw [log_mul (by positivity) a₇.ne', log_mul (by positivity) a₄.ne', log_zpow] at h₂
  change log (w ((∏ l, x l) ^ D * _ ^ l' / _ ^ l' * _ ^ (_ - (w568087.v798554 D W : ℤ)) * _ ^ _)) + _ ≤ _
  rw [← w570589, map_mul, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, map_zpow₀, map_zpow₀,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_zpow, log_zpow]
  simp only [w289150.w464261]
  push_cast
  linear_combination (l' : ℝ) * h₁ - (l' : ℝ) * h₂ + mul_le_mul_of_nonneg_left h₃
      (Nat.cast_nonneg (α := ℝ) l')

theorem w138073 (s' W : ℕ) : {κ : w289150 σ s s' r | κ.w225876 W}.Finite :=
  (((Set.Finite.pi' fun _ : σ ⊕ Fin r => Set.finite_Icc (-W : ℤ) W).prod
      (Set.finite_univ (α := Fin 3 × Bool × (σ ⊕ Fin r) ×
    (Fin (s + r) ≃ σ ⊕ Fin r) × (Fin s' → σ ⊕ Fin r)))).image
    fun y => ⟨y.2.1, y.2.2.1, y.1, y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2⟩).subset fun κ h =>
      ⟨⟨κ.e, κ.kind, κ.real, κ.i₀, κ.τ, κ.B⟩,
          ⟨fun l => by have := h.1 l; constructor <;> dsimp only <;> omega, trivial⟩, rfl⟩
end

end w439130.v274497.w434779

end

namespace w439130.v274497
open v827334 v262029.w988133.v477383

theorem w234184 : w055664 := fun bounded =>
  w763029 w376496
    (w182030 (w780225 bounded v479796) w975100 w325973 w922357
        w071665) w617173
    w071665 (w152639 bounded w444820 w520816 w477998 w346697
        w325973) w358618 bounded

end w439130.v274497

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField w357961.w560388.w846893 w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One
open w439130.w906888 w439130.w906888.w487073

section
variable {F : Type} [Field F] [NumberField F]

private theorem w652693 {σ : Type} {e e' : ℕ} {h h' : ℝ} {t : σ → F}
    (H : w739731 e h t) (he : e ≤ e') (hh : h ≤ h') :
    w739731 e' h' t :=
  let ⟨P, h₁, h₂, h₃, h₄⟩ := H
  ⟨P, h₁, h₂.trans he, fun a => (h₃ a).trans hh, h₄⟩

omit [NumberField F] in
private theorem w700975 {Φ : Type} {v : Φ → F} {b : Bool} {μ : Option (Φ × (Bool × Bool → ℤ))}
    {y : F × F × ℤ × ℤ}
    (h : v760179 v b μ y) (u : Bool × Bool → Fˣ) (h₀ : y.2.1 ≠ 0) : μ.elim 0 (w864373 v u) =
        v687809 u b y := by
  refine mul_left_cancel₀ h₀ ((h.spec u).trans ?_)
  rw [v687809, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h₀, mul_assoc]
  simp

private theorem v037104 {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' W : ℕ}
    {κ : w289150 σ s s' r}
    {z : w636955 (σ ⊕ Fin r) s s' r' F} (h : κ.v703907 z W) (hx : ∀ l, z.x l ≠ 0) : ∀ i,
        (κ.v493246 z i).2.1 ≠ 0 := by
  rintro ((((_ | l) | l) | ⟨_ | l, a | j⟩) | (_ | j))
  exacts [one_ne_zero, one_ne_zero, hx l, one_ne_zero, (h.2.2 _).ne_zero, h.2.1.ne_zero,
      (h.2.2 _).ne_zero, one_ne_zero,
    mul_ne_zero (by split_ifs <;> simp) (h.2.2 _).ne_zero]
end

theorem w691151 : w550665 := by
  classical
  rintro w630835 w727006 w436837 w123472 a G G' ⟨w522146, up⟩ hM hF F _ _ σ _ _ r 𝓛 c₀ K k δ l y g Q x V A J Λ hr hs
      hk hK hδ hy hl ha hg w552858
    ⟨γ', _, c', r', ν, w289069, hc', hr', hq, hN⟩ w513829 hH w169087
  obtain ⟨mono, w857491, add, -⟩ := (w727006 a).2.2 G w522146
  obtain ⟨l', e₁, e₂, e₃, e₄⟩ := w632354 hr (by omega : r ≤ K) hk hl
  have lt : l < 2 ^ l := Nat.lt_two_pow_self
  rw [pow_succ] at ha
  have sec := fun γ Φ ψ 𝓜 𝒩 j I => w123472 σ γ Φ ψ
      (Fintype.card σ) r r' K δ l y l' 𝓛 𝓜 𝒩 j I hr hK hy e₁
  have w560959 : l + 10 * K + 10 ≤ K * 2 ^ l * (l + 10 * K + 10) :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have w989068 : K * 2 ^ l * (l + 10 * K + 10) ≤ a ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  generalize K * 2 ^ l * (l + 10 * K + 10) = W at sec w560959 w989068
  generalize l + 10 * K + 10 = D at sec w560959 e₂ e₃
  have pa : ∀ e ≤ 100, a ^ e ≤ G^[1] g :=
      fun e he => w857491 0 g a e (by omega) (he.trans (Nat.pow_le_pow_left (by omega : 10 ≤ a + 10) 2))
  have K1 : K ≤ G^[1] g := le_trans (by rw [pow_one]; omega) (pa 1 (by norm_num))
  have w352017 : W ≤ G^[1] g := w989068.trans (pa 3 (by norm_num))
  have n₁ : _ ≤ G^[2] g := (add 1 g K W K1 w352017).1
  have n₂ : _ ≤ G^[2] g := (add 1 g (G g) K le_rfl K1).1
  have n₃ : _ ≤ G^[2] g := (add 1 g W W w352017 w352017).1
  have n₄ : _ ≤ G^[3] g := (add 2 g ((W + 1) ^ 2) (K + 1) (by nlinarith) (by omega)).1
  have w337845 : G (G^[2] g) = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have w294147 : _ ≤ G^[4] g := (add 3 g _ _ le_rfl le_rfl).1
  have w948922 : G^[4] g ≤ G' g := (mono 4 9 g g (by norm_num) le_rfl).trans (up g)
  have w085986 : G^[2] g ≤ G^[3] g := mono 2 3 g g (by norm_num) le_rfl
  clear mono w857491 add pa up
  generalize G^[2] g = g₂ at *
  generalize G^[3] g = g₃ at *
  have w459173 : 0 ≤ Λ := by
    obtain ⟨-, -, m, -, h, -⟩ := hN
    exact (v896959.w779849 m).trans h
  have H1 : 1 + Λ ≤ v319926 c₀ + Λ := add_le_add
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))) le_rfl
  have E₁ : w697787 F ≤ w067547 (G' g) F := (w630835 F).1 ▸ ((w630835 F).2 1).2.2 _ (by omega)
  have E₃ : w067547 g₃ F ≤ w067547 (G' g) F := ((w630835 F).2 g₃).2.2 _ (by omega)
  have E₀ := ((w630835 F).2 (G' g)).1
  have w765248 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (v319926 c₀ + Λ + w067547 (G' g) F) ≤ J :=
      fun t h => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) w513829
    exact_mod_cast h.trans ((Nat.mul_le_mul_left _
        (Nat.lt_pow_self (by omega : 1 < Q + 2)).le).trans
      ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))))
  have w641148 : ∀ t : ℕ, t ≤ (Q + 2) ^ g₃ * g₃ → t * (v319926 c₀ + Λ) ≤ J := fun t h =>
    (mul_le_mul_of_nonneg_left (by linarith) t.cast_nonneg).trans (w765248 t h)
  have w413276 : Q + 2 ≤ (Q + 2) ^ g₃ := Nat.le_self_pow (by omega) _
  have HJ : v319926 c₀ + Λ ≤ J := by simpa using w641148 1 (Nat.mul_pos (by omega) (by omega))
  have w847787 : 0 ≤ J := by linarith
  obtain ⟨u, w568087, κ₁, u₁, w188269, u₃, u₄, u₅⟩ :=
      w436837 F σ r r' _ K k D W l' 𝓛 c₀ (Fintype.equivFin σ).symm x V A ν J Λ hr hK hk e₂
    w560959 e₃ w552858 hN ((mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans
      (w765248 _ (le_trans (by rw [mul_assoc, mul_comm (K + 1)]; omega)
          (Nat.le_mul_of_pos_left _ (by omega))))) hH w169087
  rcases hM F σ γ' _ r r' δ g D W l' 𝓛 c₀ (Fintype.equivFin σ).symm c' x V A ν Λ hs
      (by omega) hr' e₂ w560959 w989068 hg w289069 hc' hδ w552858
    hN hq with h | ⟨γ, Φ, ψ, _, _, _, 𝓜, I, c, j, 𝒩, ϑ, v, val, size, sat, hc, w104601, pt, w573381, hz, all⟩
  · refine w652693 h (by omega) ((le_div_iff₀' (by positivity)).2 ?_)
    have := w641148 ((Q + 1) * G g) (Nat.mul_le_mul (by omega) (by omega))
    push_cast at this
    linarith
  choose f₀ hf₀ using fun w => all _ (w188269 _ (.inl ⟨w, rfl⟩))
  choose f₁ hf₁ using fun w => all _ (w188269 _ (.inr ⟨w, rfl⟩))
  obtain ⟨-, -, rep⟩ := w104601 F c _ ϑ v sat pt
  rw [hz] at rep
  have w536605 := fun f i => w700975 ((rep f).2.2 i) u (v037104 (rep f).1 w552858.ne_zero i)
  have w464261 := fun f => w700975 (rep f).2.1 u (pow_ne_zero _ ((rep f).1.2.2 _).ne_zero)
  have le : G g ≤ g₂ := by omega
  have w236842 : ∀ {ι : Type} {P : MvPolynomial ι ℤ}, v992012 (G g) P → v992012 g₂ P := fun h =>
    ⟨h.1.trans le, h.2.trans (Nat.pow_le_pow_right two_pos le)⟩
  have deg : ∀ {p : ℕ} [Fact p.Prime] {ι : Type}
      {P : v129527 (w357961.w080701.w702044 p) fun _ : ι => 2 ^ l + 1},
      P ∈ w271546 p _ _ 1 (20 * K * W : ℕ) → P ∈ w271546 p _ _ 1 g₂ := fun h =>
    w606670.2 fun b hb => (w606670.1 h b hb).trans (Nat.cast_le.2 (by linarith))
  obtain ⟨v₁, v₂, v₃, w093647, w330774, w913230, w843549⟩ := val
  have cs : 𝓛.s ≤ Fintype.card σ := (Fintype.card_fin _).ge.trans (Fintype.card_le_of_embedding 𝓛.e)
  refine w652693 (hF γ Φ _ ψ _ _ 𝓜 I 𝒩.classes (2 ^ l + 1) g₂ Q
      ⟨v₁, v₂, v₃.trans le, w236842 w093647,
    ⟨w330774.1.trans le, fun i => w236842 (w330774.2 i)⟩, fun f => ⟨(w913230 f).1.trans le, fun i => w236842 ((w913230 f).2 i)⟩,
        fun b => w236842 (w843549 b)⟩
    ⟨size.1.trans le, fun f i => ⟨(size.2 f i).1.trans le, fun b μ h =>
        ((size.2 f i).2 b μ h).trans le⟩⟩ hs (Nat.succ_pos _)
    (by omega) (fun p _ hp c hc Ω _ _ T Θ v h₁ h₂ => ?_) F J c _ ϑ v u f₀ f₁ ?_ (fun i => ?_) sat pt
    (fun f => (w573381 f).trans ?_) (fun b => (u₁ b).trans (mul_le_mul_of_nonneg_right ?_ w847787))
        (fun w i => ?_) (fun w i => ?_) ?_)
    (by omega) le_rfl
  · obtain ⟨P, P₁, P₂, P₃⟩ := sec γ Φ ψ 𝓜 𝒩 j I w104601 p (by omega) c hc Ω T Θ v h₁ h₂
    exact ⟨P, deg P₁, P₂, fun f => let ⟨R, R₁, R₂⟩ := P₃ f; ⟨R, deg R₁, R₂⟩⟩
  · have := w765248 ((Q + 2) ^ g₃) (Nat.le_mul_of_pos_right _ (by omega))
    rw [w337845]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans this
  · have := w641148 ((Q + 2) ^ g₃ * G g) (Nat.mul_le_mul_left _ (by omega))
    rw [w337845]
    push_cast at this
    exact (mul_le_mul_of_nonneg_left (hc i) (by positivity)).trans (by rwa [← mul_assoc])
  · have h₂ : (G g * (K + 1) : ℝ) ≤ g₂ := by exact_mod_cast (by linarith : G g * (K + 1) ≤ g₂)
    linarith [mul_le_mul_of_nonneg_left (add_le_add HJ hH) (Nat.cast_nonneg (α := ℝ) (G g)),
        mul_le_mul_of_nonneg_right h₂ w847787]
  · exact_mod_cast (by omega : 6 * K + 1 ≤ g₂)
  · exact (congrArg w (w536605 _ i)).trans_le (hf₀ w ▸ u₃ w i)
  · exact (congrArg w (w536605 _ i)).trans_le (hf₁ w ▸ u₄ w i)
  · have e : ∀ f, 𝒩.classes.w464261 v u f = _ := w464261
    have h : Module.finrank ℚ F * J ≤ w136331 (𝒩.classes.w464261 v u) f₀ f₁ := by
      simpa only [w136331, e, hf₀, hf₁] using u₅
    exact h.trans (le_mul_of_one_le_left ((mul_nonneg (Nat.cast_nonneg _) w847787).trans h)
        (Nat.one_le_cast.2 (by omega)))

end w439130.v274497

end

noncomputable section
namespace w439130.v274497
open MvPolynomial NumberField w439130.V w439130.V.v817492 w439130.V.w618655 w439130.One w439130.One.w455043
  w439130.w906888.w487073
open w439130.V.w214750.v126221 (subst)

private theorem w917806 {γ ι F : Type} [Field F] (c : γ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  rw [subst, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans
      (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  rcases i with i | i <;> simp

theorem w039822 : w455043 := by
  intro w630835 w727006 gate F _ _ K k L Q s r 𝓛 c x V A J hk w394241 hs hr hK hs' size w552858 w513829 hsum w169087
  obtain ⟨l, hl⟩ : ∃ l, l = 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) := ⟨_, rfl⟩
  have le : v538031 (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ w289288 K k L :=
    (w324033 w727006 l _ _ (le_trans (by omega) (w944765 L K l))).trans
      (w834081 (le_trans (Nat.le_add_right _ 2) (hl ▸ w988879 K k L hk)))
  have gate := gate (2 ^ (l + 1)) F (Fin s) r 𝓛 c K k (2 ^ L) l (2 * L + 4 * K + 40)
      (2 ^ 2 ^ L) Q x V A J 0 hr
    (hs.trans_eq hs'.symm) hk ((congrArg (· + r) (Fintype.card_fin s)).trans_le hK)
    (fun i => (w917806 _ _).trans (size.2.2 i).1) (hl ▸ w414030 K k L w394241) hl.ge le_rfl
    size w552858
  generalize v538031 (2 ^ (l + 1)) 8 (2 ^ 2 ^ L) = E at le gate
  generalize 2 ^ 2 ^ w289288 K k L = κ at le w513829 ⊢
  have w069986 : Function.Surjective 𝓛.e :=
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨𝓛.e.injective, by simp [hs']⟩).2
  have red : ∀ q, v354052 x A (Fin.elim0 : Matrix (Fin 0) _ F) q :=
      fun q => ⟨fun j => .inl (𝓛.e j), by
    rw [show A.submatrix id (fun j => Sum.inl (𝓛.e j)) = 1 from Matrix.ext fun i j => w552858.w108307 i j,
        Matrix.det_one]
    exact one_ne_zero, fun b => b.elim0⟩
  obtain ⟨H, H0, deg, coeffs, ev⟩ := gate
      ⟨Empty, inferInstance, Empty.elim, 0, Fin.elim0, by simp, fun j => j.elim, by simp,
    fun b => b.elim0, fun b => b.elim0, fun z => ⟨z ∘ 𝓛.e, 0, fun i => by
      obtain ⟨j, rfl⟩ := w069986 i
      simp [Matrix.vecMul, dotProduct, w552858.w108307]⟩, 1, one_ne_zero, by
      have : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
      simp [v896959.w168457, this], fun _ => red _, fun _ => red _⟩ (le_trans (by
      have h₀ : 0 ≤ v319926 c := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ =>
        div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _))
      have h₁ := (w630835 F).2 E
      push_cast
      exact mul_le_mul (pow_le_pow_right₀ (by linarith [Q.cast_nonneg (α := ℝ)]) le)
          (by linarith [h₁.2.2 κ le])
        (by linarith [h₁.1]) (by positivity)) w513829) hsum w169087
  refine ⟨rename 𝓛.e H, fun h => H0 (rename_injective _ 𝓛.e.injective (by rwa [map_zero])),
    (totalDegree_rename_le _ _).trans (deg.trans le), fun α => ?_, by rwa [eval_rename]⟩
  obtain ⟨α, rfl⟩ := Finsupp.mapDomain_surjective w069986 α
  rw [coeff_rename_mapDomain _ 𝓛.e.injective]
  exact coeffs α

end w439130.v274497

end
