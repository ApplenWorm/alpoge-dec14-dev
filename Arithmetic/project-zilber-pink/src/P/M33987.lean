module
public import P.M63914
public import P.M52545
import P.M07387
import P.M88122
import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580
open w357961 w357961.w080701 w903466

namespace w169977

theorem w542989 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) (y : w560912 𝔏) {n n' : v.T.tow738040.X}
    (hn : v.w907786 n = 0) (hn' : v.w907786 n' = 0) : |v.b y n - v.b y n'| ≤ w225675 y.w219048 * dist n n' := by
  have h0 : ∀ m, v.b 0 m = 0 := by
    intro m
    have := v.w110835 0 0 y m
    simpa [w903466.v720974] using this
  have h := (v.w453492 y 0).2.2.2.2 n n' hn hn'
  simpa [h0, w560912.w598705, w903466.w225675] using h

theorem w272206 {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏) (y y' : w560912 𝔏) {n : v.T.tow738040.X}
    (hn : v.w907786 n = 0) : |v.b y n - v.b y' n| ≤ dist y.w219048 y'.w219048 * dist n v887503.o := by
  have h := (v.w453492 y y').2.2.2.2 n v887503.o hn v.w464316
  simpa [v.w206923] using h

theorem w816298 {Γ : Type} [Fintype Γ] [Nonempty Γ] {Z : w131897 → Γ} (w512847 : Loc Z) :
    H Z ≤ Real.log 2 + Real.log (Fintype.card Γ) := by
  obtain ⟨c₀⟩ := ‹Nonempty Γ›
  have h := w304879 w512847 c₀
  have hp0 : 0 ≤ v780494 (fun ω => Z ω ≠ c₀) := by unfold v780494; positivity
  have hp1 := w063112.w019106 (fun ω => Z ω ≠ c₀)
  have hb := Real.binEntropy_le_log_two (p := v780494 fun ω => Z ω ≠ c₀)
  have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  nlinarith

end w169977

theorem w884961 (w : w178017) (ℓ : Nat.Primes) {Γ : Type} [Fintype Γ] [Nonempty Γ] {V Y' : w131897 → Γ}
    (hV : Loc V) (hY : Loc Y') (γ : w328301) (pB w043532 J₀ : w.A.M.F) (β : ℝ≥0) {T τ w399668 w317754 K : ℝ}
    (hτ : v780494 (fun ω => w205776 γ V ω ≠ Y' ω) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log 2 + Real.log (Fintype.card Γ) ≤ T)
    (w513829 : (β : ℝ) * w530770 (w851296 w.A.tow058570 V) J₀ - K ≤ w530770 (w851296 w.A.tow058570 V) (β • pB))
    (w619423 : dist ((w.A.pl ℓ).v885041 (β • pB)) ((w.A.pl ℓ).v885041 (β • w043532)) ≤ w399668)
    (hshift : dist ((w.A.pl ℓ).v885041 (β • (γ • w043532))) ((w.A.pl ℓ).v885041 (β • w043532)) ≤ w317754) :
    (β : ℝ) * w530770 (w851296 w.A.tow058570 V) J₀ - (K + √T * (w399668 + w317754) + 2 * w176568 τ T * (β * w225675 w043532)) ≤
      (w.A.pl ℓ).b (w851296 w.A.tow058570 Y') ((w.A.pl ℓ).v885041 (β • w043532)) := by
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w203211 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w850081 : ∀ {Z : w131897 → Γ}, Loc Z → (w851296 w.A.tow058570 Z).v463997 = 0 := fun w512847 => (w.A.tow058570.w292090 (w437213 w512847)).1
  have w254702 : ∀ {Z : w131897 → Γ}, Loc Z → w225675 (w851296 w.A.tow058570 Z).w219048 ≤ √T := by
    intro Z w512847
    have h1 : w225675 (w851296 w.A.tow058570 Z).w219048 ^ 2 = H Z := by rw [w560912.w643623 hm, w850081 w512847, w761826 w512847]; ring
    have h2 := w169977.w816298 w512847
    have h3 : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    rw [← Real.sqrt_sq (w603083 _)]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  have hB : 0 ≤ w399668 := le_trans dist_nonneg w619423
  have hS : 0 ≤ w317754 := le_trans dist_nonneg hshift
  have hv1 : (w.A.pl ℓ).w907786 ((w.A.pl ℓ).v885041 (β • pB)) = 0 := ((w.A.pl ℓ).w453492 (β • pB) 0).2.1
  have w291978 : (w.A.pl ℓ).w907786 ((w.A.pl ℓ).v885041 (β • w043532)) = 0 := ((w.A.pl ℓ).w453492 (β • w043532) 0).2.1
  have w677075 : (w.A.pl ℓ).w907786 ((w.A.pl ℓ).v885041 (β • (γ • w043532))) = 0 := ((w.A.pl ℓ).w453492 (β • (γ • w043532)) 0).2.1
  have s2 : w530770 (w851296 w.A.tow058570 V) (β • pB) ≤ (w.A.pl ℓ).b (w851296 w.A.tow058570 V) ((w.A.pl ℓ).v885041 (β • pB)) := by
    have h := ((w.A.pl ℓ).w429547 (w851296 w.A.tow058570 V) (β • pB)).1
    rw [w560912.w401340 hm, w850081 hV, zero_mul, sub_zero] at h
    exact h
  have w624511 : (w.A.pl ℓ).b (w851296 w.A.tow058570 V) ((w.A.pl ℓ).v885041 (β • pB)) ≤ (w.A.pl ℓ).b (w851296 w.A.tow058570 V) ((w.A.pl ℓ).v885041 (β • w043532)) + √T * w399668 := by
    have h := w169977.w542989 (w.A.pl ℓ) (w851296 w.A.tow058570 V) hv1 w291978
    have h' : w225675 (w851296 w.A.tow058570 V).w219048 * dist ((w.A.pl ℓ).v885041 (β • pB)) ((w.A.pl ℓ).v885041 (β • w043532)) ≤ √T * w399668 :=
      mul_le_mul (w254702 hV) w619423 dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (w851296 w.A.tow058570 V) ((w.A.pl ℓ).v885041 (β • pB)) - (w.A.pl ℓ).b (w851296 w.A.tow058570 V) ((w.A.pl ℓ).v885041 (β • w043532)))]
  have w886459 : (w.A.pl ℓ).b (w851296 w.A.tow058570 V) ((w.A.pl ℓ).v885041 (β • w043532)) = (w.A.pl ℓ).b (w851296 w.A.tow058570 (w205776 γ V)) ((w.A.pl ℓ).v885041 (β • (γ • w043532))) := by
    have e1 := (w.A.w504797 ℓ γ (β • w043532) (w851296 w.A.tow058570 V) ((w.A.pl ℓ).v885041 (β • w043532))).2
    have e2 : w.A.tow058570.v481252 γ (w851296 w.A.tow058570 V) = w851296 w.A.tow058570 (w205776 γ V) := by rw [← w.A.tow058570.v050755]; exact w700113 γ hV
    have w694113 : γ • ((w.A.pl ℓ).v885041 (β • w043532)) = (w.A.pl ℓ).v885041 (β • (γ • w043532)) := by
      rw [← (w.A.w504797 ℓ γ (β • w043532) (w851296 w.A.tow058570 V) ((w.A.pl ℓ).v885041 (β • w043532))).1, w.A.tow058570.w527087, ← w.A.tow058570.v050755]
    rw [← e1, e2, w694113]
  have w407511 : (w.A.pl ℓ).b (w851296 w.A.tow058570 (w205776 γ V)) ((w.A.pl ℓ).v885041 (β • (γ • w043532))) ≤ (w.A.pl ℓ).b (w851296 w.A.tow058570 (w205776 γ V)) ((w.A.pl ℓ).v885041 (β • w043532)) + √T * w317754 := by
    have h := w169977.w542989 (w.A.pl ℓ) (w851296 w.A.tow058570 (w205776 γ V)) w677075 w291978
    have h' : w225675 (w851296 w.A.tow058570 (w205776 γ V)).w219048 * dist ((w.A.pl ℓ).v885041 (β • (γ • w043532))) ((w.A.pl ℓ).v885041 (β • w043532)) ≤ √T * w317754 :=
      mul_le_mul (w254702 (hV.w205776 γ)) hshift dist_nonneg (Real.sqrt_nonneg _)
    linarith [le_abs_self ((w.A.pl ℓ).b (w851296 w.A.tow058570 (w205776 γ V)) ((w.A.pl ℓ).v885041 (β • (γ • w043532))) - (w.A.pl ℓ).b (w851296 w.A.tow058570 (w205776 γ V)) ((w.A.pl ℓ).v885041 (β • w043532)))]
  have w215507 : (w.A.pl ℓ).b (w851296 w.A.tow058570 (w205776 γ V)) ((w.A.pl ℓ).v885041 (β • w043532)) ≤ (w.A.pl ℓ).b (w851296 w.A.tow058570 Y') ((w.A.pl ℓ).v885041 (β • w043532)) + 2 * w176568 τ T * (β * w225675 w043532) := by
    have h := w169977.w272206 (w.A.pl ℓ) (w851296 w.A.tow058570 (w205776 γ V)) (w851296 w.A.tow058570 Y') w291978
    have hc : 0 ≤ Real.log (Fintype.card Γ) := Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hd : dist (w851296 w.A.tow058570 (w205776 γ V)).w219048 (w851296 w.A.tow058570 Y').w219048 ≤ 2 * w176568 τ T :=
      le_trans (w560912.w473092 hm _ _) (w545772 w.A.tow058570 (hV.w205776 γ) hY hτ hτ2 (by linarith))
    have ho : dist ((w.A.pl ℓ).v885041 (β • w043532)) v887503.o ≤ β * w225675 w043532 := by
      rw [(w.A.pl ℓ).w128974, w560912.w500733, w903466.w889675]
      have h1 := w560912.w643623 hm w043532
      have h2 : w225675 w043532.w219048 ≤ w225675 w043532 :=
        (sq_le_sq₀ (w603083 _) (w603083 _)).1 (by rw [h1]; nlinarith [sq_nonneg w043532.v463997])
      exact mul_le_mul_of_nonneg_left h2 β.2
    have hf : 0 ≤ 2 * w176568 τ T := by unfold w176568; positivity
    have h' := mul_le_mul hd ho dist_nonneg hf
    linarith [le_abs_self ((w.A.pl ℓ).b (w851296 w.A.tow058570 (w205776 γ V)) ((w.A.pl ℓ).v885041 (β • w043532)) - (w.A.pl ℓ).b (w851296 w.A.tow058570 Y') ((w.A.pl ℓ).v885041 (β • w043532)))]
  linarith

namespace w169977

theorem w868966 (L : w169977) (w143865 : 0 < L.n) (j : ℕ) :
    w704569 (L.w705506 j) fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω,
      fun i : Fin L.N => (L.w007812 i ω, L.w065886 i ω)) := by
  intro ω ω' h
  have hX : ∀ k (hk : k < L.n), L.X k ω = L.X k ω' := fun k hk =>
    congrFun (congrArg Prod.fst h) ⟨k, hk⟩
  have w512847 : L.Z ω = L.Z ω' := congrArg (fun p => p.2.1) h
  induction j with
  | zero => simp [w705506, w136914, w512847]
  | succ j ih => simp only [w705506, w136914, hX (L.n - (j + 1)) (by omega), ih]

theorem w477863 (L : w169977) (w143865 : 0 < L.n) (x : w131897) : 0 ≤ L.w641148 0 x ∧ L.w641148 0 x < L.M 0 := by
  obtain ⟨m, hm⟩ : ∃ m, L.n = m + 1 := ⟨L.n - 1, by omega⟩
  have hM : L.M (L.n - (m + 1)) = L.M 0 := by rw [show L.n - (m + 1) = 0 by omega]
  have e : L.w641148 0 x = ((((w136914 (L.X (L.n - (m + 1))) x + (L.s : ℤ) * L.w705506 m x : ℤ) :
      ZMod (L.M (L.n - (m + 1)))).val : ℕ) : ℤ) := by
    show L.w705506 (L.n - 0) x = _
    rw [show L.n - 0 = m + 1 by omega]
    rfl
  refine ⟨by rw [e]; exact Nat.cast_nonneg _, ?_⟩
  rw [e, ← hM]
  exact_mod_cast ZMod.val_lt _

theorem w037608 (L : w169977) (w143865 : 0 < L.n) (x : w131897) :
    ((w398963 (L.M 0) (L.w641148 0) x).val : ℤ) = L.w641148 0 x := by
  obtain ⟨h0, h1⟩ := L.w477863 w143865 x
  unfold w398963
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt h0 (by exact_mod_cast h1)

end w169977

namespace w169977

theorem w014695 (w : w178017) (sc : w816080) (g : w566519) {Lp : ℕ} (t : v298554 g Lp) (L : w169977)
    {G₀ e₀ ε₀ : ℝ} (w611616 : ∀ r k, w.w223076 sc.ω (L.w990750 k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀)
    (w473444 : ∀ r k, w.w223076 sc.ω (L.M k) sc.n (t.trunc r).w321324 G₀ G₀ e₀ sc.τ ε₀) {n' : ℕ} (hn : L.n ≤ n')
    (hk : n' ≤ 2 * L.b * L.n + L.b₀) (w143865 : 0 < L.n) (gc : ℕ → w328301)
    (w459300 : ℕ → w131897 → ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - L.n)))
    (w776505 : ∀ j < L.N, v780494 (fun ω => w205776 (gc j) (fun ω => L.w641148 0 ω / (L.q₀ : ℤ) ^ L.n) ω ≠ w136914 (w459300 j) ω) ≤
      ((L.n : ℝ) + 2) / L.u)
    (w653709 : ∀ j < L.N, Loc (w459300 j))
    {w399668 w317754 κ : ℝ} (hκ : 0 ≤ κ)
    (w619423 : dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w148614 w (fun r => (t.trunc r).w321324) w473444))
      ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) ≤ w399668)
    (hshift : ∀ j < L.N,
      dist ((w.A.pl L.q₀).v885041 (g.β.toNNReal • (gc j • L.w612997 w (fun r => (t.trunc r).w321324) w611616)))
        ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) ≤ w317754)
    (hpos : ∀ k, 0 < k → k < L.n → -κ ≤ w530770 (w851296 w.A.tow058570 fun ω =>
      (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((w473444 (L.n - k) k).Y (w398963 (L.M k) (L.w641148 k))))
    (hT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T)
    (hu : ((L.n : ℝ) + 2) / L.u ≤ 1 / 2) :
    ∀ j < L.N,
      g.β * w530770 (w851296 w.A.tow058570 fun ω =>
          (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
          ((w473444 L.n 0).Y (w398963 (L.M 0) (L.w641148 0))) -
        (g.β * (L.n * κ) + √sc.T * (w399668 + w317754) +
          2 * w176568 (((L.n : ℝ) + 2) / L.u) sc.T * g.β * w225675 (L.w612997 w (fun r => (t.trunc r).w321324) w611616)) ≤
      (w.A.pl L.q₀).b (w851296 w.A.tow058570 fun ω =>
          (((w459300 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w.A.pl L.q₀).v885041 (g.β.toNNReal • L.w612997 w (fun r => (t.trunc r).w321324) w611616)) := by
  intro j hj
  have hβ : ((g.β.toNNReal : ℝ≥0) : ℝ) = g.β := Real.coe_toNNReal _ g.w751549.le
  have w190203 : 2 ≤ (L.q₀ : ℕ) := L.q₀.2.two_le
  have hloc : Loc (L.w641148 0) := Loc.w966344 L.w405995.1 (L.w868966 w143865 (L.n - 0))
  have hV : Loc (fun ω => (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    hloc.comp (fun z : ℤ => ((((z : ZMod (L.M 0))).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hY : Loc (fun ω => (((w459300 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) :=
    (w653709 j hj).comp (fun y => (((y.val / (L.q₀ : ℕ) ^ (n' - L.n)) : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
  have hτ : v780494 (fun ω => w205776 (gc j) (fun ω => (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) :
      ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ω ≠
      (((w459300 j ω).val / (L.q₀ : ℕ) ^ (n' - L.n) : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      ((L.n : ℝ) + 2) / L.u := by
    refine le_trans (v724198.w344807 ?_) (w776505 j hj)
    intro ω w713276 heq
    apply w713276
    simp only [w205776, Function.comp, w136914] at heq ⊢
    have ha := L.w037608 w143865 ((gc j).1.symm ω)
    rw [← ha] at heq
    have h1 : (w398963 (L.M 0) (L.w641148 0) ((gc j).1.symm ω)).val / (L.q₀ : ℕ) ^ L.n = (w459300 j ω).val := by
      exact_mod_cast heq
    congr 1
    rw [← Nat.add_sub_cancel' hn, pow_add, ← Nat.div_div_eq_div_mul, h1, Nat.add_sub_cancel' hn]
  have w852349 : Real.log 2 + Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤
      sc.T := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    rw [Real.log_pow] at hT
    have hlq : Real.log 2 ≤ Real.log ((L.q₀ : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast w190203)
    have w881253 : 0 ≤ Real.log ((L.q₀ : ℕ) : ℝ) := le_trans (Real.log_nonneg (by norm_num)) hlq
    have he : ((2 * L.b * L.n + L.b₀ - n' : ℕ) : ℝ) + 1 ≤ ((2 * L.b * L.n + L.b₀ : ℕ) : ℝ) := by
      have : 2 * L.b * L.n + L.b₀ - n' + 1 ≤ 2 * L.b * L.n + L.b₀ := by omega
      exact_mod_cast this
    nlinarith
  have w513829 : ((g.β.toNNReal : ℝ≥0) : ℝ) * w530770 (w851296 w.A.tow058570 fun ω =>
      (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      ((w473444 L.n 0).Y (w398963 (L.M 0) (L.w641148 0))) - g.β * (L.n * κ) ≤
      w530770 (w851296 w.A.tow058570 fun ω =>
      (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (g.β.toNNReal • L.w148614 w (fun r => (t.trunc r).w321324) w473444) := by
    rw [w903466.w659468, hβ]
    have hsum := w667358 (w851296 w.A.tow058570 fun ω =>
      (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (Finset.range L.n) (fun k => (w473444 (L.n - k) k).Y (w398963 (L.M k) (L.w641148 k)))
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 w143865)] at hsum
    have hc := Finset.card_nsmul_le_sum ((Finset.range L.n).erase 0)
      (fun k => w530770 (w851296 w.A.tow058570 fun ω =>
        (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w473444 (L.n - k) k).Y (w398963 (L.M k) (L.w641148 k)))) (-κ) (fun k hk => by
        obtain ⟨w532320, w999132⟩ := Finset.mem_erase.1 hk
        exact hpos k (Nat.pos_of_ne_zero w532320) (Finset.mem_range.1 w999132))
    have hcard : (((Finset.range L.n).erase 0).card : ℝ) ≤ L.n := by
      exact_mod_cast (Finset.card_erase_le).trans (Finset.card_range _).le
    rw [nsmul_eq_mul] at hc
    have w220781 : -((L.n : ℝ) * κ) ≤ ((Finset.range L.n).erase 0).card * -κ := by nlinarith
    have w137697 : w530770 (w851296 w.A.tow058570 fun ω =>
        (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        ((w473444 L.n 0).Y (w398963 (L.M 0) (L.w641148 0))) - L.n * κ ≤
        w530770 (w851296 w.A.tow058570 fun ω =>
        (((w398963 (L.M 0) (L.w641148 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
        (L.w148614 w (fun r => (t.trunc r).w321324) w473444) := by
      have := hsum
      simp only [Nat.sub_zero] at this
      exact le_trans (by linarith) this
    have := mul_le_mul_of_nonneg_left w137697 g.w751549.le
    linarith
  have key := w884961 w L.q₀ hV hY (gc j) (L.w148614 w (fun r => (t.trunc r).w321324) w473444)
    (L.w612997 w (fun r => (t.trunc r).w321324) w611616) ((w473444 L.n 0).Y (w398963 (L.M 0) (L.w641148 0))) g.β.toNNReal hτ hu
    w852349 w513829 w619423 (hshift j hj)
  rw [hβ] at key
  linarith

end w169977
end w883580
