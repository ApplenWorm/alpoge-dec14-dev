module
public import P.M68296
public import P.M50172
public import P.M29907
public import P.M52163
import P.M93406
import P.M87874

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961 w357961.w904492

variable {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace w827872

theorem w138908 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.w199037 S ≤ v036057 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (v747052.Sub.w671133 hon)) ?_
  have h := v556251.w884251 (show -E ≤ 0 by linarith) hB.1
  rwa [v556251.w033000 hB.1] at h

theorem w623470 {T : v556251} {E : ℝ} (hE : 0 ≤ E) : T.o ≤ T.w857491 (-E) T.o := by
  have w189081 : T.o ∈ T.C Unit := T.w455080 Unit w357961.w421636.w691356
  have h := v556251.w884251 (show -E ≤ 0 by linarith) w189081
  rwa [v556251.w033000 w189081] at h

theorem w617532 {T : v556251} {n : T.Sub Unit} {E : ℝ} (w929843 : n ∈ T.C Unit) (w425667 : n ≤ T.w857491 (-E) T.o) :
    T.w857491 E n ≤ T.o := by
  have w189081 : T.o ∈ T.C Unit := T.w455080 Unit w357961.w421636.w691356
  have h := (v556251.w369498 E w929843 (T.w647272 _ _ w189081)).2 w425667
  rwa [← v556251.w571527 _ _ w189081, add_neg_cancel, v556251.w033000 w189081] at h

theorem w281881 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T) (n : T.Sub Unit)
    (E : ℝ) {ι : Type} [Fintype ι] {S S' : M.Sub ι} (h : S ≤ S') : v036057 b n E S ≤ v036057 b n E S' :=
  inf_le_inf_left _ ((v556251.w369498 (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.w199037.monotone h))

theorem w320252 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} (E : ℝ) {ι : Type} [Fintype ι] (hon : T.o ≤ n) (S : M.Sub ι) :
    v036057 b T.o E S ≤ v036057 b n E S :=
  inf_le_inf_right _ (v747052.Sub.w671133 hon)

theorem w538235 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (w425667 : n ≤ T.w857491 (-E) T.o) (S : M.Sub ι) : T.w857491 E (v036057 b n E S) ≤ v036057 b T.o E S := by
  have w929843 : n ∈ T.C Unit := T.w455080 Unit hn
  rw [← w126625 b hE hn hon w425667 S hE]
  refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans inf_le_right)
  rw [v556251.w943659 _ w929843]
  exact v747052.Sub.w671133 (w617532 w929843 w425667)

theorem w365183 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (w425667 : n ≤ T.w857491 (-E) T.o) (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (v036057 b n E S) (T.w857491 t (v036057 b n E S)) = ENNReal.ofReal (t * w322504.w553964 S) := by
  rw [← w932980 b hE hn hon w425667 S ht]
  apply w924590.v518576
  rw [w126625 b hE hn hon w425667 S ht, inf_eq_right.2 (T.w181628 t ht _ (w800428 b hn S))]

theorem w226725 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (w425667 : n ≤ T.w857491 (-E) T.o) (S : M.Sub ι) : T.rel (v036057 b n E S) (v036057 b T.o E S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [w365183 b hE hn hon w425667 S hE]; exact ENNReal.ofReal_ne_top)
    (w924590.w895721 _ _ (w538235 b hE hn hon w425667 S))

theorem w460088 (u : ℤ) (N : ℕ) : ∃ s : Matrix (Fin N) (Fin (N + 1)) ℤ, s * w271316 (1 : ℤ) (-u) N = 1 := by
  refine ⟨w857795 (w630136 u 1 1) N (N + 1), ?_⟩
  have h := (w685572 u 1 1 N).2.2.1
  have hq : w165934 (w630136 u 1 1) N (N + 1) = w271316 (1 : ℤ) (-u) N := by
    have hp : w630136 u 1 1 = Polynomial.X - Polynomial.C u := by simp [w630136]
    ext r i
    rw [hp]
    simp only [w165934, w271316, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← pow_succ',
      Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hq] at h
  exact h

theorem w762686 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o)
    (G : v897839 M) (N : ℕ) (u : ℤ) :
    v036057 b n E (G.S (N + 1)) ⊓ (⊥ : T.Sub Unit).v663963 (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) =
      (v036057 b n E (G.S N)).map (w271316 (1 : ℤ) (-u) N) := by
  obtain ⟨s, hs⟩ := w460088 u N
  rw [w535348 b hE hn, G.w882422 N u, w129976 b hE hn hon w425667 _ s hs]

theorem w975043 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o)
    (G : v897839 M) (N : ℕ) (u : ℤ) :
    T.rel (v036057 b n E (G.S (N + 1))) (v036057 b T.o E (G.S (N + 1))) =
      T.rel ((v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1))) +
        T.rel (v036057 b n E (G.S N)) (v036057 b T.o E (G.S N)) := by
  obtain ⟨s, hs⟩ := w460088 u N
  rw [w865360 (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) (w320252 b E hon _),
    w762686 b hE hn hon w425667 G N u,
    w762686 b hE w357961.w421636.w691356 le_rfl (w623470 hE) G N u, w101176 _ s hs]

theorem w719998 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o)
    (G : v897839 M) (N : ℕ) (u : ℤ) :
    T.rel ((v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)))
        ((T.w857491 E (v036057 b n E (G.S (N + 1)))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1))) +
      ENNReal.ofReal (E * w322504.w553964 (G.S N)) = ENNReal.ofReal (E * w322504.w553964 (G.S (N + 1))) := by
  obtain ⟨s, hs⟩ := w460088 u N
  have hXC : v036057 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := w800428 b hn _
  have w474778 : v036057 b n E (G.S N) ∈ T.C (Fin N) := w800428 b hn _
  have h1 := w865360 (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) (T.w181628 E hE _ hXC)
  have hk : T.w857491 E (v036057 b n E (G.S (N + 1))) ⊓ (⊥ : T.Sub Unit).v663963 (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) =
      (T.w857491 E (v036057 b n E (G.S N))).map (w271316 (1 : ℤ) (-u) N) := by
    rw [← v556251.w956639 E _ w474778, ← w762686 b hE hn hon w425667 G N u]
    have e := v556251.w333525 E (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) hXC (T.bot_mem' Unit)
    rw [v556251.w831405] at e
    exact e.symm
  rw [hk, w762686 b hE hn hon w425667 G N u, w101176 _ s hs, w365183 b hE hn hon w425667 _ hE,
    w365183 b hE hn hon w425667 _ hE] at h1
  exact h1.symm

theorem w553914 {𝔽 : Type} [Field 𝔽] {M : w322504.{0} 𝔽} {T : v556251} (b : w621864 M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o)
    (G : v897839 M) (N : ℕ) (u : ℤ) :
    T.rel (v036057 b n E (G.fib u))
        ((v036057 b n E (G.S N)).map (w781849 ((u, 1) : ℤ × ℤ) N) ⊔ T.w857491 E (v036057 b n E (G.fib u))) +
      T.rel ((v036057 b n E (G.S N)).map (w781849 ((u, 1) : ℤ × ℤ) N)) (T.w857491 E n) = ENNReal.ofReal (E * G.rk) := by
  have w757845 : (v036057 b n E (G.S N)).map (w781849 ((u, 1) : ℤ × ℤ) N) ≤ v036057 b n E (G.fib u) :=
    (w738068 b hE hn _ _).trans (w281881 b n E (G.w783725 N u))
  have hXC : v036057 b n E (G.fib u) ∈ T.C Unit := w800428 b hn _
  have hpX := T.w181628 E hE _ hXC
  have e := T.rel_add (le_sup_right : T.w857491 E (v036057 b n E (G.fib u)) ≤
    (v036057 b n E (G.S N)).map (w781849 ((u, 1) : ℤ × ℤ) N) ⊔ T.w857491 E (v036057 b n E (G.fib u))) (sup_le w757845 hpX)
  rw [w365183 b hE hn hon w425667 _ hE, G.w453610, w924590.w899563] at e
  rw [e]
  congr 1
  apply w924590.v518576
  rw [← w126625 b hE hn hon w425667 _ hE, v556251.w972527, ← inf_assoc, inf_eq_left.2 w757845]

end w827872

open w827872 in
theorem w599500 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (w425667 : n ≤ T.w857491 (-E) T.o) (G : v897839 M) (N : ℕ) (u : ℤ) :
    w981319 b n E (G.S (N + 1)) - w981319 b n E (G.S N) - v918804 b T.o E G (N + 1) u E ≤
        T.w605439 (b.w199037 (G.fib u)) n ∧
      T.w605439 (b.w199037 (G.fib u)) n ≤
        w981319 b n E (G.S (N + 1)) - w981319 b n E (G.S N) + v918804 b n E G (N + 1) u E := by
  classical
  have w563586 : T.o ∈ T.L Unit := w357961.w421636.w691356
  have w521152 : T.o ≤ T.w857491 (-E) T.o := w623470 hE
  have hrk : 0 ≤ G.rk := by rw [← G.w453610 u]; unfold w322504.w553964; exact ENNReal.toReal_nonneg
  have w939143 : 0 ≤ E * G.rk := mul_nonneg hE hrk
  have w640775 : T.w605439 (b.w199037 (G.fib u)) n =
      (T.rel (v036057 b n E (G.fib u)) (v036057 b T.o E (G.fib u))).toReal := by
    have h0 := w371485 b hE w563586 le_rfl w521152 (G.fib u)
    rw [v556251.w362334 (b.pure _).1] at h0
    have hz : T.rel (v036057 b T.o E (G.fib u)) (b.w199037 (G.fib u)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0.2.symm with h | h
      · exact h
      · exact absurd h h0.1
    have hY : v036057 b T.o E (G.fib u) = b.w199037 (G.fib u) := le_antisymm (T.strict hz) (w138908 b hE le_rfl _)
    rw [(w371485 b hE hn hon w425667 (G.fib u)).2, hY]
  have hXC : v036057 b n E (G.fib u) ∈ T.C Unit := w800428 b hn _
  have w299347 : v036057 b T.o E (G.fib u) ∈ T.C Unit := w800428 b w563586 _
  have w097029 : v036057 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := w800428 b hn _
  have w986608 : (v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ∈ T.C Unit :=
    T.w944867 _ _ w097029
  have w821512 : T.w857491 E (v036057 b n E (G.fib u)) ≤ v036057 b T.o E (G.fib u) := w538235 b hE hn hon w425667 _
  have hYX : v036057 b T.o E (G.fib u) ≤ v036057 b n E (G.fib u) := w320252 b E hon _
  have w421572 : (v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ≤ v036057 b n E (G.fib u) :=
    (w738068 b hE hn _ _).trans (w281881 b n E (G.w783725 (N + 1) u))
  have w198505 : (v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ≤ v036057 b T.o E (G.fib u) :=
    (w738068 b hE w563586 _ _).trans (w281881 b T.o E (G.w783725 (N + 1) u))
  have w801691 : (v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) :=
    v747052.Sub.v146988 _ (w320252 b E hon _)
  have w631536 : (T.w857491 E (v036057 b n E (G.S (N + 1)))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) :=
    v747052.Sub.v146988 _ (w538235 b hE hn hon w425667 _)
  have w117703 : (T.w857491 E (v036057 b n E (G.S (N + 1)))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      T.w857491 E (v036057 b n E (G.fib u)) := by
    rw [← v556251.w956639 E _ w097029]
    exact (v556251.w369498 E w986608 hXC).2 w421572
  have w741300 : T.w857491 E (v036057 b T.o E (G.fib u)) ≤ T.w857491 E (v036057 b n E (G.fib u)) :=
    (v556251.w369498 E w299347 hXC).2 hYX
  have w367924 := w975043 b hE hn hon w425667 G N u
  have w392273 := w226725 b hE hn hon w425667 (G.S (N + 1))
  have w858346 := w226725 b hE hn hon w425667 (G.S N)
  rw [w367924] at w392273
  have hg := (ENNReal.add_ne_top.1 w392273).1
  have w659517 : w981319 b n E (G.S (N + 1)) - w981319 b n E (G.S N) =
      (T.rel ((v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)))
        ((v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)))).toReal := by
    unfold w981319
    rw [w367924, ENNReal.toReal_add hg w858346]
    ring
  have w931733 := w553914 b hE hn hon w425667 G (N + 1) u
  have w421781 := w553914 b hE w563586 le_rfl w521152 G (N + 1) u
  have h3 := ENNReal.add_ne_top.1 (w931733 ▸ ENNReal.ofReal_ne_top)
  have h4 := ENNReal.add_ne_top.1 (w421781 ▸ ENNReal.ofReal_ne_top)
  have w080042 := congrArg ENNReal.toReal w931733
  rw [ENNReal.toReal_add h3.1 h3.2, ENNReal.toReal_ofReal w939143] at w080042
  have w773159 := congrArg ENNReal.toReal w421781
  rw [ENNReal.toReal_add h4.1 h4.2, ENNReal.toReal_ofReal w939143] at w773159
  have w491698 : v918804 b n E G (N + 1) u E = E * G.rk -
      (T.rel ((v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1))) (T.w857491 E n)).toReal := rfl
  have w094021 : v918804 b T.o E G (N + 1) u E = E * G.rk -
      (T.rel ((v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1))) (T.w857491 E T.o)).toReal := rfl
  have w255218 : T.rel (v036057 b n E (G.fib u)) (v036057 b T.o E (G.fib u)) ≤
      T.rel (v036057 b n E (G.fib u))
          ((v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.w857491 E (v036057 b n E (G.fib u))) +
        T.rel ((v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (w924590.w668624 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((v036057 b n E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            v036057 b T.o E (G.fib u)) (v036057 b T.o E (G.fib u)) :=
          w924590.w473026 _ (sup_le_sup_left w821512 _) _
      _ = _ := w924590.w899563 _ _ _
      _ ≤ _ := w924590.w895721 _ _ w198505
  have w126696 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3.1, hg⟩) w255218
  rw [ENNReal.toReal_add h3.1 hg] at w126696
  have w590838 := T.rel_add w821512 hYX
  rw [w365183 b hE hn hon w425667 _ hE, G.w453610] at w590838
  have w911673 := ENNReal.add_ne_top.1 (w590838 ▸ ENNReal.ofReal_ne_top)
  have w884570 := congrArg ENNReal.toReal w590838
  rw [ENNReal.toReal_add w911673.1 w911673.2, ENNReal.toReal_ofReal w939143] at w884570
  have w948205 := w719998 b hE hn hon w425667 G N u
  have w754179 := ENNReal.add_ne_top.1 (w948205 ▸ ENNReal.ofReal_ne_top)
  have w460757 := congrArg ENNReal.toReal w948205
  rw [ENNReal.toReal_add w754179.1 w754179.2, ENNReal.toReal_ofReal (mul_nonneg hE (by unfold w322504.w553964; exact ENNReal.toReal_nonneg)),
    ENNReal.toReal_ofReal (mul_nonneg hE (by unfold w322504.w553964; exact ENNReal.toReal_nonneg))] at w460757
  have w493640 := T.rel_add w631536 w801691
  have w004267 := ENNReal.add_ne_top.1 (w493640 ▸ w754179.1)
  have w841389 := congrArg ENNReal.toReal w493640
  rw [ENNReal.toReal_add w004267.1 w004267.2] at w841389
  have w735868 : T.rel (v036057 b T.o E (G.fib u)) (T.w857491 E (v036057 b n E (G.fib u))) ≤
      T.rel (v036057 b T.o E (G.fib u))
          ((v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.w857491 E (v036057 b T.o E (G.fib u))) +
        T.rel ((v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((T.w857491 E (v036057 b n E (G.S (N + 1)))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (w924590.w668624 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((v036057 b T.o E (G.S (N + 1))).map (w781849 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            T.w857491 E (v036057 b n E (G.fib u))) (T.w857491 E (v036057 b n E (G.fib u))) :=
          w924590.w473026 _ (sup_le_sup_left w741300 _) _
      _ = _ := w924590.w899563 _ _ _
      _ ≤ _ := w924590.w895721 _ _ w117703
  have w597132 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4.1, w004267.2⟩) w735868
  rw [ENNReal.toReal_add h4.1 w004267.2] at w597132
  have hsucc := mul_le_mul_of_nonneg_left (G.w695860 N) hE
  rw [w640775, w659517, w491698, w094021]
  constructor <;> linarith [hsucc, w080042, w773159, w126696, w884570, w597132, w841389, w460757]

end w883580.Field.w682013
