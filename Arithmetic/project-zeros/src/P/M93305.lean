module

public import P.M77164
public import P.M02777
import P.M23618
import P.M85987
import P.M04885
import P.M43612
import P.M45347

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062
namespace w342987
variable (σ : w342987 K p)
def w161214 (G : v287062 σ.S.src.a) : Prop :=
  ∃ (γ : w354910 (p := p)) (C : ℝ≥0), σ.v753664 G γ ∧ Le G (C • σ.X)
theorem w652106 : σ.w161214 σ.X := by
  have h := σ.w807959 1
  rw [v287062.v660773] at h
  exact ⟨_, 1, h, by rw [v287062.v660773]; exact Le.v419109 _⟩
theorem w161214.push {σ : w342987 K p} {G} (h : σ.w161214 G) {T} (E : Ext σ.S T) :
    (σ.push E).w161214 (G.w386463 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.push E, w946453 E.i C σ.X ▸ hC.w386463 E.i⟩
theorem w161214.v757872 {σ : w342987 K p} {G} (h : σ.w161214 G) : σ.v757872.w161214 G.v757872 := by
  obtain ⟨γ, C, hG, hC⟩ := h
  exact ⟨γ, C, hG.v757872, w539265 C σ.X ▸ hC.v757872⟩
omit [IsAlgClosed K] in
private theorem w161214.v670676 {σ : w342987 K p} {G} (h : σ.w161214 G) : v874542 σ.X G := by
  let ⟨_, _, hG, _⟩ := h
  exact hG.compat
private theorem w740502 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (Φ : v996760 (l • σ.X.w386463 E.i) 0), Φ.w767388 E.i ∧
      T.d.w392085 Φ.w283160 = (σ.push E).B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0 ∧
      ∀ G, σ.w161214 G → Φ.w743117 (G.w386463 E.i) 0 := by
  obtain ⟨T, E, Φ, good, w499190⟩ := σ.w576366 hl
  have w403448 : ∀ G, σ.w161214 G → Φ.w743117 (G.w386463 E.i) 0 := fun G ⟨_, _, hG, hC⟩ =>
    σ.w091022 hl hG hC E.i Φ good
  refine ⟨T, E, ?_⟩
  revert Φ
  rw [w946453]
  exact fun Φ good w499190 w403448 => ⟨Φ, good, w499190, w403448⟩
private theorem w072574 {O O' : v011500 K (w921064 p)} (i : w024512 O.a O'.a) (x y : O.M.F) :
    w530770 (i.w392085 x) (i.w392085 y) = w530770 x y :=
  w314965 _ _ x y
private theorem w466727 {O O' : v011500 K (w921064 p)} (G : v287062 O.a)
    (i : w024512 (O.a.comp (v918804 p)) O'.a) (j : ℕ) {z : O'.M.F} (h : (G.v757872.w386463 i).w628572 j z) :
    (G.w386463 i.v496864).w628572 j z :=
  ((congrArg₂ (w560912.w746031 · · z) (congrArg i.w392085 (w150260 G j))
    (congrArg i.w392085 (w810725 G j))).mp h).symm
theorem w921526 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.w392085 u = (σ.push E).B.w499190 (w354910.const l).w929785 (w354910.const l).w359030 0 ∧
      (∀ g, T.src.a.w392085 (w121142 p w383107 g) u = u) ∧ (σ.X.w386463 E.i).w628572 0 u ∧
      (∀ G, σ.w161214 G → (G.w386463 E.i).w628572 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, w864331 p 2 v = 0 → w736061 p ψ → ψ v ≠ 0 → w560912.w911999 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ w530770 (w560912.v777704 (E.i.hom.app Unit A)) u := by
  have hl' : w030636 p σ.v757872.B.m l := by simpa using hl
  obtain ⟨T, E, Φ, good, w499190⟩ := σ.v757872.w576366 hl'
  have key : ∀ G, σ.w161214 G → (G.v757872.w386463 E.i).w628572 0 Φ.w283160 ∧ (G.v757872.w386463 E.i).w628572 1 Φ.w283160 :=
    fun G hG => by
      obtain ⟨γ, C, hG, hC⟩ := hG.v757872
      have hc : v874542 ((l • σ.v757872.X).w386463 E.i) (G.v757872.w386463 E.i) :=
        (w592739 E.i).2 (by simpa only [v287062.v660773] using hG.compat.smul l 1)
      have hk := σ.v757872.w091022 hl' hG hC E.i Φ good
      exact ⟨(w830403.w646004 _ 0).w867545 (v996760.w743117.w006794 Φ hk).1
        ((w830403.w646004 _ 0).w426290 hc.2.1 _), (Φ.w856752 hc (hk 2 le_rfl) 0).2⟩
  refine ⟨T.v163401 (v918804 p), E.v496864, Φ.w283160, ?_, fun g => ?_,
    w466727 σ.X E.i 0 (key _ σ.w652106).1,
    fun G hG => w466727 G E.i 1 (key G hG).2, fun A hA => ?_⟩
  · refine w499190.trans ?_
    simp only [w882689.w499190, w882689.w448779, w882689.w816955]
    rw [w661912]
    exact congrArg₂ (· ⊞₂ ·) (congrArg E.i'.w392085 (w810725 _ 0)) (congrArg E.i'.w392085 (w150260 _ 0))
  · change T.src.a.w392085 (v918804 p (w121142 p w383107 g)) Φ.w283160 = Φ.w283160
    rw [w735135]
    exact Φ.w799355 _
  · have h := w163986.w221906 Φ good (z := w560912.v777704 A) (by
      show w530770 _ (E.i.w392085 (l • σ.X.v757872.h 0)) = 0
      rw [w072574, w659468, w810725]
      exact mul_eq_zero_of_right _ (w163986.w038896 σ.X hA (v107074 0) (by simp)).1)
      fun v w573381 h₂ => by
        show w530770 _ (E.i.w392085 (l • σ.X.v757872.F v)) = 0
        rw [w072574, w659468]
        exact mul_eq_zero_of_right _ (w163986.w038896 σ.X hA w573381 h₂).2
    rwa [w024512.w392085, w778365] at h
private theorem w204635 {M : w322504.{0} K} {a : w696799 (w921064 p) M} {Q : w960669 a} {G G' : v287062 a}
    (h : Q.w743117 G) (e : G'.Eqv G) : Q.w743117 G' := by
  obtain ⟨e₁, e₂⟩ := e
  show w560912.w746031 (G'.f 0) (G'.h 0) _ ∧ w560912.w746031 (G'.f 0) (G'.h 0) _
  rw [e₁, e₂]
  exact h
theorem w214202 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (Q : w960669 T.src.a),
      (∀ v ≠ 0, T.d.w392085 (Q.F v) = ((σ.push E).B.w740982 (w354910.const l).v365686).F v) ∧
      (p ^ 2 + 1) * w225675 (Q.F (e p 0)) ^ 2 ≤ w980156 (fun s => Q.F (w924615 s)) ^ 2 ∧
      (∀ G, σ.w161214 G → Q.w743117 (G.w386463 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, w864331 p 1 v = 0 → w736061 p ψ → ψ v ≠ 0 → w560912.w911999 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ w530770 (w560912.v777704 (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨w681938⟩⟩ := w083346 w383107 σ.S
  obtain ⟨T₁, E₁, u, hbq, hfix, hku, w029414, hpu⟩ := (σ.push w681938.E).w921526 (by simpa using hl)
  obtain ⟨T₂, E₂, Φ, good, hbl, w777015⟩ := ((σ.push w681938.E).push E₁).w740502 (by simpa using hl)
  have link : w163986.w502244 (((σ.push w681938.E).push E₁).push E₂) l Φ (E₂.i.w392085 u) :=
    { w260769 := by simpa using hl
      w283160 := hbl
      w810407 := by
        refine (E₂.comm u).trans ?_
        rw [hbq]
        simp only [w882689.w499190, w882689.w448779]
        exact w127528 _ _ _ _
      fixed := fun g => by rw [← w024512.w861383, hfix]
      w403448 := (w391645 _ _).2 hku }
  obtain ⟨T, E, Q, hF, w048101, hK, hpos⟩ := link.w214202
  refine ⟨T, w681938.E'.trans ((E₁.v163401 (w121142 p w383107)).trans ((E₂.v163401 (w121142 p w383107)).trans E)), Q,
    fun v w573381 => ?_, w048101, fun G hG => ?_, fun A hA => ?_⟩
  · rw [hF v w573381]
    simp only [w882689.w448779]
    exact congrArg (fun x => E.i'.w392085 (E₂.i'.w392085 (E₁.i'.w392085 x))) ((w681938.w130443 _).F w573381).symm
  · have hG₁ := (hG.push w681938.E).push E₁
    exact w204635 (hK _ ((w592739 E₂.i).2 hG₁.v670676) (w777015 _ hG₁)
      ((w391645 _ _).2 (w029414 _ (hG.push w681938.E))))
      ⟨congrArg (fun x => E.i.w392085 (E₂.i.w392085 (E₁.i.w392085 x))) (w681938.v048702 G).1,
        congrArg (fun x => E.i.w392085 (E₂.i.w392085 (E₁.i.w392085 x))) (w681938.v048702 G).2⟩
  · have hA₀ := w681938.w625158 σ.X 1 A hA
    have z₀ := (σ.X.w386463 w681938.E.i).w901310 (.inr (w689043 2)) hA₀ (v := e p 0)
      (ψ := w864331 p 0) (by simp) (w689043 0) (by simp)
    have h₀ : w530770 (E₂.i.w392085 (E₁.i.w392085 (w560912.v777704 (w681938.E'.i.hom.app Unit A))))
        (l • E₂.i.w392085 (E₁.i.w392085 ((σ.X.w386463 w681938.E.i).H (w864331 p 0)))) = 0 := by
      rw [w659468, w072574, w072574, z₀.2, mul_zero]
    have hz : ∀ v ≠ 0, w864331 p 2 v = 0 → w530770 (E₂.i.w392085 (E₁.i.w392085 (w560912.v777704 (w681938.E'.i.hom.app Unit A))))
        (l • E₂.i.w392085 (E₁.i.w392085 ((σ.X.w386463 w681938.E.i).F v))) = 0 := fun v w573381 h₂ => by
      rw [w659468, w072574, w072574, (w163986.w038896 _ hA₀ w573381 h₂).1, mul_zero]
    have h := hpos _ (hz _ (v107074 0) (by simp)) h₀ (w163986.w429186 Φ good h₀ hz zero_ne_one)
      (w163986.w221906 Φ good h₀ hz)
      (by rw [w072574]; simpa only [w024512.w392085, w778365] using hpu _ hA₀)
    simp only [w024512.w392085, w778365] at h
    exact h
theorem w163249 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (P : v287062 T.src.a),
      (σ.push E).v753664 P (w354910.const l).v365686 ∧
      w970258 (l • σ.X.w386463 E.i) P ∧ ∀ G, σ.w161214 G → v874542 (G.w386463 E.i) P := by
  obtain ⟨T₁, E₁, Q', hF', -, hK', -⟩ := σ.v757872.w214202 (by simpa using hl)
  obtain ⟨T₂, E₂, Q, hF, w048101, hK, hpos⟩ := (σ.push E₁.v496864).w214202 (by simpa using hl)
  obtain ⟨Q'', w293485⟩ := w163986.w329430 Q' E₂.i.v496864
  have down : ∀ v ≠ 0, T₂.d.w392085 (Q''.F v) =
      E₂.i'.w392085 (E₁.i'.w392085 ((σ.B.w740982 (w354910.const l).v365686).v757872.F v)) := fun v w573381 => by
    rw [w293485]
    refine (E₂.comm _).trans (congrArg E₂.i'.w392085 ((hF' v w573381).trans ?_))
    simp only [w882689.w448779, w882689.w816955]
    rfl
  have up : T₂.d.w392085 (Q.F (e p 0)) =
      E₂.i'.w392085 (E₁.i'.w392085 ((σ.B.w740982 (w354910.const l).v365686).F (e p 0))) := by
    rw [hF _ (v107074 0)]
    simp only [w882689.w448779]
    rfl
  have w224517 : w560912.w880964 (Q.F (e p 0)) (Q''.F (e p 0)) := by
    refine w350751 T₂.d.tow976979 ?_
    show w560912.w880964 (T₂.d.w392085 _) (T₂.d.w392085 _)
    rw [up, down _ (v107074 0)]
    have o := w830403.w646004 (σ.B.w740982 (w354910.const l).v365686) 0
    rw [← w150260] at o
    exact (w253856 _ _).2 ((w253856 E₁.i'.hom (E₁.i'.w553964 Unit)).2 o)
  have w775305 : w530770 (Q.F (e p 0)) (Q''.F (e p 1)) = 0 := by
    refine le_antisymm ((w501434 T₂.d.tow976979 _ _).trans (le_of_eq ?_)) ?_
    · show w530770 (T₂.d.w392085 _) (T₂.d.w392085 _) = 0
      rw [up, down _ (v107074 1),
        show (σ.B.w740982 (w354910.const l).v365686).v757872.F (e p 1) = _ from w150260 _ 1, w072574, w072574]
      exact (σ.B.w740982 (w354910.const l).v365686).w748445
    · rw [w044525]
      refine w163986.w069798 Q.mean fun t => ?_
      have hk := w466727 σ.X E₁.i 0 (hK' _ σ.v757872.w652106).2
      rw [w293485, w024512.w392085, w322504.w829031]
      exact hpos _ fun v ψ w573381 hψ h' =>
        w163986.w642828 _ (fun g hg => w163986.w538923 Q' g hg) hk w573381 hψ h' t
  obtain ⟨P, w887421, w550723⟩ := w514763 Q Q'' w224517 w775305
  have w627885 : ∀ i, P.h i = Q''.F (e p i) := fun i => by
    rw [v287062.h, w550723 _ (w689043 i), w601462]
  have compat : ∀ G, σ.w161214 G → v874542 (G.w386463 (E₁.v496864.trans E₂).i) P := fun G hG =>
    ((v287062.w994068 (Q' := Q'') (fun i => w887421 _) w627885 (hK _ (hG.push E₁.v496864))
      (w204635 (show Q''.w743117 ((G.v757872.w386463 E₁.i).w386463 E₂.i.v496864) by
          obtain ⟨k₀, k₁⟩ := hK' _ hG.v757872
          show _ ∧ _
          rw [w293485, w293485]
          exact ⟨(w391645 _ _).2 k₀, (w391645 _ _).2 k₁⟩)
        ⟨rfl, (w810725 ((G.w386463 E₁.v496864.i).w386463 E₂.i) 0).trans
          (congrArg (fun x => E₂.i.w392085 (E₁.i.w392085 x)) (w810725 G 0)).symm⟩)).symm.congr
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩)
  have X₀ := compat σ.X σ.w652106
  have w133764 : T₂.d.w891620 P ((σ.push (E₁.v496864.trans E₂)).B.w740982 (w354910.const l).v365686) := by
    show _ ∧ _
    rw [w882689.w448779]
    refine ⟨?_, ?_⟩
    · exact ((congrArg T₂.d.w392085 (w887421 _)).trans up).symm
    · show _ = T₂.d.w392085 (P.H (w864331 p 0))
      rw [w550723 _ (w689043 0), w601462, down _ (v107074 0)]
      exact congrArg (fun x => E₂.i'.w392085 (E₁.i'.w392085 x)) (w150260 _ 0).symm
  exact ⟨T₂, _, P, ⟨X₀, w133764⟩, w163986.w700077 ((σ.push _).w807959 l) ⟨X₀, w133764⟩
    (by simpa only [v287062.v660773] using X₀.smul l 1) (v287062.w449697 T₂.src.one (by
      show (p ^ 2 + 1) * w225675 (P.F (e p 0)) ^ 2 ≤ w980156 (fun s => P.F (w924615 s)) ^ 2
      simp only [w887421]
      exact w048101))
    ((σ.push _).B.w645476 T₂.tgt.one _), compat⟩
omit [IsAlgClosed K] in
private theorem w161214.over {σ τ : w342987 K p} {E : Ext σ.S τ.S} (o : w163986.Over σ τ E) {G}
    (h : σ.w161214 G) : τ.w161214 (G.w386463 E.i) := by
  obtain ⟨γ, C, hG, hC⟩ := h
  refine ⟨γ, C, o.w994966 hG, ?_⟩
  rw [o.X]
  exact w946453 E.i C σ.X ▸ hC.w386463 E.i
theorem w635851 :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T), Nonempty (w203222 (σ.X.w386463 E.i)) := by
  haveI := σ.B.fin
  obtain ⟨l, hd, hl⟩ := w163986.w999856 (p := p) σ.B.m
  choose T E P hP using fun (τ : w342987 K p) n (h : w030636 p τ.B.m (l n)) => τ.w163249 h
  let s : ℕ → {τ : w342987 K p // τ.B.m = σ.B.m} := fun n =>
    Nat.rec (motive := fun _ => {τ : w342987 K p // τ.B.m = σ.B.m}) ⟨σ, rfl⟩
      (fun k τ => ⟨τ.1.push (E τ.1 k (by rw [τ.2]; exact hl k)),
        (w882689.w708289 _ τ.1.S.tgt.one _).trans τ.2⟩) n
  have hs : ∀ n, w030636 p (s n).1.B.m (l n) := fun n => by rw [(s n).2]; exact hl n
  obtain ⟨Ω, L, hL, w428092⟩ := w163986.w650244 (fun n => (s n).1) (fun n => E _ n (hs n))
    fun n => w163986.w801483 _ _
  let Q : ℕ → v287062 Ω.S.src.a := fun n => (P _ n (hs n)).w386463 (L (n + 1)).i
  have key : ∀ m n, m + 1 ≤ n → ∃ Y : v287062 (s n).1.S.src.a, (s n).1.w161214 Y ∧
      Y.w386463 (L n).i = Q m := fun m n h => by
    induction n, h using Nat.le_induction with
    | base =>
      obtain ⟨hH, hI, -⟩ := hP _ m (hs m)
      exact ⟨_, ⟨_, p * l m, hH,
        by simpa only [v287062.v464683] using (hI.le (T _ _ _).src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨Y, hY, e⟩ := ih
      exact ⟨Y.w386463 (E _ n (hs n)).i, w161214.over (w163986.w801483 _ _) hY, (w428092 n Y).trans e⟩
  have all : ∀ m n, v874542 (Q m) (Q n) := by
    suffices lt : ∀ m n, m + 1 ≤ n → v874542 (Q m) (Q n) from fun m n => by
      rcases lt_trichotomy m n with h | rfl | h
      exacts [lt m n h, w863753 _, (lt n m h).symm]
    intro m n h
    obtain ⟨Y, hY, e⟩ := key m n h
    have c := (w592739 (L (n + 1)).i).2 ((hP _ n (hs n)).2.2 _ hY)
    rwa [w428092, e] at c
  have pick : ∀ t ∈ Set.range l, Ω.v753664 (Q (Function.invFun l t)) (w354910.const t).v365686 ∧
      w970258 (t • Ω.X) (Q (Function.invFun l t)) := fun t ht => by
    have e := Function.invFun_eq ht
    generalize Function.invFun l t = k at e ⊢
    subst e
    have h := (hP _ k (hs k)).2.1.w619630 (T _ _ _).src.one (w029802 (L (k + 1)).i _)
      (w029802 (L (k + 1)).i _)
    erw [w946453, ← (hL (k + 1)).X] at h
    exact ⟨(hL _).w994966 (hP _ k (hs k)).1, h⟩
  refine ⟨Ω.S, L 0, ?_⟩
  erw [← (hL 0).X]
  exact ⟨⟨Set.range l, hd, fun t => Q (Function.invFun l t), fun t ht => (pick t ht).2,
    fun t ht => (pick t ht).1.compat, fun _ _ _ _ => all _ _,
    fun t ht t' ht' h₀ h₁ h₂ => (w163986.w700077 (pick t ht).1 (pick t' ht').1 (all _ _)
      (pick t' ht').2.w368210 (Ω.B.w349148 Ω.S.tgt.one h₀ h₁ h₂)).le Ω.S.src.one⟩⟩
end w342987

end w357961.w080701
