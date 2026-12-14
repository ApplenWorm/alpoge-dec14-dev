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

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open v287062
namespace w342987
variable (σ : w342987 K p)
def w161214 (G : v287062 σ.S.src.a) : Prop := ∃ (γ : w354910 (p := p)) (C : ℝ≥0), σ.v753664 G γ ∧ Le G (C • σ.X)
theorem w652106 : σ.w161214 σ.X :=
  ⟨.const 1, 1, by simpa only [v287062.v660773] using σ.w807959 1, by rw [v287062.v660773]; exact Le.v419109 _⟩
theorem w161214.push {σ : w342987 K p} {G} (h : σ.w161214 G) {T} (E : Ext σ.S T) : (σ.push E).w161214 (G.w386463 E.i) :=
  let ⟨γ, C, w994966, le⟩ := h
  ⟨γ, C, w994966.push E, w946453 E.i C σ.X ▸ le.w386463 E.i⟩
theorem w161214.v757872 {σ : w342987 K p} {G} (h : σ.w161214 G) : σ.v757872.w161214 G.v757872 :=
  let ⟨γ, C, w994966, le⟩ := h
  ⟨γ, C, w994966.v757872, w539265 C σ.X ▸ le.v757872⟩
omit [IsAlgClosed K] in
private theorem w161214.v670676 {σ : w342987 K p} {G} (h : σ.w161214 G) : v874542 σ.X G :=
  let ⟨_, _, w994966, _⟩ := h
  w994966.compat
private theorem w740502 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (Φ : v996760 (l • σ.X.w386463 E.i) 0), Φ.w767388 E.i ∧
      T.d.w392085 Φ.w283160 = (σ.push E).B.w499190 (w354910.const l).w359030 (w354910.const l).w929785 0 ∧
      ∀ G, σ.w161214 G → Φ.w743117 (G.w386463 E.i) 0 := by
  obtain ⟨T, E, Φ, good, w499190⟩ := σ.w576366 hl
  refine ⟨T, E, ?_⟩
  rw [← w946453]
  exact ⟨Φ, good, w499190, fun G ⟨_, _, w994966, le⟩ => σ.w091022 hl w994966 le E.i Φ good⟩
theorem w921526 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (u : T.src.M.F),
      T.d.w392085 u = (σ.push E).B.w499190 (w354910.const l).w929785 (w354910.const l).w359030 0 ∧
      (∀ g, T.src.a.w392085 (w121142 p w383107 g) u = u) ∧ (σ.X.w386463 E.i).w628572 0 u ∧
      (∀ G, σ.w161214 G → (G.w386463 E.i).w628572 1 u) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, w864331 p 2 v = 0 → w736061 p ψ → ψ v ≠ 0 → w560912.w911999 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ w530770 (w560912.v777704 (E.i.hom.app Unit A)) u := by
  obtain ⟨T, E, Φ, good, w499190, w403448⟩ := σ.v757872.w740502 (l := l) (by rwa [w882689.w623727])
  have f_eq : ∀ (G : v287062 σ.S.src.a) i, (G.v757872.w386463 E.i).f i = (G.w386463 E.v496864.i).h i :=
    fun G i => congrArg E.i.w392085 (G.w150260 i)
  have h_eq : ∀ (G : v287062 σ.S.src.a) i, (G.v757872.w386463 E.i).h i = (G.w386463 E.v496864.i).f i :=
    fun G i => congrArg E.i.w392085 (G.w810725 i)
  refine ⟨T.v163401 (v918804 p), E.v496864, Φ.w283160, ?_, fun g => ?_, ?_, fun G hG => ?_, fun A hA => ?_⟩
  · refine w499190.trans ((w661912 _ _).trans ?_)
    simp only [w882689.w499190, w882689.w448779, w882689.w816955]
    exact congrArg₂ _ (congrArg E.i'.w392085 (w810725 _ 0)) (congrArg E.i'.w392085 (w150260 _ 0))
  · exact (congrArg (T.src.a.w392085 · Φ.w283160) (w735135 w383107 g)).trans (Φ.w799355 _)
  · have o := w830403.w646004 (σ.X.v757872.w386463 E.i) 0
    have h := o.w867545 (v996760.w743117.w006794 Φ (w403448 _ σ.w652106.v757872)).1
      (o.w426290 (o.w426290 o.w190929 l) (((p : ℝ≥0) + 1) / 2))
    rw [w628572, ← f_eq, ← h_eq]
    exact h.symm
  · have hc : v874542 (l • σ.X.v757872.w386463 E.i) (G.v757872.w386463 E.i) := by
      simpa only [v287062.v660773] using ((w592739 E.i).2 hG.v757872.v670676).smul l 1
    rw [w628572, ← f_eq, ← h_eq]
    exact (Φ.w856752 hc (w403448 _ hG.v757872 2 le_rfl) 0).2.symm
  · have h := w163986.w221906 Φ good (z := w560912.v777704 A) ?_ fun v w573381 h₂ => ?_
    · rwa [w024512.w392085, w778365] at h
    · rw [v287062.h, w093968, w659468, w779975, w024512.w392085, w024512.w392085, w314965, ← v287062.h, w810725,
        (w163986.w038896 σ.X hA (v107074 0) (by simp)).1, mul_zero]
    · rw [w532822, w659468, w980612, w024512.w392085, w024512.w392085, w314965, w844366, (w163986.w038896 σ.X hA w573381 h₂).2,
        mul_zero]
theorem w214202 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (Q : w960669 T.src.a),
      (∀ v ≠ 0, T.d.w392085 (Q.F v) = ((σ.push E).B.w740982 (w354910.const l).v365686).F v) ∧
      (p ^ 2 + 1) * w225675 (Q.F (e p 0)) ^ 2 ≤ w980156 (fun s => Q.F (w924615 s)) ^ 2 ∧
      (∀ G, σ.w161214 G → Q.w743117 (G.w386463 E.i)) ∧
      ∀ A : σ.S.src.M.Sub Unit,
        (∀ v ψ, w864331 p 1 v = 0 → w736061 p ψ → ψ v ≠ 0 → w560912.w911999 (σ.X.F v) (σ.X.H ψ) A) →
        0 ≤ w530770 (w560912.v777704 (E.i.hom.app Unit A)) (Q.F (e p 0)) := by
  obtain ⟨T₀, ⟨sh⟩⟩ := w083346 w383107 σ.S
  obtain ⟨T₁, E₁, u, w810407, fixed, kX, w130028, pos⟩ := (σ.push sh.E).w921526 (l := l) (by rwa [w882689.w708289])
  obtain ⟨T₂, E₂, Φ, good, w283160, w403448⟩ := ((σ.push sh.E).push E₁).w740502 (l := l)
    (by rwa [w882689.w708289, w882689.w708289])
  have link : w163986.w502244 (((σ.push sh.E).push E₁).push E₂) l Φ (E₂.i.w392085 u) := by
    refine ⟨by rwa [w882689.w708289, w882689.w708289, w882689.w708289], w283160, ?_, fun g => ?_,
      (w391645 _ _).2 kX⟩
    · refine (E₂.comm u).trans ((congrArg _ w810407).trans ((w127528 _ _ _ _).trans ?_))
      simp only [w882689.w499190, w882689.w448779]
      rfl
    · exact (E₂.i.w861383 _ u).symm.trans (congrArg _ (fixed g))
  obtain ⟨T, E₃, Q, line, star, hG, hz⟩ := link.w214202
  refine ⟨T, (sh.E'.trans ((E₁.trans E₂).v163401 _)).trans E₃, Q, fun v w573381 => ?_, star, fun G w208398 => ?_,
    fun A hA => ?_⟩
  · rw [line v w573381]
    simp only [w882689.w448779]
    exact congrArg (fun x => E₃.i'.w392085 (E₂.i'.w392085 (E₁.i'.w392085 x))) ((sh.w130443 _).F w573381).symm
  · have w214092 := (w208398.push sh.E).push E₁
    have h := hG _ (w214092.push E₂).v670676 (w403448 _ w214092) ((w391645 _ _).2 (w130028 _ (w208398.push sh.E)))
    let j (x : T₀.src.M.F) : T.src.M.F := E₃.i.w392085 (E₂.i.w392085 (E₁.i.w392085 x))
    have move (z) : w560912.w746031 (j ((G.w386463 sh.E'.i).f 0)) (j ((G.w386463 sh.E'.i).h 0)) z =
        w560912.w746031 (j (((G.w386463 sh.E.i).v163401 w383107).f 0)) (j (((G.w386463 sh.E.i).v163401 w383107).h 0)) z := by
      rw [(sh.v048702 G).1, (sh.v048702 G).2]
    exact ⟨(move _).mpr h.1, (move _).mpr h.2⟩
  · have hA₀ := sh.w625158 σ.X 1 A hA
    set A₀ := sh.E'.i.hom.app Unit A
    have zero := fun v w573381 h₂ => w163986.w038896 (σ.X.w386463 sh.E.i) hA₀ (v := v) w573381 h₂
    have hF : ∀ v ≠ 0, w864331 p 2 v = 0 → w530770 (E₂.i.w392085 (E₁.i.w392085 (w560912.v777704 A₀)))
        ((l • ((σ.X.w386463 sh.E.i).w386463 E₁.i).w386463 E₂.i).F v) = 0 := fun v w573381 h₂ => by
      rw [w532822, w659468, w980612, w980612]
      simp only [w024512.w392085, w314965]
      rw [(zero v w573381 h₂).1, mul_zero]
    have hH : w530770 (E₂.i.w392085 (E₁.i.w392085 (w560912.v777704 A₀))) ((l • ((σ.X.w386463 sh.E.i).w386463 E₁.i).w386463 E₂.i).h 0) = 0 := by
      rw [v287062.h, w093968, w659468, w779975, w779975]
      simp only [w024512.w392085, w314965]
      rw [← w836425, (zero _ (v107074 0) (by simp)).2, mul_zero]
    have h := hz _ (hF _ (v107074 0) (by simp)) hH (w163986.w429186 Φ good hH hF zero_ne_one) (w163986.w221906 Φ good hH hF)
      ((pos A₀ hA₀).trans_eq ((w314965 _ _ _ _).trans (congrArg (w530770 · u) (w778365 _ _ A₀))).symm)
    simp only [w024512.w392085, w778365] at h
    exact h
theorem w163249 {l : ℝ≥0} (hl : w030636 p σ.B.m l) :
    ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T) (P : v287062 T.src.a), (σ.push E).v753664 P (w354910.const l).v365686 ∧
      w970258 (l • σ.X.w386463 E.i) P ∧ ∀ G, σ.w161214 G → v874542 (G.w386463 E.i) P := by
  set c : w354910 (p := p) := (w354910.const l).v365686
  obtain ⟨T₁, E₁, R, w497762, -, w151894, -⟩ := σ.v757872.w214202 (l := l) (by rwa [w882689.w623727])
  obtain ⟨T, E₂, Q, w068251, star, w507066, pos⟩ := (σ.push E₁.v496864).w214202 (l := l) (by rwa [w882689.w708289])
  obtain ⟨Q', hQ'⟩ := w163986.w329430 R E₂.i.v496864
  set τ := σ.push (E₁.v496864.trans E₂)
  have w740982 : τ.B.w740982 c = ((σ.B.w740982 c).w386463 E₁.v496864.i').w386463 E₂.i' := (w163986.w801483 σ _).w740982 c
  have w066769 : T.d.w392085 (Q.F (e p 0)) = (τ.B.w740982 c).f 0 := by
    rw [w068251 _ (v107074 0), w740982]
    simp only [w882689.w448779]
    rfl
  have w328201 : ∀ i, T.d.w392085 (Q'.F (e p i)) = (τ.B.w740982 c).h i := fun i => by
    refine (congrArg _ (hQ' _)).trans ((E₂.comm _).trans ((congrArg _ (w497762 _ (v107074 i))).trans ?_))
    simp only [w740982, w882689.w448779, w882689.w816955]
    exact congrArg (fun x => E₂.i'.w392085 (E₁.i'.w392085 x)) (w150260 _ i)
  have w356395 : ∀ G, σ.w161214 G → ∀ i ≤ 1, (G.w386463 E₁.v496864.i).w628572 0 (R.F (e p i)) := fun G hG i hi => by
    have h := w151894 _ hG.v757872
    rw [w960669.w743117, w628572, w628572, f, v287062.h, w980612, w779975, ← f, ← v287062.h, w150260, w810725] at h
    interval_cases i
    exacts [h.1.symm, h.2.symm]
  have w224517 : w560912.w880964 (Q.F (e p 0)) (Q'.F (e p 0)) :=
    w350751 T.d.tow976979 (x := Q.F _) (y := Q'.F _)
      ((congrArg₂ w560912.w880964 w066769 (w328201 0)).mpr (τ.B.w740982 c).w224517)
  have w775305 : w530770 (Q.F (e p 0)) (Q'.F (e p 1)) = 0 := by
    refine le_antisymm ((w501434 T.d.tow976979 _ _).trans_eq ?_) ?_
    · exact (congrArg₂ w530770 w066769 (w328201 1)).trans (τ.B.w740982 c).w748445
    · rw [w044525, hQ']
      exact w163986.w069798 Q.mean fun t => pos ((R.F (e p 1)).step t) fun v ψ w573381 hψ h =>
        w163986.w642828 _ (w163986.w538923 R) (w356395 _ σ.w652106 1 le_rfl) w573381 hψ h t
  obtain ⟨P, hF, hH⟩ := w514763 Q Q' w224517 w775305
  have hh : ∀ i, P.h i = Q'.F (e p i) := fun i => by rw [v287062.h, hH _ (w689043 i), w601462]
  have compat : ∀ G, σ.w161214 G → v874542 (G.w386463 (E₁.v496864.trans E₂).i) P := fun G hG => by
    refine (w994068 (fun i => hF _) hh (w507066 _ (hG.push E₁.v496864)) ?_).symm
    rw [w960669.w743117, w628572, w628572, w150260, w810725, hQ', hQ']
    exact ⟨((w391645 _ _).2 (w356395 G hG 0 zero_le_one)).symm, ((w391645 _ _).2 (w356395 G hG 1 le_rfl)).symm⟩
  have w994966 : τ.v753664 P c := ⟨compat _ σ.w652106, by rw [← w066769, f, hF], by rw [← w328201, hh]⟩
  refine ⟨T, E₁.v496864.trans E₂, P, w994966, w163986.w700077 (τ.w807959 l) w994966 ?_ ?_ (τ.B.w645476 T.tgt.one _), compat⟩
  · simpa only [v287062.v660773] using w994966.compat.smul l 1
  · refine w449697 T.src.one ?_
    simpa only [v384309, w725965, f, hF, w980156] using star
omit [IsAlgClosed K] in
private theorem w161214.over {σ τ : w342987 K p} {E : Ext σ.S τ.S} (o : w163986.Over σ τ E) {G} (h : σ.w161214 G) :
    τ.w161214 (G.w386463 E.i) :=
  let ⟨γ, C, w994966, le⟩ := h
  ⟨γ, C, o.w994966 w994966, o.X ▸ w946453 E.i C σ.X ▸ le.w386463 E.i⟩
private theorem w297307 (l : ℕ → ℝ≥0) (hl : ∀ n, w030636 p σ.B.m (l n)) :
    ∃ (s : ℕ → w342987 K p) (E : ∀ n, Ext (s n).S (s (n + 1)).S) (P : ∀ n, v287062 (s (n + 1)).S.src.a),
      s 0 = σ ∧ ∀ n, w163986.Over (s n) (s (n + 1)) (E n) ∧ (s (n + 1)).v753664 (P n) (w354910.const (l n)).v365686 ∧
        w970258 (l n • (s (n + 1)).X) (P n) ∧ ∀ G, (s n).w161214 G → v874542 (G.w386463 (E n).i) (P n) := by
  choose T E P hP using fun (n : ℕ) (τ : {τ : w342987 K p // τ.B.m = σ.B.m}) => τ.1.w163249 (τ.2 ▸ hl n)
  let s : ℕ → {τ : w342987 K p // τ.B.m = σ.B.m} :=
    Nat.rec ⟨σ, rfl⟩ fun n τ => ⟨τ.1.push (E n τ), (τ.1.B.w708289 τ.1.S.tgt.one _).trans τ.2⟩
  exact ⟨fun n => (s n).1, fun n => E n (s n), fun n => P n (s n), rfl, fun n => ⟨w163986.w801483 _ _, hP n (s n)⟩⟩
private theorem w354414 (l : ℕ → ℝ≥0) (hl : ∀ n, w030636 p σ.B.m (l n)) :
    ∃ (Ω : w342987 K p) (E : Ext σ.S Ω.S) (P : ℕ → v287062 Ω.S.src.a), w163986.Over σ Ω E ∧
      (∀ n, Ω.v753664 (P n) (w354910.const (l n)).v365686 ∧ w970258 (l n • Ω.X) (P n)) ∧ ∀ m n, v874542 (P m) (P n) := by
  obtain ⟨s, E, P, rfl, h⟩ := σ.w297307 l hl
  obtain ⟨Ω, L, lim, comm⟩ := w163986.w650244 s E fun n => (h n).1
  have w208398 : ∀ m n, m + 1 ≤ n → ∃ G, (s n).w161214 G ∧ G.w386463 (L n).i = (P m).w386463 (L (m + 1)).i := fun m n hn => by
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨P m, ⟨_, p * l m, (h m).2.1,
        v287062.v464683 p (l m) (s (m + 1)).X ▸ ((h m).2.2.1.le (s (m + 1)).S.src.one).2⟩, rfl⟩
    | succ n _ ih =>
      obtain ⟨G, hG, e⟩ := ih
      exact ⟨_, hG.over (h n).1, (comm n G).trans e⟩
  have w734052 : ∀ m n, m < n → v874542 ((P m).w386463 (L (m + 1)).i) ((P n).w386463 (L (n + 1)).i) := fun m n hn => by
    obtain ⟨G, hG, e⟩ := w208398 m n hn
    rw [← e, ← comm]
    exact (w592739 _).2 ((h n).2.2.2 G hG)
  refine ⟨Ω, L 0, fun n => (P n).w386463 (L (n + 1)).i, lim 0, fun n => ⟨(lim _).w994966 (h n).2.1, ?_⟩, fun m n => ?_⟩
  · rw [(lim (n + 1)).X, ← w946453]
    exact (h n).2.2.1.w619630 (s (n + 1)).S.src.one (w029802 _ _) (w029802 _ _)
  · rcases lt_trichotomy m n with hn | rfl | hn
    exacts [w734052 m n hn, w863753 _, (w734052 n m hn).symm]
theorem w635851 : ∃ (T : w456370 K (w921064 p)) (E : Ext σ.S T), Nonempty (w203222 (σ.X.w386463 E.i)) := by
  have := σ.B.fin
  obtain ⟨l, dense, hl⟩ := w163986.w999856 (p := p) σ.B.m
  obtain ⟨Ω, E, P, lim, h, compat⟩ := σ.w354414 l hl
  have idx : ∀ t ∈ Set.range l, l (Function.invFun l t) = t := fun t ht => Function.invFun_eq ht
  refine ⟨Ω.S, E, lim.X ▸ ⟨⟨Set.range l, dense, fun t => P (Function.invFun l t), fun t ht => ?_,
    fun t _ => (h _).1.compat, fun _ _ _ _ => compat _ _, fun t ht t' ht' h₀ h₁ h₂ => ?_⟩⟩⟩
  · simpa only [idx t ht] using (h (Function.invFun l t)).2
  ·
    refine (w163986.w700077 (h _).1 (h _).1 (compat _ _) (h _).2.w368210 ?_).le Ω.S.src.one
    rw [idx t ht, idx t' ht']
    exact Ω.B.w349148 Ω.S.tgt.one h₀ h₁ h₂
end w342987

end w357961.w080701
