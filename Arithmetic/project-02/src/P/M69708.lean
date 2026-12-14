import P.M92710
import P.M42324

noncomputable section

namespace w439130.w618655.w111760

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420 w549010 w893729.w135607.v193216
open scoped Classical

abbrev w036615 (r M : ℕ) : Type := Fin r × Fin M ⊕ Fin r × Fin M

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {r M : ℕ}

def Dual (X : Frame k K) (Q : Fin M → w877358 k K) (w : ℕ) (σ : Fin r → Fin M) (A : w036615 r M → k) (f : Fin r → K) :
    Prop := v359387 X w f ∧ (∀ t : Fin r × Fin r, A (.inl (t.1, σ t.2)) = (if t.1 = t.2 then 1 else 0 : ℕ)) ∧
  (∀ t, A (.inl t) = (Q t.2).val (f t.1)) ∧ ∀ t, A (.inr t) = (Q t.2).val (X.D (f t.1))

variable {X : Frame k K} {Q : Fin M → w877358 k K} {w : ℕ} {σ : Fin r → Fin M} {A A' : w036615 r M → k} {f f' : Fin r → K}

theorem Dual.v791575 (h : Dual X Q w σ A f) : (w479701 Q f).submatrix id σ = 1 := by
  ext i j
  refine (h.2.2.1 (i, σ j)).symm.trans ((h.2.1 (i, j)).trans ?_)
  simp [Matrix.one_apply]

variable [w030724 k K] {s L : ℕ} {b : Fin s → k} (hb : v782116 X b) (hw : 0 < w) (hL : w514595 X s w L)
  (hQ : Set.range Q = w623496 X b L)
include hb hw hL hQ

theorem Dual.v633342 (w613781 : v819083) (h : Dual X Q w σ A f) (h' : Dual X Q w σ A' f') : A = A' := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h.1.2 ▸ v359387.v509008 h'.1 i)
  have e := ((w613781 k K X s b hb L w M Q r f hw hL hQ (v359387.v509008 h.1)).2.1 r (.of g)).1
  simp only [Matrix.of_apply, hg] at e
  have e1 : Matrix.of g = 1 := by
    rw [← h'.v791575, e, Matrix.submatrix_mul _ _ id id σ Function.bijective_id, h.v791575]
    simp
  obtain rfl : f = f' := funext fun i => by
    have this (j : Fin r) : g i j = if i = j then 1 else 0 := (congrFun (congrFun e1 i) j).trans Matrix.one_apply
    simp [← hg i, this]
  funext t
  rcases t with t | t
  exacts [(h.2.2.1 t).trans (h'.2.2.1 t).symm, (h.2.2.2 t).trans (h'.2.2.2 t).symm]

theorem w326537 (no : v999155.v645707) (h : v359387 X w f) : ∃ (σ : Fin r → Fin M) (A : w036615 r M → k) (f : Fin r → K),
    Dual X Q w σ A f := by
  obtain ⟨σ, f, h1, h2⟩ := (no k K X s b hb L w M Q r f hw hL hQ (v359387.v509008 h) h).1
  refine ⟨σ, Sum.elim (fun t => (Q t.2).val (f t.1)) fun t => (Q t.2).val (X.D (f t.1)), f, h1, fun t => ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine (congrFun (congrFun h2 t.1) t.2).trans ?_
  simp [Matrix.one_apply]

omit hb hL hQ in
theorem Dual.lift (sp : v234420.v602443) {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] [w030724 k' K']
    {φ : k →+* k'} {j : K →+* K'} {X' : Frame k' K'} {pl : w877358 k K → w877358 k' K'} (hx : X'.x = j X.x)
    (hl : w977758 (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) fun _ => j)
    (hσ : w238469 (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) (fun _ => j) fun _ => pl)
    (hg : 2 ≤ w236986 k K) (h : Dual X Q w σ A f) :
    Dual X' (fun i => pl (Q i)) w σ (fun t => φ (A t)) fun i => j (f i) := by
  have val (P) (u : K) : (pl P).val (j u) = φ (P.val u) := (hσ.val P u).exists.choose_spec
  have w107538 (u : K) : X'.D (j u) = j (X.D u) := by
    have : X'.D (j u) = j (X.D u) * X'.D (j X.x) :=
      (sp.deriv _ _ _ _ _ _ _ _ hl X (fun _ => X'.D) u).exists.choose_spec
    rwa [← hx, X'.hD, mul_one] at this
  exact ⟨((sp.w382262 _ _ _ _ _ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => hx) hσ w).2 hg hw r f
    h.1).exists.choose_spec,
      fun t => by simp only [h.2.1 t, map_natCast], fun t => by simp only [h.2.2.1 t, val],
      fun t => by simp only [h.2.2.2 t, w107538, val]⟩

end

theorem w017244 (w851052 : w013036) (wl : w243578) {Γ : w289150} {C X s b} {r M : Γ.P → ℕ} (w : ℕ) {A Q}
    (σ : ∀ π, Fin (r π) → Fin (M π)) (h : w544233 Γ C X s b) (hr : w733139 r) (hM : w733139 M)
    (hA : w431947 Γ (fun π => w036615 (r π) (M π)) A) (hQ : w960550 Γ C (fun π => Fin (M π)) Q) :
    v282432 Γ fun π x => ∃ f, Dual (X π x) (Q π x) w (σ π) (A π x) f := by
  obtain ⟨g, tg, hg⟩ := w851052.fn.w252323 h.cur
  obtain ⟨e, w654577, he⟩ := h.x.1
  refine w851052.fn.ex (W := fun π => Fin (r π)) (R := fun π x f => Dual (X π x) (Q π x) w (σ π) (A π x) f)
    (fun π => w * (2 * g π + 2 * e π)) h.cur (by fun_prop) (fun π x f hf => ⟨f, fun i => ?_, hf⟩) fun Γ' ρ f hf => ?_
  · refine ((w851052.form ℂ _).form _ w _ (v359387.v509008 hf.1 i)).trans ?_
    have := hg π x
    have := he π x
    gcongr
  have p := pull h ρ
  have fr := w133511.fin (hr.comp ρ.w050328)
  have w524152 := w133511.fin (hM.comp ρ.w050328)
  refine w851052.defs.and (wl.basis p (.const w) (hr.comp ρ.w050328) hf) (w851052.defs.and
    (w851052.defs.w342952 (fr.v227210 fr) fun Γ'' υ t => w851052.w780666.eq ((hA.pull ρ).v601682 υ fun π => .inl ((t π).1, σ _ (t π).2))
      (w851052.w780666.nat ((w733139.const 1).v558824 fun π => by split_ifs <;> simp)))
    (w851052.defs.and (w650036 w851052 p.cur fr w524152 (v121055 (hA.pull ρ) fun _ t => .inl t) (hQ.pull ρ) hf)
      (w650036 w851052 (f := fun π x i => (X _ (ρ.pt x)).D (f π x i)) p.cur fr w524152 (v121055 (hA.pull ρ) fun _ t => .inr t)
        (hQ.pull ρ) (w765830.intro fun Γ'' υ i => w851052.fn.w107538 (p.cur.pull υ) (p.x.pull υ) (hf.v601682 υ i)))))

structure w478944 where
  (g n N s M : ℕ)
  ε : ℝ
  σ₁ : Fin g → Fin M
  σ₂ : Fin (dim g 2) → Fin M
  σ₃ : Fin (dim g 7) → Fin M
  σ₄ : Fin (dim g 17) → Fin M

instance : v074912 w478944 := ⟨fun π => π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹⟩

theorem w528960 (π : w478944) : sz π = π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹ := rfl

theorem w050328 {P : Type} [v074912 P] {ρ : P → w478944} (h : w733139 ρ) : (w733139 fun π => (ρ π).g) ∧ (w733139 fun π => (ρ π).n) ∧
    (w733139 fun π => (ρ π).N) ∧ (w733139 fun π => (ρ π).s) ∧ (w733139 fun π => (ρ π).M) ∧ w733139 fun π => (ρ π).ε⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.w614719 fun π => by simp only [w528960, w214079]; omega

abbrev v973332 (π : w478944) : Type := (Box π.n ⊕ Fin π.s) ⊕ Fin π.M ⊕ (w036615 π.g π.M ⊕ w036615 (dim π.g 2) π.M) ⊕
  w036615 (dim π.g 7) π.M ⊕ w036615 (dim π.g 17) π.M

def v114596 (π : w478944) : w189047 (v973332 π) π.g π.s π.M := ⟨fun i => .inl (.inr i), fun j => .inr (.inl j),
  .of fun i j => .inr (.inr (.inl (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inl (.inr (.inl (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inr (.inl (.inr (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inr (.inl (i, j)))))⟩

section
variable (π : w478944) {k K : Type} [Field k] [Field K] [Algebra k K] (y : v973332 π → k) (X : Frame k K)

def v024065 (Q : Fin π.M → w877358 k K) : Prop :=
  w405182 X (fun i => y (.inl (.inr i))) (33 * π.N ^ 2) (fun j => y (.inr (.inl j))) Q ∧
    (∃ f, Dual X Q 1 π.σ₁ (fun t => y (.inr (.inr (.inl (.inl t))))) f) ∧
    (∃ f, Dual X Q 2 π.σ₂ (fun t => y (.inr (.inr (.inl (.inr t))))) f) ∧
    (∃ f, Dual X Q 7 π.σ₃ (fun t => y (.inr (.inr (.inr (.inl t))))) f) ∧
    ∃ f, Dual X Q 17 π.σ₄ (fun t => y (.inr (.inr (.inr (.inr t))))) f

variable {π y X}

theorem w253013 {s N : ℕ} (h : v957260 X + s ≤ N) : w514595 X s 32 (33 * N ^ 2) :=
  le_trans (w576804 h 32).1 (by nlinarith [Nat.le_mul_self N])

theorem v024065.w609940 {z e Q} (hf : v414455 π.g 2 2 π.N π.N z X (fun i => y (.inl (.inr i))) e) (h : v024065 π y X Q) :
    ∃ D : w885523 k K π.g π.s π.M, D.w619450 (33 * π.N ^ 2) ∧ (v114596 π).map y = D.w939384 ∧ D.X = X := by
  obtain ⟨h0, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, ⟨f₃, h₃⟩, f₄, h₄⟩ := h
  refine ⟨⟨X, _, Q, f₁, f₂, f₃, f₄⟩, ⟨hf.low.1, hf.w236986, hf.branch, h0.1, w253013 hf.card, h₁.1, h₂.1, h₃.1, h₄.1⟩, ?_, rfl⟩
  simp only [v114596, w189047.map, w885523.w939384, w189047.mk.injEq, true_and]
  exact ⟨funext h0.2, Matrix.ext fun i j => h₁.2.2.1 (i, j), Matrix.ext fun i j => h₂.2.2.1 (i, j),
    Matrix.ext fun i j => h₃.2.2.1 (i, j), Matrix.ext fun i j => h₃.2.2.2 (i, j), Matrix.ext fun i j => h₄.2.2.1 (i, j)⟩

end

def w855058 (π : w478944) (y : v973332 π → ℂ) (C : w523303) : Prop := ∃ X e,
  v414455 π.g 2 2 π.N π.N C.z X (fun i => y (.inl (.inr i))) e ∧ ∃ Q, v024065 π y X Q

theorem w241640 (w851052 : w013036) (wl : w243578) (Γ : w289150) (ρ : Γ.P → w478944) (y : ∀ π, Γ.X π → v973332 (ρ π) → ℂ) (C)
    (h : w733139 ρ) (hy : w431947 Γ (fun π => v973332 (ρ π)) y) (hC : w628217 Γ C) :
    v282432 Γ fun π x => w855058 (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, hN, hs, hM, -⟩ := w050328 h
  refine wl.w862677 (n₀ := fun _ => 2) (n₁ := fun _ => 2) (R := fun π x X _ => ∃ Q, v024065 (ρ π) (y π x) X Q) hC hs
    (v121055 hy fun _ i => .inl (.inr i)) hg (.const 2) (.const 2) hN fun Γ' τ X e hX he _ => ?_
  have p : w544233 Γ' (τ.v539520 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.w050328, v121055 (hy.pull τ) fun _ i => .inl (.inr i)⟩
  refine w851052.pl.ex p.cur (.fin (hM.comp τ.w050328)) fun Γ'' υ Q hQ => ?_
  have t := τ.w050328.comp υ.w050328
  have hy' := (hy.pull τ).pull υ
  have p' := pull p υ
  have d (w : ℕ) := (w733139.const (2 * w - 1)).mul (w733139.v121055 (g := fun _ => 1) (hg.comp t))
  exact w851052.defs.and (w620132 w851052 wl p' ((w733139.const 33).mul ((hN.comp t).pow (.const 2))) (hM.comp t)
    (v121055 hy' fun _ j => .inr (.inl j)) hQ) <| w851052.defs.and
    (w017244 w851052 wl 1 _ p' (hg.comp t) (hM.comp t) (v121055 hy' fun _ t => .inr (.inr (.inl (.inl t)))) hQ) <| w851052.defs.and
    (w017244 w851052 wl 2 _ p' (d 2) (hM.comp t) (v121055 hy' fun _ t => .inr (.inr (.inl (.inr t)))) hQ) <| w851052.defs.and
    (w017244 w851052 wl 7 _ p' (d 7) (hM.comp t) (v121055 hy' fun _ t => .inr (.inr (.inr (.inl t)))) hQ)
    (w017244 w851052 wl 17 _ p' (d 17) (hM.comp t) (v121055 hy' fun _ t => .inr (.inr (.inr (.inr t)))) hQ)

theorem w642992 (w613781 : v819083) (w344810 : v722125) (π : w478944) (C : w523303) : v820467 .inl fun y => w855058 π y C := fun c => by
  have one (X : Frame ℂ C.K) (Q) : {y | (∃ e, v414455 π.g 2 2 π.N π.N C.z X (fun i => c (.inr i)) e) ∧ v024065 π y X Q ∧
      y ∘ .inl = c}.Subsingleton := by
    rintro y ⟨⟨e, hf⟩, ⟨h0, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, _, h₄⟩, rfl⟩ y' ⟨-, ⟨w918091, ⟨_, h₁'⟩, ⟨_, h₂'⟩, ⟨_, h₃'⟩, _, w565975⟩, hc⟩
    have w379032 := w253013 hf.card
    funext v
    rcases v with t | t | (t | t) | t | t
    exacts [(congrFun hc t).symm, (h0.2 t).trans (w918091.2 t).symm,
      congrFun (h₁.v633342 hf.branch (by omega) (w379032.mono (by omega)) h0.1 w613781 h₁') t,
      congrFun (h₂.v633342 hf.branch (by omega) (w379032.mono (by omega)) h0.1 w613781 h₂') t,
      congrFun (h₃.v633342 hf.branch (by omega) (w379032.mono (by omega)) h0.1 w613781 h₃') t,
      congrFun (h₄.v633342 hf.branch (by omega) (w379032.mono (by omega)) h0.1 w613781 w565975) t]
  refine ((w344810 ℂ C.K C.z π.g 2 2 π.N π.s).1.biUnion fun X _ =>
    (v280154 (w623496 X (fun i => c (.inr i)) (33 * π.N ^ 2)) π.M).biUnion fun Q _ => (one X Q).countable).mono ?_
  rintro y ⟨⟨X, e, h1, Q, h2⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  exact Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion (x := Q) h2.1.1 ⟨⟨e, h1⟩, h2, rfl⟩)

end w439130.w618655.w111760
