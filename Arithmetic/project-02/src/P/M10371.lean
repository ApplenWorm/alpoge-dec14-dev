import P.M66608

noncomputable section

namespace w439130.w618655.w459385

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420
open scoped Classical

variable {Γ Γ' : w289150} {C : ∀ π, Γ.X π → w523303} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem pull (P : w618655.w544233 Γ C X s b) (ρ : Hom Γ' Γ) : w618655.w544233 Γ' (ρ.v539520 C) (fun _ x => X _ (ρ.pt x))
    (fun π => s (ρ.par π)) fun _ x => b _ (ρ.pt x) :=
  ⟨P.cur.pull ρ, P.x.pull ρ, P.card.comp ρ.w050328, P.w715738.pull ρ⟩

theorem w656194 {P : Type} [v074912 P] {n : P → ℕ} (h : w733139 n) (j : ∀ π, Fin (n π + 1)) : w733139 fun π => (j π : ℕ) :=
  h.v558824 fun π => Nat.le_of_lt_succ (j π).2

theorem w203632 {P : Type} [v074912 P] {n : P → ℕ} (h : w733139 n) : w133511 fun π => Fin (n π + 1) :=
  .fin (h.add (.const 1))

theorem w765203 {P : Type} [v074912 P] {n : P → ℕ} (h : w733139 n) :
    w733139 fun π => (Finset.univ : Finset (Fin (n π))).card := by simpa using h

variable (H : w013036)
include H

theorem v452872 {n : Γ.P → ℕ} {a} (hC : w628217 Γ C) (hn : w733139 n)
    (ha : w431947 Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a) : v282432 Γ fun π x => v827334 (a π x) (C π x).z := by
  have w312980 := (w203632 hn).v227210 (w203632 hn)
  refine H.defs.and ?_ (H.fn.eq hC (H.fn.sum hC w312980 (w765830.intro fun Γ' ρ t => ?_)) (H.fn.zero hC))
  · refine v282432.congr (R := fun π x => ∃ t, a π x t ≠ 0) ?_ fun π x => Function.ne_iff
    exact H.defs.w568832 w312980 fun Γ' ρ t => H.w780666.ne (ha.v601682 ρ t) H.w780666.zero
  · have c := hC.pull ρ
    have hn' := hn.comp ρ.w050328
    exact H.fn.smul c (ha.v601682 ρ t) (H.fn.mul c (H.fn.pow c (H.fn.gen (fun _ => 0) c) (w656194 hn' fun π => (t π).1))
      (H.fn.pow c (H.fn.gen (fun _ => 1) c) (w656194 hn' fun π => (t π).2)))

theorem w599496 (P : w618655.w544233 Γ C X s b) {a} (ha : w537421 Γ a) : v282432 Γ fun π x => a π x ∈ Set.range (b π x) :=
  H.defs.w568832 (R := fun π x i => b π x i = a π x) (.fin P.card) fun _ ρ i => H.w780666.eq (P.w715738.v601682 ρ i) (ha.pull ρ)

theorem v248312 (P : w618655.w544233 Γ C X s b) : v282432 Γ fun π x => v782116 (X π x) (b π x) := by
  refine v282432.congr (R := fun π x => (∀ t : Fin (s π) × Fin (s π), b π x t.1 = b π x t.2 → t.1 = t.2) ∧ 2 ≤ s π ∧
    ∀ y : w877358 ℂ (C π x).K, (y.v494659 0 (X π x).x → ¬(X π x).K y = 0 → y.val (X π x).x ∈ Set.range (b π x)) ∧
      y.v494659 (-1) (X π x).x) ?_ fun π x => ⟨fun h => ⟨fun t e => h.inj e, h.two, fun y => ⟨h.w444202 y, h.inf y⟩⟩,
        fun h => ⟨fun i j => h.1 (i, j), h.2.1, fun y => (h.2.2 y).1, fun y => (h.2.2 y).2⟩⟩
  refine H.defs.and (H.defs.w342952 (.v227210 (.fin P.card) (.fin P.card)) fun Γ' ρ t => ?_)
    (H.defs.and (H.defs.pure _) (H.pl.w846684 P.cur fun Γ' ρ Q hQ => ?_))
  · exact H.defs.imp (H.w780666.eq (P.w715738.v601682 ρ fun π => (t π).1) (P.w715738.v601682 ρ fun π => (t π).2)) (H.defs.pure _)
  · have P' := pull P ρ
    exact H.defs.and (H.defs.imp (H.pl.ge P'.cur (.const 0) hQ P'.x) (H.defs.imp
      (H.defs.not (H.pl.w420304 P'.cur P'.x hQ)) (w599496 H P' (H.pl.val P'.cur hQ P'.x))))
      (H.pl.ge P'.cur (.const (-1)) hQ P'.x)

theorem w985502 {N : Γ.P → ℕ} (P : w618655.w544233 Γ C X s b) (hN : w733139 N) :
    v282432 Γ fun π x => w850173 (N π) (X π x) (b π x) := by
  unfold w850173
  refine H.defs.w342952 (.fin P.card) fun Γ' ρ i => ?_
  have P' := pull P ρ
  have hb := P.w715738.v601682 ρ i
  refine H.defs.or (H.defs.w605090 (hN.comp ρ.w050328) fun Γ'' ρ' n hn => H.w780666.eq (hb.pull ρ') (H.w780666.nat hn))
    (H.pl.w194671 P'.cur fun Γ'' ρ' Q hQ => ?_)
  have P'' := pull P' ρ'
  exact H.defs.and (H.pl.ge P''.cur (.const 0) hQ P''.x) (H.defs.and (H.defs.not (H.pl.w420304 P''.cur P''.x hQ))
    (H.w780666.eq (H.pl.val P''.cur hQ P''.x) (hb.pull ρ')))

theorem w410009 {L M : Γ.P → ℕ} {Q} (P : w618655.w544233 Γ C X s b) (hL : w733139 L) (hM : w733139 M)
    (hQ : w960550 Γ C (fun π => Fin (M π)) Q) : v282432 Γ fun π x => Set.range (Q π x) = w623496 (X π x) (b π x) (L π) := by
  refine v282432.congr (R := fun π x => ∀ y : w877358 ℂ (C π x).K, (∃ j, Q π x j = y) ↔ y.v494659 0 (X π x).x ∧
    ¬y.val (X π x).x ∈ Set.range (b π x) ∧ ∃ t : Fin (s π) × Fin (s π) × Fin (L π + 1),
      y.val (X π x).x = b π x t.1 + (t.2.2 : ℕ) * (b π x t.2.1 - b π x t.1)) ?_ fun π x => ?_
  · refine H.pl.w846684 P.cur fun Γ' ρ y hy => ?_
    have P' := pull P ρ
    have w573381 := H.pl.val P'.cur hy P'.x
    have hL' := hL.comp ρ.w050328
    refine H.defs.iff (H.defs.w568832 (.fin (hM.comp ρ.w050328)) fun Γ'' ρ' j => ?_) (H.defs.and
      (H.pl.ge P'.cur (.const 0) hy P'.x) (H.defs.and (H.defs.not (w599496 H P' w573381))
        (H.defs.w568832 (.v227210 (.fin P'.card) (.v227210 (.fin P'.card) (w203632 hL'))) fun Γ'' ρ' t => ?_)))
    · exact H.pl.eq (P'.cur.pull ρ') ((hQ.pull ρ).v601682 ρ' j) (hy.pull ρ')
    · have h1 := P'.w715738.v601682 ρ' fun π => (t π).1
      exact H.w780666.eq (w573381.pull ρ') (H.w780666.add h1 (H.w780666.mul (H.w780666.nat (w656194 (hL'.comp ρ'.w050328)
        fun π => (t π).2.2)) (H.w780666.sub (P'.w715738.v601682 ρ' fun π => (t π).2.1) h1)))
  · rw [Set.ext_iff]
    refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    exact ⟨fun ⟨i, j, l, h, e⟩ => ⟨(i, j, ⟨l, Nat.lt_succ_of_le h⟩), e⟩,
      fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩

theorem w253013 {w L : Γ.P → ℕ} (P : w618655.w544233 Γ C X s b) (hL : w733139 L) :
    v282432 Γ fun π x => w514595 (X π x) (s π) (w π) (L π) := by
  refine v282432.congr (R := fun π x => ∃ d ≤ L π, w668302 ℂ (X π x).x ≤ d ∧ s π * w π * d + s π + d ≤ L π) ?_
    fun π x => by rw [w947243, w445574 H.w668302]
  exact H.defs.w605090 hL fun Γ' ρ d hd => H.defs.and (H.pl.w487509 (P.cur.pull ρ) hd (P.x.pull ρ)) (H.defs.pure _)

theorem v469795 {w r : Γ.P → ℕ} {f} (P : w618655.w544233 Γ C X s b) (hw : w733139 w) (hr : w733139 r)
    (hf : w765830 Γ C (fun π => Fin (r π)) f) : v282432 Γ fun π x => v359387 (X π x) (w π) (f π x) :=
  H.defs.and (H.fn.indep P.cur (.fin hr) hf) (H.pl.w382262 P.cur P.x hw (.fin hr) hf)

theorem w894612 (P : w618655.w544233 Γ C X s b) {c} (hc : w537421 Γ c) {ψ : ∀ π x, w877358 ℂ (C π x).K → ℂ}
    (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) Q, w507035 Γ' (ρ.v539520 C) Q → w537421 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    w537421 Γ fun π x => w473002 (X π x) (c π x) (ψ π x) :=
  H.pl.w473002 P.cur (H.fn.sub P.cur P.x (H.fn.const P.cur hc)) (fun _ _ => sub_ne_zero.2 (w711479 _ _)) h

theorem w633186 (P : w618655.w544233 Γ C X s b) {l m n : Γ.P → ℕ} (hl : w733139 l) (hm : w733139 m) (hn : w733139 n) {φ}
    (hφ : w490344 Γ C φ) : w537421 Γ fun π x => w664351 (X π x) (C π x).z (l π, m π, n π) (φ π x) := by
  refine w894612 H P (H.w780666.nat hl) (ψ := fun π x y => y.val (φ π x) * y.val ((C π x).z 0) ^ m π *
    y.val ((C π x).z 1) ^ n π) fun Γ' ρ Q hQ => ?_
  have c := P.cur.pull ρ
  exact H.w780666.mul (H.w780666.mul (H.pl.val c hQ (hφ.pull ρ)) (H.w780666.pow (H.pl.val c hQ (H.fn.gen (fun _ => 0) c))
    (hm.comp ρ.w050328))) (H.w780666.pow (H.pl.val c hQ (H.fn.gen (fun _ => 1) c)) (hn.comp ρ.w050328))

theorem w552807 (w573381 : Val.v602443) {u φ} (P : w618655.w544233 Γ C X s b) (hu : w431947 Γ (fun π => Fin (s π)) u)
    (hφ : w490344 Γ C φ) (h : ∀ π x, v782116 (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) :
    w537421 Γ fun π x => v908891 (X π x) (b π x) (u π x) (φ π x) := by
  refine H.w780666.graph fun Γ₁ ρ₁ a ha => v282432.congr ?_ fun π x => v044950 w573381 (h _ _).1 (h _ _).2 _ _
  refine H.defs.w922488 fun Γ₂ ρ₂ r hr => ?_
  have P₂ := pull (pull P ρ₁) ρ₂
  have w188269 := (hu.pull ρ₁).pull ρ₂
  have φ₂ := (hφ.pull ρ₁).pull ρ₂
  refine H.defs.and (H.defs.w846684 fun w753440 w803245 c hc => ?_) (H.w780666.eq (ha.pull ρ₂)
    (H.w780666.sum (w765203 P₂.card) fun w753440 w803245 i _ => H.w780666.mul (w188269.v601682 w803245 i) (hr.v601682 w803245 i)))
  have P₃ := pull P₂ w803245
  refine H.defs.imp (H.defs.not (w599496 H P₃ hc)) (H.w780666.eq (w894612 H P₃ hc fun w244285 w650859 Q hQ => ?_)
    (H.w780666.sum (w765203 P₃.card) fun w244285 w650859 i _ => ?_))
  · exact H.pl.val (P₃.cur.pull w650859) hQ ((φ₂.pull w803245).pull w650859)
  · exact H.w780666.div ((hr.pull w803245).v601682 w650859 i) (H.w780666.sub (hc.pull w650859) (P₃.w715738.v601682 w650859 i))

theorem w277042 {r n' a : Γ.P → ℕ} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) (hs : w733139 s) (hr : w733139 r) (hn : w733139 n') (ha : w733139 a)
    (hp : ∀ π j, w467944 (p π j) ≤ a π) (hb : w431947 Γ (fun π => Fin (s π)) b)
    (hu : w431947 Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) :
    v282432 Γ fun π x => w673959 (p π) (b π x) (u π x) := by
  have d : w431947 Γ (fun π => Fin (n' π) × Fin (s π)) fun π x j =>
      MvPolynomial.aeval (b π x) (MvPolynomial.pderiv j.2 (p π j.1)) := w431947.intro fun Γ' ρ j =>
    H.w780666.aeval _ (((ha.add (ha.mul ha)).comp ρ.w050328).v558824 fun π => w731493 _ _ (hp _ _)) (hb.pull ρ)
  unfold w673959
  refine H.defs.and (H.defs.pure _) (H.defs.and (H.w780666.indep (.fin hr) (.fin hs) hu) (H.defs.and
    (H.w780666.indep (.fin hn) (.fin hs) d) (H.defs.w342952 (.fin hn) fun Γ₁ ρ₁ j => ?_)))
  refine H.defs.and (H.w780666.eq (H.w780666.aeval _ ((ha.comp ρ₁.w050328).v558824 fun π => hp _ _) (hb.pull ρ₁)) H.w780666.zero)
    (H.defs.w342952 (.fin (hr.comp ρ₁.w050328)) fun Γ₂ ρ₂ l => ?_)
  refine H.w780666.eq (H.w780666.sum (w765203 ((hs.comp ρ₁.w050328).comp ρ₂.w050328)) fun w753440 w803245 i _ => ?_) H.w780666.zero
  exact H.w780666.mul (((hu.pull ρ₁).pull ρ₂).v601682 w803245 fun π => (l _, i π))
    (((d.pull ρ₁).pull ρ₂).v601682 w803245 fun π => (j _, i π))

end w439130.w618655.w459385
