import P.M10359
import P.M04593

noncomputable section

namespace w439130.w618655.w752228

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420
open scoped Classical

structure w683876 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (S : Γ.P → v088177) (D : ∀ π x, w194980 ℂ (C π x).K (S π)) :
    Prop where
  shape : w733139 S
  w236196 : w544233 Γ C (fun π x => (D π x).X) (fun π => (S π).s) fun π x => (D π x).b
  u : w431947 Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => (D π x).u j.1 j.2
  q : w431947 Γ (fun π => Fin (S π).g) fun π x => (D π x).q
  G : w765830 Γ C (fun π => Fin (S π).g × w710469 (S π).g (S π).n₀ (S π).n₁) fun π x j => (D π x).G j.1 j.2.1 j.2.2
  f : w765830 Γ C (fun π => Fin (dim (S π).g (S π).m)) fun π x => (D π x).f
  f₁ : w765830 Γ C (fun π => Fin (S π).g) fun π x => (D π x).f₁
  Q : w960550 Γ C (fun π => Fin (S π).M) fun π x => (D π x).Q
  Q' : w960550 Γ C (fun π => Fin (S π).M') fun π x => (D π x).Q'
  Q₁ : w960550 Γ C (fun π => Fin (S π).M₁) fun π x => (D π x).Q₁

variable {Γ Γ' : w289150} {C : ∀ π, Γ.X π → w523303} {S : Γ.P → v088177} {D : ∀ π x, w194980 ℂ (C π x).K (S π)}

theorem w771645 {X s b} (h : w544233 Γ C X s b) (ρ : Hom Γ' Γ) : w544233 Γ' (ρ.v539520 C)
    (fun π x => X (ρ.par π) (ρ.pt x)) (fun π => s (ρ.par π)) fun π x => b (ρ.par π) (ρ.pt x) :=
  ⟨h.cur.pull ρ, h.x.pull ρ, h.card.comp ρ.w050328, h.w715738.pull ρ⟩

theorem w683876.pull (h : w683876 Γ C S D) (ρ : Hom Γ' Γ) :
    w683876 Γ' (ρ.v539520 C) (fun π => S (ρ.par π)) fun π x => D (ρ.par π) (ρ.pt x) :=
  ⟨h.shape.comp ρ.w050328, w771645 h.w236196 ρ, h.u.pull ρ, h.q.pull ρ, h.G.pull ρ, h.f.pull ρ, h.f₁.pull ρ, h.Q.pull ρ,
    h.Q'.pull ρ, h.Q₁.pull ρ⟩

theorem w683876.w536605 (w851052 : w013036) (h : w683876 Γ C S D) (w : Γ.P → ℕ) (hw : ∀ π, w π ∈ v673867 (S π).n₀ (S π).n₁) :
    w431947 Γ (fun π => w932335 (S π) (w π)) fun π x t => w479701 (D π x).Q ((D π x).G t.1 (w π)) t.2.1 t.2.2 :=
  .intro fun _ ρ j => (w851052.pl.val (h.w236196.cur.pull ρ) (h.Q.v601682 ρ fun π => (j π).2.2)
    (h.G.v601682 ρ fun π => ((j π).1, ⟨⟨w _, hw _⟩, (j π).2.1⟩)) :)

theorem w110730 (w851052 : w013036) (h : w628217 Γ C) {r M : Γ.P → ℕ} {Q f} (hQ : w960550 Γ C (fun π => Fin (M π)) Q)
    (hf : w765830 Γ C (fun π => Fin (r π)) f) :
    w431947 Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => w479701 (Q π x) (f π x) t.1 t.2 :=
  .intro fun _ ρ j => (w851052.pl.val (h.pull ρ) (hQ.v601682 ρ fun π => (j π).2) (hf.v601682 ρ fun π => (j π).1) :)

theorem w133813 (w851052 : w013036) {r M : Γ.P → ℕ} (hr : w733139 r) {V : ∀ π, Γ.X π → Matrix (Fin (r π)) (Fin (M π)) ℂ}
    (h : w431947 Γ (fun π => Fin (r π) × Fin (M π)) fun π x t => V π x t.1 t.2) (σ : ∀ π, Fin (r π) → Fin (M π)) :
    v282432 Γ fun π x => (V π x).submatrix id (σ π) = 1 := by
  refine (w851052.defs.w342952 (R := fun π x (j : Fin (r π) × Fin (r π)) => V π x j.1 (σ π j.2) = if j.1 = j.2 then 1 else 0)
    ((w133511.fin hr).v227210 (.fin hr)) fun _ ρ j => w851052.w780666.eq (h.v601682 ρ fun π => ((j π).1, σ _ (j π).2))
      (w851052.w780666.ite (w851052.defs.pure fun π => (j π).1 = (j π).2) w851052.w780666.one w851052.w780666.zero)).congr fun π x => ?_
  simp only [← Matrix.ext_iff, Matrix.submatrix_apply, id, Matrix.one_apply, Prod.forall]

theorem w683876.v014755 (w851052 : w013036) (wl : w243578) (h : w683876 Γ C S D) : v282432 Γ fun π x => (D π x).w619450 := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, L, L', L₁⟩ := v975481 h.shape
  have hE := h.w536605 w851052 (fun π => 2 * (S π).n₀ + (S π).n₁ + 1) fun π => (w622321 _ _).2.2.2.2
  have w735378 : w733139 fun π => dim (S π).g (2 * (S π).n₀ + (S π).n₁ + 1) := w411035 g (by fun_prop)
  have c1 : v282432 Γ fun π x => ∀ ν, (D π x).q ν ≠ 0 :=
    w851052.defs.w342952 (.fin g) fun _ ρ j => w851052.w780666.ne (h.q.v601682 ρ j) w851052.w780666.zero
  have c2 : v282432 Γ fun π x => ∀ ν, (((D π x).v382616 ν).E.submatrix id (S π).σ).det ≠ 0 :=
    w851052.defs.w342952 (.fin g) fun _ ρ j => w851052.w780666.ne (w851052.w780666.det (w735378.comp ρ.w050328) (.intro fun _ ρ' i =>
      ((hE.pull ρ).v601682 ρ' fun π => (j _, (i π).1, (S _).σ (i π).2) :))) w851052.w780666.zero
  have w915672 : v282432 Γ fun π x => ∀ t : Fin (S π).g × v673867 (S π).n₀ (S π).n₁,
      v359387 (D π x).X t.2 ((D π x).G t.1 t.2) :=
    w851052.defs.w342952 ((w133511.fin g).v227210 (w577522 _ _)) fun _ ρ j =>
      have hw := w873998 (n₀.comp ρ.w050328) (n₁.comp ρ.w050328) fun π => (j π).2.2
      wl.basis (w771645 h.w236196 ρ) hw (w411035 (g.comp ρ.w050328) hw) (.intro fun _ ρ' i =>
        ((h.G.pull ρ).v601682 ρ' fun π => ((j _).1, ⟨(j _).2, i π⟩) :))
  have d := w851052.defs
  refine (d.and (d.pure fun π => 2 ≤ (S π).g ∧ 2 ≤ (S π).n₀ ∧ 2 ≤ (S π).n₁ ∧ 2 ≤ (S π).m) <|
    d.and (w851052.pl.w236986 h.w236196.cur g) <| d.and (wl.branch h.w236196) <|
    d.and (d.and (wl.w623496 h.w236196 L M h.Q) <| d.and (wl.w623496 h.w236196 L' M' h.Q') (wl.w623496 h.w236196 L₁ M₁ h.Q₁)) <|
    d.and (d.and (wl.w253013 (w := fun π => 2 * (S π).n₀ + (S π).n₁ + 1) h.w236196 L) <|
      d.and (wl.w253013 (w := fun π => (S π).m) h.w236196 L') (wl.w253013 (w := fun _ => 1) h.w236196 L₁)) <|
    d.and (d.and c1 <| d.and c2 w915672) <|
    d.and (d.and (wl.basis h.w236196 m (w411035 g m) h.f) (wl.basis h.w236196 (.const 1) g h.f₁)) <|
    d.and (w133813 w851052 (w411035 g m) (w110730 w851052 h.w236196.cur h.Q' h.f) fun π => (S π).σ')
      (w133813 w851052 g (w110730 w851052 h.w236196.cur h.Q₁ h.f₁) fun π => (S π).σ₁)).congr fun π x => ?_
  exact ⟨fun o => ⟨o.low, o.w236986, o.branch, o.w623496, o.w253013, ⟨fun ν => (o.cell ν).1, fun ν => (o.cell ν).2.1,
    fun t => (o.cell t.1).2.2 _ t.2.2⟩, o.basis, o.unit⟩, fun ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ =>
    ⟨h1, h2, h3, h4, h5, fun ν => ⟨w911673.1 ν, w911673.2.1 ν, fun w hw => w911673.2.2 (ν, ⟨w, hw⟩)⟩, h7, w376869⟩⟩

theorem w683876.v724479 (w851052 : w013036) (wl : w243578) (h : w683876 Γ C S D) (ok : ∀ π x, (D π x).w619450) :
    w431947 Γ (fun π => v167553 (S π)) fun π x => v724479 (D π x).v952775 := by
  have w (π) := w622321 (S π).n₀ (S π).n₁
  have hB : w431947 Γ (fun π => w932335 (S π) (S π).n₀) fun π x t => ((D π x).v382616 t.1).B' t.2.1 t.2.2 :=
    .intro fun _ ρ j => (w851052.pl.val (h.w236196.cur.pull ρ) (h.Q.v601682 ρ fun π => (j π).2.2) (w851052.fn.w107538
      (X := fun π x => (D (ρ.par π) (ρ.pt x)).X) (h.w236196.cur.pull ρ) (h.w236196.x.pull ρ)
      (h.G.v601682 ρ fun π => ((j π).1, ⟨⟨_, (w _).2.1⟩, (j π).2.1⟩))) :)
  have hp : w431947 Γ (fun π => Fin (S π).g × Fin (S π).r × Fin (dim (S π).g 2)) fun π x t =>
      ((D π x).v382616 t.1).p t.2.1 t.2.2 :=
    .intro fun _ ρ j => (wl.pair (u := fun π x => (D (ρ.par π) (ρ.pt x)).u (j π).2.1) (w771645 h.w236196 ρ)
      (.intro fun _ ρ' i => ((h.u.pull ρ).v601682 ρ' fun π => ((j _).2.1, i π) :))
      (h.G.v601682 ρ fun π => ((j π).1, ⟨⟨_, (w _).1⟩, (j π).2.2⟩))
      fun π x => ⟨(ok _ _).branch, v359387.v509008 (((ok _ _).cell _).2.2 2 (w _).1) _⟩ :)
  have hx {M : Γ.P → ℕ} {Q} (hQ : w960550 Γ C (fun π => Fin (M π)) Q) :
      w431947 Γ (fun π => Fin (M π)) fun π x j => (Q π x j).val (D π x).X.x :=
    .intro fun _ ρ j => (w851052.pl.val (h.w236196.cur.pull ρ) (hQ.v601682 ρ j) (h.w236196.x.pull ρ) :)
  have t := w851052.w780666
  exact (t.elim (t.elim h.q <| t.elim (h.w536605 w851052 _ fun π => (w π).1) <| t.elim (h.w536605 w851052 _ fun π => (w π).2.1) <|
    t.elim hB <| t.elim (h.w536605 w851052 _ fun π => (w π).2.2.1) <| t.elim (h.w536605 w851052 _ fun π => (w π).2.2.2.1) <|
    t.elim (h.w536605 w851052 _ fun π => (w π).2.2.2.2) hp) <| t.elim h.w236196.w715738 <| t.elim h.u <| t.elim (hx h.Q) <|
    t.elim (hx h.Q') <| t.elim (hx h.Q₁) <| t.elim (w110730 w851052 h.w236196.cur h.Q' h.f)
      (w110730 w851052 h.w236196.cur h.Q₁ h.f₁) :)

theorem w683876.both (w851052 : w013036) (wl : w243578) (h : w683876 Γ C S D) {t} (ht : w431947 Γ (fun π => v167553 (S π)) t) :
    v282432 Γ fun π x => (D π x).w619450 ∧ t π x = w752228.v724479 (D π x).v952775 :=
  w851052.defs.w007362 (h.v014755 w851052 wl) fun _ ρ ok => (w851052.defs.w342952 (w936073 (h.pull ρ).shape)
    (R := fun π x i => t (ρ.par π) (ρ.pt x) i = w752228.v724479 (D (ρ.par π) (ρ.pt x)).v952775 i) fun _ ρ' j =>
      w851052.w780666.eq ((ht.pull ρ).v601682 ρ' j) (((h.pull ρ).v724479 w851052 wl ok).v601682 ρ' j)).congr fun _ _ => funext_iff

variable {n : Γ.P → ℕ} {c : ∀ π, Γ.X π → v810589 (S π) (n π) → ℂ} {t : ∀ π, Γ.X π → v167553 (S π) → ℂ}
  {X : ∀ π x, Frame ℂ (C π x).K} {e : ∀ π x w, Fin (dim (S π).g w) → (C π x).K}

theorem w754206 (hc : w431947 Γ (fun π => v810589 (S π) (n π)) c) :
    w431947 Γ (fun π => Fin (S π).s) fun π x => w715738 (c π x) :=
  .intro fun _ ρ j => (hc.v601682 ρ fun π => .inr (.inl (j π)) :)

theorem w211785 (hc : w431947 Γ (fun π => v810589 (S π) (n π)) c) :
    w431947 Γ (fun π => Fin (S π).r × Fin (S π).s) fun π x j => w088792 (c π x) j.1 j.2 :=
  .intro fun _ ρ j => (hc.v601682 ρ fun π => .inr (.inr (.inl (j π))) :)

theorem w681491 (w851052 : w013036) (hC : w628217 Γ C) (hS : w733139 S) (hc : w431947 Γ (fun π => v810589 (S π) (n π)) c)
    (hX : w490344 Γ C fun π x => (X π x).x)
    (he : w765830 Γ C (fun π => w710469 (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) {f Q}
    (hf : w765830 Γ C (fun π => Fin (dim (S π).g (S π).m) ⊕ Fin (S π).g) f)
    (hQ : w960550 Γ C (fun π => Fin (S π).M ⊕ Fin (S π).M' ⊕ Fin (S π).M₁) Q) :
    w683876 Γ C S fun π x => w996675 (c π x) (X π x) (e π x) (f π x) (Q π x) := by
  have p := v975481 hS
  refine ⟨hS, ⟨hC, hX, p.s, w754206 hc⟩, w211785 hc,
    .intro fun _ ρ j => (hc.v601682 ρ fun π => .inr (.inr (.inr (.inl (j π)))) :), .intro fun _ ρ j => ?_,
    .intro fun _ ρ j => (hf.v601682 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hf.v601682 ρ fun π => .inr (j π) :),
    .intro fun _ ρ j => (hQ.v601682 ρ fun π => .inl (j π) :), .intro fun _ ρ j => (hQ.v601682 ρ fun π => .inr (.inl (j π)) :),
    .intro fun _ ρ j => (hQ.v601682 ρ fun π => .inr (.inr (j π)) :)⟩
  have hw := w873998 (p.n₀.comp ρ.w050328) (p.n₁.comp ρ.w050328) fun π => (j π).2.1.2
  refine (w851052.fn.sum (J := fun π => Fin (dim (S (ρ.par π)).g (j π).2.1)) (φ := fun π x i =>
    c (ρ.par π) (ρ.pt x) (.inr (.inr (.inr (.inr ⟨((j π).1, (j π).2.1), ((j π).2.2, i)⟩)))) •
      e (ρ.par π) (ρ.pt x) (j π).2.1 i) (hC.pull ρ) (.fin (w411035 (p.g.comp ρ.w050328) hw))
    (.intro fun _ ρ' i => (w851052.fn.smul ((hC.pull ρ).pull ρ') ((hc.pull ρ).v601682 ρ' fun π =>
      .inr (.inr (.inr (.inr ⟨((j _).1, (j _).2.1), ((j _).2.2, i π)⟩))))
      ((he.pull ρ).v601682 ρ' fun π => ⟨(j _).2.1, i π⟩) :))).congr fun π x => ?_
  simp only [w996675, w683317, dite_eq_left (j π).2.1.2]

theorem w024242 (w851052 : w013036) (wl : w243578) (hC : w628217 Γ C) (hS : w733139 S) (hc : w431947 Γ (fun π => v810589 (S π) (n π)) c)
    (ht : w431947 Γ (fun π => v167553 (S π)) t) (hX : w490344 Γ C fun π x => (X π x).x)
    (he : w765830 Γ C (fun π => w710469 (S π).g (S π).n₀ (S π).n₁) fun π x j => e π x j.1 j.2) :
    v282432 Γ fun π x => Core (c π x) (X π x) (e π x) (t π x) := by
  obtain ⟨g, -, -, m, -, -, M, M', M₁, -, -, -⟩ := v975481 hS
  obtain ⟨d, w627172, hd⟩ := hX.1
  refine w851052.fn.ex (fun π => (S π).m * (2 * (S π).g + 2 * d π)) hC (by fun_prop) (fun π x f hf => ⟨f, ?_, hf⟩)
    fun _ ρ f hf => w851052.pl.ex (hC.pull ρ) (((w133511.fin M).v078602 ((w133511.fin M').v078602 (.fin M₁))).comp ρ.w050328)
      fun _ ρ' Q hQ => ?_
  · obtain ⟨Q, o, -⟩ := hf
    have h1 : w668302 ℂ (X π x).x ≤ d π := hd π x
    have h2 := o.low.2.2.2
    have h3 (w) := (w851052.form ℂ (C π x).K).form (X π x) w
    rw [o.w236986] at h3
    rintro (i | i)
    · exact (h3 _ _ (v359387.v509008 o.basis.1 i)).trans (Nat.mul_le_mul_left _ (by omega))
    · exact (h3 _ _ (v359387.v509008 o.basis.2 i)).trans (Nat.mul_le_mul (by omega) (by omega))
  · exact ((w681491 (X := fun π x => X (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x)))
      (e := fun π x => e (ρ.par (ρ'.par π)) (ρ.pt (ρ'.pt x))) w851052 ((hC.pull ρ).pull ρ')
      ((hS.comp ρ.w050328).comp ρ'.w050328) ((hc.pull ρ).pull ρ') ((hX.pull ρ).pull ρ') ((he.pull ρ).pull ρ') (hf.pull ρ')
      hQ).both w851052 wl ((ht.pull ρ).pull ρ') :)

theorem w670437 (w851052 : w013036) (wl : w243578) (hC : w628217 Γ C) (hS : w733139 S) (hn : w733139 n)
    (hc : w431947 Γ (fun π => v810589 (S π) (n π)) c) (ht : w431947 Γ (fun π => v167553 (S π)) t) :
    v282432 Γ fun π x => w662836 (c π x) (t π x) (C π x).z := by
  have p := v975481 hS
  refine w851052.defs.and (wl.model hC hn (.intro fun _ ρ j => (hc.v601682 ρ fun π => .inl (j π) :)))
    ((wl.w862677 (R := fun π x X f => Core (c π x) X (v169393 f) (t π x)) hC p.s (w754206 hc) p.g p.n₀ p.n₁ p.L
      fun _ ρ X e hX he _ => ?_).congr fun π x => by simp only [w736165])
  exact (w024242 (X := X) (e := e) w851052 wl (hC.pull ρ) (hS.comp ρ.w050328) (hc.pull ρ) (ht.pull ρ) hX he).congr
    fun π x => by rw [w736165]

end w439130.w618655.w752228
