import P.M43649
import P.M01451
import P.M02721
import P.M21395

noncomputable section

namespace w403962.w300987
open w357961 w439130
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

section w731238

variable {α β : Type}

private theorem w669912 (g : α → β) (x y : w689164 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl

private theorem w152850 (g : α → β) (x y : w689164 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl

private theorem w923615 (g : α → β) (a : α) : (w689164.atom a).map g = w689164.atom (g a) := rfl

private theorem w493265 (g : α → β) (x₀ : w689164 α) (l : List (w689164 α)) :
    (w689164.v978533 x₀ l).map g = w689164.v978533 (x₀.map g) (l.map (w689164.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (w689164.inf (y.map g)) ih

private theorem w287784 (g : α → β) (x₀ : w689164 α) (l : List (w689164 α)) :
    (w689164.v350108 x₀ l).map g = w689164.v350108 (x₀.map g) (l.map (w689164.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (w689164.sup (y.map g)) ih

private theorem w487245 {γ : Type} (g : α → w689164 β) (h : β → γ) (x : w689164 α) :
    (x.v011456 g).map h = x.v011456 fun a => (g a).map h :=
  w689164.w426254 _ _ _

end w731238

section w816080

variable {ι : Type} {dep : ι → ℕ} (s : w816080) {V V' : Type} [Zero V] [Zero V'] (f : V → V')
  (hf : f 0 = 0)
include hf

private theorem w760108 (a : G.v995607 dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.v995607 dep V') := by
  unfold G.v995607.map
  rw [ha, hf]

variable [Fintype ι] [DecidableEq ι]

private theorem w064609 :
    (G.w816080.M dep s (V := V)).map (G.v995607.map f) = G.w816080.M dep s (V := V') := by
  have w265939 : ∀ b, (G.w816080.w142726 dep s b : w689164 (G.v995607 dep V)).map (G.v995607.map f) =
      G.w816080.w142726 dep s b := fun b =>
    congrArg₂ w689164.inf (congrArg w689164.atom (w760108 f hf _ rfl))
      (congrArg w689164.atom (w760108 f hf _ rfl))
  unfold G.w816080.M
  generalize (Finset.univ : Finset (G.w036615 dep)).toList = L
  cases L with
  | nil => exact congrArg w689164.atom (w760108 f hf _ rfl)
  | cons b l =>
    rw [w493265, w265939, List.map_map,
      show w689164.map (G.v995607.map f) ∘ G.w816080.w142726 dep s = G.w816080.w142726 dep s from funext w265939]

private theorem w805248 :
    (G.w816080.v129527 dep s (V := V)).map (G.v995607.map f) = G.w816080.v129527 dep s (V := V') := by
  unfold G.w816080.v129527
  rw [w669912, w064609 s f hf, w287784, List.map_map, w923615,
    w760108 f hf _ rfl]
  congr 2
  exact List.map_congr_left fun b _ => congrArg w689164.atom (w760108 f hf _ rfl)

private theorem w781989 {W : Type} (g : W → V) (a : w439130.w667447 ι W) :
    (G.w816080.S dep s (G.w984794 g a)).map (G.v995607.map f) = G.w816080.S dep s (G.w984794 (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.w984794, G.w816080.S]
    rw [w152850, w669912, w064609 s f hf, w805248 s f hf, w923615]
    rfl
  | c ω γ =>
    simp only [G.w984794, G.w816080.S]
    rw [w152850, w669912, w064609 s f hf, w805248 s f hf, w923615,
      w760108 f hf _ rfl]
    rfl

end w816080

theorem w407134 (T : w439130.w673368) (s : w816080) (p : ℕ) [Fact p.Prime] [NeZero p]
    (W : w080701.w630197 p) (ζ : w075803.w745122 W T.n) (σ : ℝ)
    (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) (b : Bool) (x : w689164 (w439130.w667447
        T.ι T.V)) :
    G.w634623 s ζ E σ y' x =
      ((w124215 T s b x).map
        (G.v995607.map
            fun v : w127686 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval
        (G.w616971 ζ E σ) := by
  unfold G.w634623 w124215
  rw [w487245]
  refine congrArg (w689164.eval _) (congrArg (fun F => w689164.v011456 F x) (funext fun a => ?_))
  exact (w781989 s (fun v : w127686 T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))
    (funext hy') (fun v => ((v, b) : w127686 T)) a).symm

theorem w732879 (T : w439130.w673368) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ)
    (e : T.V → T.ι → ℕ) (p : ℕ) (y' : T.V → T.ι → ℤ) (hT : T.v855993) (hV :
        w439130.E.w077423 T Q J q y e)
    (hy' : ∀ v, w439130.E.w093809 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) (l : T.ι) :
    ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0 := by
  have h := hy' T.o l
  rw [hV.zero, hV.small T.o hT.zero] at h
  simp only [Pi.zero_apply, pow_zero, one_mul] at h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact Int.modEq_zero_iff_dvd.1 h

private theorem w330187 : w283530 :=
  w090815 w377767 w709725 w208978 w440872
    w303583

private theorem w175935.w115151 {T : w439130.w673368} {s : w816080} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : w175935 T s m dp w ε) (h : w038599 T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p}
    (ζ : w075803.w745122 W T.n) (σ : ℝ) (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (w418967 : L.w798036 T (w380405 T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : w689164 (w439130.w667447 T.ι T.V)) (h₁ : w124215 T s b u ∈ w380405 T s)
    (h₂ : w124215 T s b u ⊓ w124215 T s b' u' ∈ w380405 T s) :
    |w919496.rel (L.w914613 T b u) (L.w914613 T b' u') -
        w919496.rel (G.w634623 s ζ E σ y' u) (G.w634623 s ζ E σ y' u')| ≤ 2 * (w * ε) := by
  have w240261 : ∀ x ∈ w380405 T s, (w756867 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ((w330187 T s m h).1 x hx).2.trans hw)
      hε
  rw [w407134 T s p W ζ σ E y' hy' b u,
    w407134 T s p W ζ σ E y' hy' b' u', two_mul]
  exact w402382 _ _ _ _ _ _ ((w418967 _ h₁).trans (w240261 _ h₁)) ((w418967 _ h₂).trans (w240261 _ h₂))

theorem w175935.w331550 {T : w439130.w673368} {s : w816080} {m : ℕ}
    {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : w175935 T s m dp w ε) (h : w038599 T s m)
    (hε : 0 ≤ ε) (hw : 35 * m ^ 3 ≤ w) (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p)
    (ζ : w075803.w745122 W T.n) (σ : ℝ) (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^
        T.n))
    (y' : T.V → T.ι → ℤ) (hy' : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (w418967 : L.w798036 T (w380405 T s) ζ σ E
        (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (r : w439130.v922959 T.ι T.V) (hr : r ∈ T.rules) :
    |w919496.rel (L.w914613 T true r.S) (L.w914613 T false (r.K T.o)) -
        w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε)
            ∧
      ∀ f ∈ r.pl, |w919496.rel (L.w914613 T true r.S) (L.w914613 T false f.P) -
          w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
        |w919496.rel (L.w914613 T true r.S) (L.w914613 T true (.atom (.t r.z {f.ϖ} r.θ))) -
          w919496.rel (G.w634623 s ζ E σ y' r.S) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤
          2 * (w * ε) := by
  have hmem := (w330187 T s m h).2.2 r hr
  have key := L.w115151 h hε hw ζ σ E y' hy' w418967
  exact ⟨key _ _ _ _ hmem.1 hmem.2.1, fun f hf =>
    ⟨key _ _ _ _ hmem.1 (hmem.2.2 f hf).1, key _ _ _ _ hmem.1 (hmem.2.2 f hf).2⟩⟩

end w403962.w300987
