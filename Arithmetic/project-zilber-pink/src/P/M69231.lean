module

public import P.M80670

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w986775 w707265 w106827)
end w357961.w534253.w357961.w080701
namespace w357961.w534253.w357961.w080701.w565168
export _root_.w357961.w080701.w565168 (w005887 w400172)
end w357961.w534253.w357961.w080701.w565168
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701.w565168
open _root_.w357961 _root_.w357961.w080701 _root_.w357961.w080701.w565168
open w903466

variable {Γ Δ Θ : Type}

theorem w810160 {Γ' : Type} {A : w131897 → Γ} {B : w131897 → Δ} {Z : w131897 → Γ'} (hA : w704569 A Z)
    (hB : w704569 B Z) : w704569 (v908891 A B) Z :=
  fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem w267797 {K : Type} [Field K] {W : w058570 K} [W.IsDense] {A : w131897 → Γ}
    {B : w131897 → Δ} {Z : w131897 → Θ} (hA : Indep A (v908891 B Z)) (hB : Indep B Z) {a b y d : W.M.F}
    (w173738 : w521195 a) (fa : v050344 A a) (nb : w521195 b) (fb : v050344 B b) (w971534 : v050344 Z y) (fd : v050344 Z d) :
    (a ⊞₂ b) ⊞₂ (y ⊞₂ d) = (a ⊞₂ y) ⊞₂ (b ⊞₂ d) := by
  have hAB : Indep A B := hA.mono w656511 fun _ _ e => (Prod.mk.inj e).1
  exact (w986775 (hA.v084743 hB).1 w173738 nb ((w025576 hAB w173738 fa fb).2 nb)
    (fa.mono fun _ _ e => (Prod.mk.inj e).1) (fb.mono fun _ _ e => (Prod.mk.inj e).2) w971534
    fd).2.2.symm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : v298554 W n lam η} {j : ℕ} {E₁ E₂ : w131897 → ZMod (p ^ n)}

abbrev w389865 (T : v298554 W n lam η) (j : ℕ) (E₁ E₂ : w131897 → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  T.q j (v642264 E₁ E₂ s) ⊞₂ w999028 η lam • T.G j E₂

omit [Fact p.Prime] in
theorem w732707 {Z : w131897 → Θ} (h₁ : w369767 E₁) (hi : Indep E₁ (v908891 E₂ Z)) (s : ℤ) :
    w369767 (v642264 E₁ E₂ s) ∧ Indep (v642264 E₁ E₂ s) (v908891 E₂ Z) :=
  hi.w381272 h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem w926828 (h : w369767 (v908891 E₁ E₂)) (s : ℤ) : w369767 (v908891 (v642264 E₁ E₂ s) E₂) :=
  w063112.w523873 h
    { toFun := fun x => (x.1 + (s : ZMod (p ^ n)) * x.2, x.2)
      invFun := fun x => (x.1 - (s : ZMod (p ^ n)) * x.2, x.2)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }

theorem w853681 (hj : j < n) (h : w369767 (v908891 E₁ E₂)) (s : ℤ) :
    w521195 (w389865 T j E₁ E₂ s) ∧ v050344 (v908891 E₁ E₂) (w389865 T j E₁ E₂ s) := by
  obtain ⟨hL, h₂, hi⟩ := w250976.1 (w926828 h s)
  have w733864 := (T.w146884 j hj).eqv.v062926 hL
  have w605166 := w979112 ((T.w907751 j hj.le).eqv.v062926 h₂) (w999028 η lam)
  refine ⟨(w025576 hi ((T.w146884 j hj).w252960 _ hL) w733864 w605166).2 (((T.w907751 j hj.le).w252960 _ h₂).smul _),
    w005887 (w733864.mono fun _ _ e => ?_) (w605166.mono fun _ _ e => (Prod.mk.inj e).2)⟩
  simp only [v642264, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (w131897 → ZMod q) → W.M.F} {X : w131897 → ZMod q} {Z : w131897 → Θ}

abbrev v163401 (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

theorem w423917 (hj : j < n) (h : w681938 T j δ yo) (hX : w369767 X) (hi : Indep X Z)
    {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) (w864189 : w704569 E Z) (h₁ : w369767 E₁) (h₂ : w369767 E₂)
    (i₁ : Indep E₁ (v908891 E₂ (v908891 X Z))) (i₂ : Indep E₂ (v908891 X Z)) {g : w328301}
    (g₁ : w205776 g E₁ = fun ω => E₁ ω + v163401 p n (X ω))
    (g₂ : w205776 g E₂ = fun ω => E₂ ω + E ω) (w180953 : w205776 g (v908891 X Z) = v908891 X Z) (s : ℤ) (f : Θ → ℤ)
    {τ κ : ℝ}
    (wrap : v780494 (fun ω => v163401 p n (X ω) + s * E ω ≠ v163401 p n (v156606 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', w369767 L → w369767 L' → v780494 (fun ω => L ω ≠ L' ω) ≤ τ →
      dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (w389865 T j E₁ E₂ s ⊞₂ (yo (v156606 X fun ω => f (Z ω)) ⊞₂ w999028 η lam • T.G j E)))
      (w389865 T j E₁ E₂ s ⊞₂ (yo (v156606 X fun ω => f (Z ω)) ⊞₂ w999028 η lam • T.G j E)) ≤ δ + κ := by
  set V := v156606 X fun ω => f (Z ω)
  set L := v642264 E₁ E₂ s
  set L' : w131897 → ZMod (p ^ n) := fun ω => L ω + v163401 p n (V ω)
  set c := w999028 η lam
  have hq := T.w146884 j hj
  have hG := T.w907751 j hj.le
  have w602446 : w704569 E (v908891 X Z) := fun _ _ e => w864189 _ _ (Prod.mk.inj e).2
  obtain ⟨hL, iL⟩ := w732707 (s := s) h₁ i₁
  obtain ⟨hV, -⟩ := w899893 hX hi f
  have w249025 := (h.eqv.v062926 hV).mono (w013756 f)
  have w199390 := w979112 ((hG.eqv.v062926 hE).mono w602446) c
  have w218669 : Indep L V := iL.mono w656511 fun _ _ e => w013756 f _ _ (Prod.mk.inj e).2
  have w305471 : dist (T.q j (w205776 g L)) (T.q j L') ≤ κ := by
    obtain ⟨hL', -⟩ := w218669.w381272 hL fun v => Equiv.addRight (v163401 p n v)
    refine mod _ _ (hL.w205776 g) hL' (le_of_eq_of_le (congrArg v780494 (funext fun ω => propext ?_)) wrap)
    rw [show w205776 g L = v642264 (w205776 g E₁) (w205776 g E₂) s from rfl, g₁, g₂]
    simp only [L', L, v642264]
    exact not_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [w389865, w497732, w497732, w497732, w249025 g w180953, w199390 g w180953, hq.eqv g L hL, smul_comm, hG.eqv g E₂ h₂,
    w267797 (w180953 ▸ iL.w205776 g) (w180953 ▸ i₂.w205776 g) (hq.w252960 _ (hL.w205776 g)) (hq.eqv.v062926 (hL.w205776 g))
      ((hG.w252960 _ (h₂.w205776 g)).smul c) (w979112 (hG.eqv.v062926 (h₂.w205776 g)) c) w249025 w199390,
    w267797 iL i₂ (hq.w252960 _ hL) (hq.eqv.v062926 hL) ((hG.w252960 _ h₂).smul c)
      (w979112 (hG.eqv.v062926 h₂) c) w249025 w199390, g₂,
    (T.w375785 j hj.le).smul c E₂ E (w250976.2 ⟨h₂, hE, i₂.mono w656511 w602446⟩)]
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  linarith [dist_triangle (T.q j (w205776 g L) ⊞₂ yo V) (T.q j L' ⊞₂ yo V) (T.q j L ⊞₂ yo V),
    w933315 (T.q j (w205776 g L)) (yo V) (T.q j L') (yo V), dist_self (yo V), h.w807418 V hV L hL w218669]

omit [NeZero q] in
theorem w920775 (hj : j < n) (h₁ : w369767 E₁) (h₂ : w369767 E₂)
    (i₁ : Indep E₁ (v908891 E₂ (v908891 X Z))) (i₂ : Indep E₂ (v908891 X Z)) {g : w328301}
    (g₁ : w205776 g E₁ = fun ω => E₁ ω + v163401 p n (X ω))
    (w315688 : w205776 g X = X) {u : W.M.F} (hu : v050344 (v908891 X Z) u) :
    dist (T.q j (fun ω => E₁ ω + v163401 p n (X ω)) ⊞₂ w831599 X u) (T.q j E₁ ⊞₂ w831599 X u) ≤
      dist (g • (w389865 T j E₁ E₂ 0 ⊞₂ u)) (w389865 T j E₁ E₂ 0 ⊞₂ u) := by
  have hq := T.w146884 j hj
  have hG := T.w907751 j hj.le
  have w733864 := hq.eqv.v062926 h₁
  have w605166 := w979112 (hG.eqv.v062926 h₂) (w999028 η lam)
  have w032828 : v050344 (v908891 E₂ (v908891 X Z)) (w999028 η lam • T.G j E₂) :=
    w605166.mono fun _ _ e => (Prod.mk.inj e).1
  have w338389 : v050344 (v908891 E₂ (v908891 X Z)) u := hu.mono fun _ _ e => (Prod.mk.inj e).2
  have w702372 : v642264 E₁ E₂ 0 = E₁ := funext fun ω => by simp [v642264]
  have split : w831599 (v908891 E₁ X) (w389865 T j E₁ E₂ 0 ⊞₂ u) = T.q j E₁ ⊞₂ w831599 X u := by
    rw [w389865, w702372, ← (w408906 i₁ (hq.w252960 _ h₁) w733864 w032828 w338389).2,
      w680648 i₁ (fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1) (hq.w252960 _ h₁) w733864
        (w005887 w032828 w338389),
      w106827 i₂ (fun _ _ e => (Prod.mk.inj e).1) ((hG.w252960 _ h₂).smul _) w605166 hu]
  have w188252 : w205776 g (v908891 E₁ X) = v908891 (fun ω => E₁ ω + v163401 p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun w315688 ω)
  have w060214 : w704569 (v908891 E₁ X) (w205776 g (v908891 E₁ X)) := by
    rw [w188252]; intro ω ω' e
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (by simpa only [e₂, add_left_inj] using e₁) e₂
  have back : w704569 (w205776 g (v908891 E₁ X)) (v908891 E₁ X) := by rw [w188252]; intro ω ω' e; simp_all
  have w043798 := w555288 w060214 back (w389865 T j E₁ E₂ 0 ⊞₂ u)
  rwa [split, w497732, hq.eqv g E₁ h₁, g₁, w348128 X u g w315688] at w043798

theorem w150890 (hj : j < n) (h : w681938 T j δ yo) (hX : w369767 X) (hi : Indep X Z)
    {ε : Θ → ZMod (p ^ n)} (hE : w369767 fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ)
    (f : ι → Θ → ℤ) {y : W.M.F}
    {L : w326873 W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i)
    {ϑ R τ τ' κ D : ℝ} {u : W.M.F} (hu : v050344 (v908891 X Z) u)
    (hs : v149832 L ν ϑ R τ D (v908891 X Z) (fun i => yo (v156606 X fun ω => f i (Z ω)) ⊞₂ y) u)
    (hy : dist y (w999028 η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, w369767 (v908891 E₁ E₂) → dist (w389865 T j E₁ E₂ s) ((w389865 T j E₁ E₂ s).v311397 a) ≤ τ)
    (w482450 : ∀ E₁ E₂, w369767 (v908891 E₁ E₂) → ∃ χ : w560912 L.S, w032032 χ R ∧ L.w991640 χ ≠ ∞ ∧
      ϑ * (L.w991640 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.w649606 (s : AlgebraicClosure (ZMod p)) χ) (w389865 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, v780494 (fun ω => v163401 p n (X ω) + c i * ε (Z ω) ≠
      v163401 p n (v156606 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', w369767 L → w369767 L' → v780494 (fun ω => L ω ≠ L' ω) ≤ τ' →
      dist (T.q j L) (T.q j L') ≤ κ) (X' : w131897 → ZMod q) (hX' : w369767 X') :
    w074979 (δ + κ + 4 * τ + D) (T.q j) X' (v163401 p n) (w963006 X (w831599 X u) X') := by
  obtain ⟨F, hF, w768789⟩ := w264918 (ZMod (p ^ n) × ZMod (p ^ n)) (hX.1.v908891 hi.2.1)
  set F₁ : w131897 → ZMod (p ^ n) := fun ω => (F ω).1
  set F₂ : w131897 → ZMod (p ^ n) := fun ω => (F ω).2
  have hF' : w369767 (v908891 F₁ F₂) := hF
  have w054081 : Indep (v908891 F₁ F₂) (v908891 X Z) := w768789
  obtain ⟨h₁, h₂, h₁₂⟩ := w250976.1 hF'
  have i₁ : Indep F₁ (v908891 F₂ (v908891 X Z)) := (w054081.symm.v084743 h₁₂).2.mono w656511
    fun _ _ e => Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  have i₂ : Indep F₂ (v908891 X Z) := w054081.mono (fun _ _ e => (Prod.mk.inj e).2) w656511
  obtain ⟨g, w983202, w180953⟩ := w707265 hF' w054081 fun v => Equiv.addRight (v163401 p n v.1, ε v.2)
  have g₁ : w205776 g F₁ = fun ω => F₁ ω + v163401 p n (X ω) :=
    funext fun ω => congrArg Prod.fst (congrFun w983202 ω)
  have g₂ : w205776 g F₂ = fun ω => F₂ ω + ε (Z ω) := funext fun ω => congrArg Prod.snd (congrFun w983202 ω)
  obtain ⟨χ, hχ, fin, dg, w305471⟩ := w482450 F₁ F₂ hF'
  set G := w999028 η lam • T.G j fun ω => ε (Z ω)
  have move := hs F (fun i => w389865 T j F₁ F₂ (c i)) (fun i => (w389865 T j F₁ F₂ (c i)).v311397 a)
    (w389865 T j F₁ F₂ 0) χ g (δ + κ + 4 * τ) hF w768789
    (fun i => ⟨(w853681 hj hF' _).1, (w853681 hj hF' _).2, (w199992 a _).mono ha,
      by rw [dist_comm]; exact clip F₁ F₂ (c i) hF'⟩)
    (w853681 hj hF' 0).1 (w853681 hj hF' 0).2 hχ fin dg (fun i => by rw [hν]; exact w305471 (c i))
    (by have := w305471 0; rwa [Int.cast_zero] at this) fun i => by
      beta_reduce
      set V := yo (v156606 X fun ω => f i (Z ω))
      set x := w389865 T j F₁ F₂ (c i)
      linarith [w472600 g (x.v311397 a ⊞₂ (V ⊞₂ y)) (x ⊞₂ (V ⊞₂ G)), dist_self V,
        w933315 (x.v311397 a) (V ⊞₂ y) x (V ⊞₂ G), w933315 V y V G, dist_comm x (x.v311397 a),
        clip F₁ F₂ (c i) hF', w423917 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂
          w180953 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := w621449 hX (w348128 X u)
  refine w400172 (T.w146884 j hj).eqv eqv (E := F₁)
    (w250976.2 ⟨h₁, hX, i₁.mono w656511 fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩)
    ?_ X' hX'
  rw [self]
  linarith [w920775 (T := T) hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) w180953) hu]

end w357961.w534253.w357961.w080701.w565168
