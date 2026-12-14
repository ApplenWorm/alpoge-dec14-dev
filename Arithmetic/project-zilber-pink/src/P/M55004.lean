module

public import P.M76174

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace w357961.v174784.w807322
open v747052.Sub

variable {r₀ : w879198 (w142571 w656522) (w142571 w656522)} {I I' : Finset w656522} (w : w778730 r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ']
  [Fintype μ']

theorem w990980 : w297073 w.A.r w.B.r w.r := w.mul

theorem w319024 {u : w.A.C} (hu : w619618 w.A u) (u' : w.B.C) :
    w.r.w170130 (u, u') (w.A.pc w142571.v665726, u') := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [w054792 _, w.w319024 x b u' hx hs]

theorem w592855 (u : w.A.C) {u' : w.B.C} (hu : w619618 w.B u') :
    w.r.w170130 (u, u') (u, w.B.pc w142571.v665726) := by
  rcases hu with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [w054792 _, w.w592855 x b u hx hs]

theorem w495619 {τ : w.A.R} (hτ : w013775 w.A τ) (τ' : w.B.R) :
    w.r.w173425 (τ, τ') (w.A.pr w142571.v665726, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [w799203 _, w.w495619 x b τ' hx hs]

theorem w815144 (τ : w.A.R) {τ' : w.B.R} (hτ : w013775 w.B τ') :
    w.r.w173425 (τ, τ') (τ, w.B.pr w142571.v665726) := by
  rcases hτ with rfl | ⟨x, b, hx, hs, rfl⟩
  exacts [w799203 _, w.w815144 x b τ hx hs]

theorem w321971 {I : Finset w656522} (F : w448677 r₀ I) :
    F.r.N (w499190 0 fun _ => F.pr w142571.v665726) (w499190 0 fun _ => F.pc w142571.v665726)
      (1 : Matrix Unit Unit ℚ) = 1 := by
  simpa using w150322 F Unit

theorem w716247 :
    v200799 w.A w.r (fun u => (u, w.B.pc w142571.v665726)) fun τ => (τ, w.B.pr w142571.v665726) := by
  refine ⟨w.w017790, fun b a m => ?_, fun u hu => w319024 w hu _, fun τ hτ => w495619 w hτ _⟩
  have h := w.mul b a m (w499190 0 fun _ : Unit => w.B.pr w142571.v665726)
    (w499190 0 fun _ => w.B.pc w142571.v665726) (1 : Matrix Unit Unit ℚ)
  rw [w321971, mul_one] at h
  refine .trans ?_ ((w141786.v182645 _ _ _ _ (Equiv.prodPUnit _).symm
    (Equiv.prodPUnit _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, w499190]

theorem w134450 :
    v200799 w.B w.r (fun u => (w.A.pc w142571.v665726, u)) fun τ => (w.A.pr w142571.v665726, τ) := by
  refine ⟨w.w017790, fun b a m => ?_, fun u hu => w592855 w _ hu, fun τ hτ => w815144 w _ hτ⟩
  have h := w.mul (w499190 0 fun _ : Unit => w.A.pr w142571.v665726) (w499190 0 fun _ => w.A.pc w142571.v665726)
    (1 : Matrix Unit Unit ℚ) b a m
  rw [w321971, one_mul] at h
  refine .trans ?_ ((w141786.v182645 _ _ _ _ (Equiv.punitProd _).symm
    (Equiv.punitProd _).symm).trans h)
  congr 1 <;> ext <;> simp [Tag.mul, Tag.map, w499190]

variable {w} {ρ : w256928 w.r}
  (W : w875043 ρ (w.A.pc w142571.v665726, w.B.pc w142571.v665726) (w.A.pr w142571.v665726, w.B.pr w142571.v665726))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, w619618 w.A (a i)) (ha' : ∀ i, w619618 w.B (a' i)) (hb : ∀ k, w013775 w.A (b k))
  (hb' : ∀ k, w013775 w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem w124701 : w322504.w553964 (M := W.N) ((w270753 q fun i => w373349 W (a i, w.B.pc w142571.v665726)).w668941
      (w581994 p' fun k => v569334 W (w.A.pr w142571.v665726, b' k))) =
    w322504.w553964 (M := W.N) (w270753 q fun i => w373349 W (a i, w.B.pc w142571.v665726)) *
      w322504.w553964 (M := W.N) (w581994 p' fun k => v569334 W (w.A.pr w142571.v665726, b' k)) := by
  classical
  rw [w018384, w437181, w774882, w228556 (fun i => w319024 w (ha i.1) (w.B.pc _))
    (fun k => w815144 w (w.A.pr _) (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, (w716247 w).w227849 W ha, (w134450 w).w524602 W hb',
    w297073.w499190 (w990980 w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr _) a q b' (fun _ => w.B.pc _) p', w150322 w.B]
  ring

include hb ha' in
theorem w300918 : w322504.w553964 (M := W.N) ((w581994 p fun k => v569334 W (b k, w.B.pr w142571.v665726)).w668941
      (w270753 q' fun i => w373349 W (w.A.pc w142571.v665726, a' i))) =
    w322504.w553964 (M := W.N) (w581994 p fun k => v569334 W (b k, w.B.pr w142571.v665726)) *
      w322504.w553964 (M := W.N) (w270753 q' fun i => w373349 W (w.A.pc w142571.v665726, a' i)) := by
  classical
  rw [w018384, w872896, w130232, inf_comm, w228556
    (fun i => w592855 w (w.A.pc _) (ha' i.2)) (fun k => w495619 w (hb k.1) (w.B.pr _)),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, (w716247 w).w524602 W hb,
    (w134450 w).w227849 W ha',
    w297073.w499190 (w990980 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    w297073.w499190 (w990980 w) b (fun _ => w.A.pc _) p (fun _ => w.B.pr _) a' q', w150322 w.A]
  ring

include ha ha' in
theorem w505872 : w322504.w553964 (M := W.N) ((w270753 q fun i => w373349 W (a i, w.B.pc w142571.v665726)).w668941
      (w270753 q' fun i => w373349 W (w.A.pc w142571.v665726, a' i))) =
    w322504.w553964 (M := W.N) (w270753 q fun i => w373349 W (a i, w.B.pc w142571.v665726)) *
      w322504.w553964 (M := W.N) (w270753 q' fun i => w373349 W (w.A.pc w142571.v665726, a' i)) := by
  classical
  have hA : ∀ i : ι × μ', w.r.w170130 (a i.1, w.B.pc w142571.v665726) _ := fun i => w319024 w (ha i.1) _
  have hB : ∀ i : μ × ι', w.r.w170130 (w.A.pc w142571.v665726, a' i.2) _ := fun i => w592855 w _ (ha' i.2)
  have w513829 := w227849 (a := w452285 (w.A.pc w142571.v665726) (w.B.pc w142571.v665726) a a' μ μ')
    (by rintro (i | i); exacts [hA i, hB i])
    (Matrix.fromCols (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ q')) W
  have hm := w322504.w863387
    (w270753 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => w373349 W (a i.1, w.B.pc w142571.v665726))
    (w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => w373349 W (w.A.pc w142571.v665726, a' i.2))
  rw [show (fun i => w373349 W (w452285 (w.A.pc w142571.v665726) (w.B.pc w142571.v665726) a a' μ μ' i)) =
      Sum.elim (fun i : ι × μ' => w373349 W (a i.1, w.B.pc w142571.v665726))
        (fun i : μ × ι' => w373349 W (w.A.pc w142571.v665726, a' i.2)) from
      funext (by rintro (i | i) <;> rfl), w745588, w740445 w.w017790 (w990980 w)
      (w088060 w.A ha q) (w088060 w.B ha' q') (w150322 w.A μ) (w150322 w.B μ')
      (fun i => w319024 w (ha i)) fun u j => w592855 w u (ha' j)] at w513829
  rw [w227849 hA _ W, w227849 hB _ W,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr _) a q (fun _ => w.B.pr _) (fun _ => w.B.pc _) 1,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _) a' q',
    w150322 w.A, w150322 w.B] at hm
  rw [w018384, w437181, w130232, (w716247 w).w227849 W ha, (w134450 w).w227849 W ha']
  linarith

include hb hb' in
theorem w836939 : w322504.w553964 (M := W.N) ((w581994 p fun k => v569334 W (b k, w.B.pr w142571.v665726)).w668941
      (w581994 p' fun k => v569334 W (w.A.pr w142571.v665726, b' k))) =
    w322504.w553964 (M := W.N) (w581994 p fun k => v569334 W (b k, w.B.pr w142571.v665726)) *
      w322504.w553964 (M := W.N) (w581994 p' fun k => v569334 W (w.A.pr w142571.v665726, b' k)) := by
  classical
  have w513829 : ∀ k, w.r.w173425 (w452285 (w.A.pr w142571.v665726) (w.B.pr w142571.v665726) b b' μ μ' k)
      (w.A.pr w142571.v665726, w.B.pr w142571.v665726) := by
    rintro (k | k); exacts [w495619 w (hb k.1) _, w815144 w _ (hb' k.2)]
  rw [w018384, w872896, w774882, ← w310298, show Sum.elim _ _ =
      fun k => v569334 W (w452285 (w.A.pr w142571.v665726) (w.B.pr w142571.v665726) b b' μ μ' k) from
      funext (by rintro (k | k) <;> rfl),
    w524602 w513829, ← Matrix.one_kronecker_one,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr _) (fun _ => w.A.pc _) 1 (fun _ => w.B.pr _)
      (fun _ => w.B.pc _) 1,
    w234617 w.w017790 (w990980 w) (w185196 w.A hb p) (w185196 w.B hb' p') (w150322 w.A μ)
      (w150322 w.B μ') (fun k => w495619 w (hb k)) fun τ k => w815144 w τ (hb' k),
    (w716247 w).w524602 W hb, (w134450 w).w524602 W hb', w150322 w.A, w150322 w.B]
  ring

theorem w425310 {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, w008376 (F := w.A) (fun u => (u, w.B.pc w142571.v665726))
      (fun τ => (τ, w.B.pr w142571.v665726)) W (U i))
    (hU' : ∀ i, w008376 (F := w.B) (fun u => (w.A.pc w142571.v665726, u))
      (fun τ => (w.A.pr w142571.v665726, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = w270753 q U) ∨ ∃ p, S = w581994 p U)
    (hT : (∃ q, T = w270753 q U') ∨ ∃ p, T = w581994 p U') :
    w322504.w553964 (M := W.N) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := w666964 hU q
    obtain ⟨a', q', ha', e'⟩ := w666964 hU' q'
    rw [e, e', w505872 W ha ha']
  · obtain ⟨a, q, ha, e⟩ := w666964 hU q
    obtain ⟨b', p', hb', e'⟩ := w755997 hU' p'
    rw [e, e', w124701 W ha hb']
  · obtain ⟨b, p, hb, e⟩ := w755997 hU p
    obtain ⟨a', q', ha', e'⟩ := w666964 hU' q'
    rw [e, e', w300918 W ha' hb]
  · obtain ⟨b, p, hb, e⟩ := w755997 hU p
    obtain ⟨b', p', hb', e'⟩ := w755997 hU' p'
    rw [e, e', w836939 W hb hb']

def w256369 {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def w206550 (I I' : Finset w656522) : Type := {p : w142571 w656522 × w142571 w656522 // w338030 I p.1 ∧ w338030 I' p.2}

def w904845 (I I' : Finset w656522) (ρ₀ : w256928 r₀) :=
  ρ₀.pull (w256369 fun p : w206550 I I' => p.1.1.add p.1.2)
    (w256369 fun p : w206550 I I' => p.1.1.add p.1.2)

def w086067 (ρ : w256928 w.r) :=
  ρ.pull (w256369 fun p : w206550 I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (w256369 fun p : w206550 I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def w206550.v665726 (I I' : Finset w656522) : w206550 I I' :=
  ⟨(w142571.v665726, w142571.v665726), w356567 I, w356567 I'⟩

theorem v796793 (ρ₀ : w256928 r₀) (ρ : w256928 w.r) :
    w502244 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) ⟨w206550.v665726 I I', 0⟩ ⟨w206550.v665726 I I', 0⟩
      (ρ₀.U ⟨w142571.v665726, 0⟩ ⊔ ρ₀.K ⟨w142571.v665726, 0⟩) (ρ₀.K ⟨w142571.v665726, 0⟩)
      (ρ.U ⟨(w.A.pc w142571.v665726, w.B.pc w142571.v665726), 0⟩ ⊔
        ρ.K ⟨(w.A.pr w142571.v665726, w.B.pr w142571.v665726), 0⟩)
      (ρ.K ⟨(w.A.pr w142571.v665726, w.B.pr w142571.v665726), 0⟩) := by
  have e : w142571.v665726.add w142571.v665726 = w142571.v665726 := (w020905 _).1
  exact ⟨(congrArg (fun z => ρ₀.U ⟨z, 0⟩ ⊔ ρ₀.K ⟨z, 0⟩) e).symm,
    (congrArg (fun z => ρ₀.K ⟨z, 0⟩) e).symm,
    rfl, rfl, fun b a m => w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m
      (fun k => (b k).c.2) fun i => (a i).c.2⟩

variable {ρ₀ : w256928 r₀} (m : w899978 ρ₀)

theorem w304667 {x : w142571 w656522} (hx : x.v887503) (γ : ℝ → w206550 I I') (h₀ : γ 0 = w206550.v665726 I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = w745815 x y) (b : ℝ) :
    w694117 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) ⟨w206550.v665726 I I', 0⟩ m.W W Unit
      ((m.F x).step b)
      (W.read Unit (ρ.v036057 ⟨(w.A.pr w142571.v665726, w.B.pr w142571.v665726), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have e : (w904845 I I' ρ₀).v036057 ⟨w206550.v665726 I I', 0⟩ γ 0 b = w289474 ρ₀ x 0 b := by
    rw [w289474, ← funext hγ, ← (w020905 w142571.v665726).1]; rfl
  rw [m.step x hx b, ← e]
  exact w502244.v036057 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) (by rw [h₀]; exact v796793 ρ₀ ρ) b

theorem w895305 (h : w333854 r₀) {S : m.W.N.Sub μ} (hS : v776857 (w127576 w142571.v887503 m.F I) μ S) :
    ∃ S' : W.N.Sub μ, w694117 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) ⟨w206550.v665726 I I', 0⟩
      m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, w008376 (F := w.A) (fun u => (u, w.B.pc w142571.v665726))
          (fun τ => (τ, w.B.pr w142571.v665726)) W (U k)) ∧
        ((∃ q, S' = w270753 q U) ∨ ∃ p, S' = w581994 p U) := by
  refine (v796793 ρ₀ ρ).v487102 (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, w304667 W m hx (fun y => ⟨(w745815 x y, w142571.v665726),
    w338030.w745815 ⟨hx, hI⟩ y, w356567 I'⟩) (Subtype.ext (by simp
    [w206550.v665726, w745815])) (fun y => (w020905 _).1) b,
    (w716247 w).w778545 W h ⟨hx, hI⟩ b⟩

theorem w050058 (h : w333854 r₀) {T : m.W.N.Sub μ} (hT : v776857 (w127576 w142571.v887503 m.F I') μ T) :
    ∃ T' : W.N.Sub μ, w694117 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) ⟨w206550.v665726 I I', 0⟩
      m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, w008376 (F := w.B) (fun u => (w.A.pc w142571.v665726, u))
          (fun τ => (w.A.pr w142571.v665726, τ)) W (U k)) ∧
        ((∃ q, T' = w270753 q U) ∨ ∃ p, T' = w581994 p U) := by
  refine (v796793 ρ₀ ρ).v487102 (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  exact ⟨_, w304667 W m hx (fun y => ⟨(w142571.v665726, w745815 x y), w356567 I,
    w338030.w745815 ⟨hx, hI⟩ y⟩) (Subtype.ext (by simp
    [w206550.v665726, w745815])) (fun y => (w020905 _).2) b,
    (w134450 w).w778545 W h ⟨hx, hI⟩ b⟩

end w357961.v174784.w807322
