module

public import P.M76174

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace w357961.v174784.w807322
open v747052.Sub

variable {r₀ : w879198 (w142571 w656522) (w142571 w656522)} {I I' : Finset w656522} (w : w778730 r₀ I I')
  {ι κ μ ι' κ' μ' : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ι'] [Fintype κ'] [Fintype μ']

theorem w990980 : w297073 w.A.r w.B.r w.r := w.mul

theorem w319024 {u : w.A.C} (hu : w619618 w.A u) (u' : w.B.C) : w.r.w170130 (u, u') (w.A.pc w142571.v665726, u') := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [w054792 _, w.w319024 x b u' hx hσ]

theorem w592855 (u : w.A.C) {u' : w.B.C} (hu : w619618 w.B u') : w.r.w170130 (u, u') (u, w.B.pc w142571.v665726) := by
  rcases hu with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [w054792 _, w.w592855 x b u hx hσ]

theorem w495619 {τ : w.A.R} (hτ : w013775 w.A τ) (τ' : w.B.R) : w.r.w173425 (τ, τ') (w.A.pr w142571.v665726, τ') := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [w799203 _, w.w495619 x b τ' hx hσ]

theorem w815144 (τ : w.A.R) {τ' : w.B.R} (hτ : w013775 w.B τ') : w.r.w173425 (τ, τ') (τ, w.B.pr w142571.v665726) := by
  rcases hτ with rfl | ⟨x, b, hx, hσ, rfl⟩
  exacts [w799203 _, w.w815144 x b τ hx hσ]

theorem w321971 {I : Finset w656522} (F : w448677 r₀ I) :
    F.r.N (w499190 0 fun _ => F.pr w142571.v665726) (w499190 0 fun _ => F.pc w142571.v665726) (1 : Matrix Unit Unit ℚ) = 1 :=
  NNReal.eq (by simpa using w150322 F Unit)

theorem w716247 : v200799 w.A w.r (fun u => (u, w.B.pc w142571.v665726)) fun τ => (τ, w.B.pr w142571.v665726) where
  w017790 := w.w017790
  w747782 {ι κ} _ _ b a m := by
    have h := w.mul b a m (w499190 0 fun _ : Unit => w.B.pr w142571.v665726) (w499190 0 fun _ : Unit => w.B.pc w142571.v665726) 1
    rw [w321971, mul_one,
      ← w.r.v182645 _ _ _ (Equiv.prodUnique ι Unit).symm (Equiv.prodUnique κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, w499190]
    · funext i; simp [Tag.map, Tag.mul, w499190]
    · ext k i; simp
  w341740 _ hu := w319024 w hu _
  w821800 _ hτ := w495619 w hτ _

theorem w134450 : v200799 w.B w.r (fun u => (w.A.pc w142571.v665726, u)) fun τ => (w.A.pr w142571.v665726, τ) where
  w017790 := w.w017790
  w747782 {ι κ} _ _ b a m := by
    have h := w.mul (w499190 0 fun _ : Unit => w.A.pr w142571.v665726) (w499190 0 fun _ : Unit => w.A.pc w142571.v665726) 1 b a m
    rw [w321971, one_mul,
      ← w.r.v182645 _ _ _ (Equiv.uniqueProd ι Unit).symm (Equiv.uniqueProd κ Unit).symm] at h
    rw [← h]
    congr 1
    · funext k; simp [Tag.map, Tag.mul, w499190]
    · funext i; simp [Tag.map, Tag.mul, w499190]
    · ext k i; simp
  w341740 _ hu := w592855 w _ hu
  w821800 _ hτ := w815144 w _ hτ

variable {w} {ρ : w256928 w.r}
  (W : w875043 ρ (w.A.pc w142571.v665726, w.B.pc w142571.v665726) (w.A.pr w142571.v665726, w.B.pr w142571.v665726))
  {a : ι → w.A.C} {a' : ι' → w.B.C} {b : κ → w.A.R} {b' : κ' → w.B.R}
  (ha : ∀ i, w619618 w.A (a i)) (ha' : ∀ i, w619618 w.B (a' i)) (hb : ∀ k, w013775 w.A (b k)) (hb' : ∀ k, w013775 w.B (b' k))
  (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ)

include ha hb' in
theorem w124701 : w322504.w553964 (M := W.N) ((w270753 q fun i => w373349 W (a i, w.B.pc w142571.v665726)).w668941
      (w581994 p' fun k => v569334 W (w.A.pr w142571.v665726, b' k))) =
    w322504.w553964 (M := W.N) (w270753 q fun i => w373349 W (a i, w.B.pc w142571.v665726)) *
      w322504.w553964 (M := W.N) (w581994 p' fun k => v569334 W (w.A.pr w142571.v665726, b' k)) := by
  classical
  rw [(w716247 w).w227849 W ha, (w134450 w).w524602 W hb', w018384, w437181, w774882,
    w228556 (a := fun i : ι × μ' => (a i.1, w.B.pc w142571.v665726))
      (b := fun k : μ × κ' => (w.A.pr w142571.v665726, b' k.2)) (fun i => w319024 w (ha i.1) _)
      (fun k => w815144 w _ (hb' k.2)), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr w142571.v665726) a q (fun _ => w.B.pr w142571.v665726) (fun _ => w.B.pc w142571.v665726) 1,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr w142571.v665726) a q b' (fun _ => w.B.pc w142571.v665726) p', w150322, mul_sub]

include hb ha' in
theorem w300918 : w322504.w553964 (M := W.N) ((w581994 p fun k => v569334 W (b k, w.B.pr w142571.v665726)).w668941
      (w270753 q' fun i => w373349 W (w.A.pc w142571.v665726, a' i))) =
    w322504.w553964 (M := W.N) (w581994 p fun k => v569334 W (b k, w.B.pr w142571.v665726)) *
      w322504.w553964 (M := W.N) (w270753 q' fun i => w373349 W (w.A.pc w142571.v665726, a' i)) := by
  classical
  rw [(w716247 w).w524602 W hb, (w134450 w).w227849 W ha', w018384, w872896, w130232, inf_comm,
    w228556 (a := fun i : μ × ι' => (w.A.pc w142571.v665726, a' i.2))
      (b := fun k : κ × μ' => (b k.1, w.B.pr w142571.v665726)) (fun i => w592855 w _ (ha' i.2))
      (fun k => w495619 w (hb k.1) _), ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr w142571.v665726) (fun _ => w.A.pc w142571.v665726) 1
      (fun _ => w.B.pr w142571.v665726) a' q',
    w297073.w499190 (w990980 w) b (fun _ => w.A.pc w142571.v665726) p (fun _ => w.B.pr w142571.v665726) a' q', w150322, sub_mul]

include ha ha' in
theorem w505872 : w322504.w553964 (M := W.N) ((w270753 q fun i => w373349 W (a i, w.B.pc w142571.v665726)).w668941
      (w270753 q' fun i => w373349 W (w.A.pc w142571.v665726, a' i))) =
    w322504.w553964 (M := W.N) (w270753 q fun i => w373349 W (a i, w.B.pc w142571.v665726)) *
      w322504.w553964 (M := W.N) (w270753 q' fun i => w373349 W (w.A.pc w142571.v665726, a' i)) := by
  classical
  rw [(w716247 w).w227849 W ha, (w134450 w).w227849 W ha', w018384, w437181, w130232]
  have h := w322504.w863387 (M := W.N)
    (w270753 (q ⊗ₖ (1 : Matrix μ' μ' ℚ)) fun i => w373349 W (a i.1, w.B.pc w142571.v665726))
    (w270753 ((1 : Matrix μ μ ℚ) ⊗ₖ q') fun i => w373349 W (w.A.pc w142571.v665726, a' i.2))
  have e : (Sum.elim (fun i : ι × μ' => w373349 W (a i.1, w.B.pc w142571.v665726))
      fun i : μ × ι' => w373349 W (w.A.pc w142571.v665726, a' i.2)) =
      fun i => w373349 W (w452285 (w.A.pc w142571.v665726) (w.B.pc w142571.v665726) a a' μ μ' i) := by
    funext i; cases i <;> rfl
  rw [← w745588, e, w227849 (by rintro (i | i); exacts [w319024 w (ha i.1) _, w592855 w _ (ha' i.2)]),
    w740445 w.w017790 (w990980 w) (w088060 _ ha q) (w088060 _ ha' q') (w150322 _ μ) (w150322 _ μ')
      (fun i => w319024 w (ha i)) fun u j => w592855 w u (ha' j),
    w227849 (a := fun i : ι × μ' => (a i.1, w.B.pc w142571.v665726)) fun i => w319024 w (ha i.1) _,
    w227849 (a := fun i : μ × ι' => (w.A.pc w142571.v665726, a' i.2)) fun i => w592855 w _ (ha' i.2),
    w297073.w499190 (w990980 w) (fun _ => w.A.pr w142571.v665726) a q (fun _ => w.B.pr w142571.v665726) (fun _ => w.B.pc w142571.v665726) 1,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr w142571.v665726) (fun _ => w.A.pc w142571.v665726) 1
      (fun _ => w.B.pr w142571.v665726) a' q',
    w150322, w150322] at h
  linarith

include hb hb' in
theorem w836939 : w322504.w553964 (M := W.N) ((w581994 p fun k => v569334 W (b k, w.B.pr w142571.v665726)).w668941
      (w581994 p' fun k => v569334 W (w.A.pr w142571.v665726, b' k))) =
    w322504.w553964 (M := W.N) (w581994 p fun k => v569334 W (b k, w.B.pr w142571.v665726)) *
      w322504.w553964 (M := W.N) (w581994 p' fun k => v569334 W (w.A.pr w142571.v665726, b' k)) := by
  classical
  have e : (Sum.elim (fun k : κ × μ' => v569334 W (b k.1, w.B.pr w142571.v665726))
      fun k : μ × κ' => v569334 W (w.A.pr w142571.v665726, b' k.2)) =
      fun k => v569334 W (w452285 (w.A.pr w142571.v665726) (w.B.pr w142571.v665726) b b' μ μ' k) := by
    funext k; cases k <;> rfl
  rw [(w716247 w).w524602 W hb, (w134450 w).w524602 W hb', w018384, w872896, w774882, ← w310298, e,
    w524602 (by rintro (k | k); exacts [w495619 w (hb k.1) _, w815144 w _ (hb' k.2)]),
    w234617 w.w017790 (w990980 w) (w185196 _ hb p) (w185196 _ hb' p') (w150322 _ μ) (w150322 _ μ')
      (fun k => w495619 w (hb k)) fun τ k => w815144 w τ (hb' k), ← Matrix.one_kronecker_one,
    w297073.w499190 (w990980 w) (fun _ => w.A.pr w142571.v665726) (fun _ => w.A.pc w142571.v665726) 1 (fun _ => w.B.pr w142571.v665726)
      (fun _ => w.B.pc w142571.v665726) 1, w150322, w150322]
  ring

theorem w425310 {U : ι → W.N.Sub Unit} {U' : ι' → W.N.Sub Unit}
    (hU : ∀ i, w008376 (F := w.A) (fun u => (u, w.B.pc w142571.v665726)) (fun τ => (τ, w.B.pr w142571.v665726)) W (U i))
    (hU' : ∀ i, w008376 (F := w.B) (fun u => (w.A.pc w142571.v665726, u)) (fun τ => (w.A.pr w142571.v665726, τ)) W (U' i))
    {S : W.N.Sub μ} {T : W.N.Sub μ'} (hS : (∃ q, S = w270753 q U) ∨ ∃ p, S = w581994 p U)
    (hT : (∃ q, T = w270753 q U') ∨ ∃ p, T = w581994 p U') : w322504.w553964 (M := W.N) (S.w668941 T) = w322504.w553964 S * w322504.w553964 T := by
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩ <;> rcases hT with ⟨q', rfl⟩ | ⟨p', rfl⟩
  · obtain ⟨a, q, ha, e⟩ := w666964 hU q
    obtain ⟨a', q', ha', e'⟩ := w666964 hU' q'
    rw [e, e']; exact w505872 W ha ha' q q'
  · obtain ⟨a, q, ha, e⟩ := w666964 hU q
    obtain ⟨b', p', hb', e'⟩ := w755997 hU' p'
    rw [e, e']; exact w124701 W ha hb' q p'
  · obtain ⟨b, p, hb, e⟩ := w755997 hU p
    obtain ⟨a', q', ha', e'⟩ := w666964 hU' q'
    rw [e, e']; exact w300918 W ha' hb q' p
  · obtain ⟨b, p, hb, e⟩ := w755997 hU p
    obtain ⟨b', p', hb', e'⟩ := w755997 hU' p'
    rw [e, e']; exact w836939 W hb hb' p p'

def w256369 {C C' : Type} (f : C → C') : Tag C →o Tag C' where
  toFun := Tag.map f
  monotone' _ _ h := ⟨congrArg f h.1, h.2⟩

def w206550 (I I' : Finset w656522) : Type := {p : w142571 w656522 × w142571 w656522 // w338030 I p.1 ∧ w338030 I' p.2}

def w904845 (I I' : Finset w656522) (ρ₀ : w256928 r₀) :=
  ρ₀.pull (w256369 fun p : w206550 I I' => p.1.1.add p.1.2) (w256369 fun p : w206550 I I' => p.1.1.add p.1.2)

def w086067 (ρ : w256928 w.r) :=
  ρ.pull (w256369 fun p : w206550 I I' => (w.A.pc p.1.1, w.B.pc p.1.2))
    (w256369 fun p : w206550 I I' => (w.A.pr p.1.1, w.B.pr p.1.2))

def w206550.v665726 (I I' : Finset w656522) : w206550 I I' := ⟨(w142571.v665726, w142571.v665726), w356567 I, w356567 I'⟩

theorem v796793 (ρ₀ : w256928 r₀) (ρ : w256928 w.r) :
    w502244 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) ⟨w206550.v665726 I I', 0⟩ ⟨w206550.v665726 I I', 0⟩
      (ρ₀.U ⟨w142571.v665726, 0⟩ ⊔ ρ₀.K ⟨w142571.v665726, 0⟩) (ρ₀.K ⟨w142571.v665726, 0⟩)
      (ρ.U ⟨(w.A.pc w142571.v665726, w.B.pc w142571.v665726), 0⟩ ⊔ ρ.K ⟨(w.A.pr w142571.v665726, w.B.pr w142571.v665726), 0⟩)
      (ρ.K ⟨(w.A.pr w142571.v665726, w.B.pr w142571.v665726), 0⟩) where
  hA := congrArg (fun x => ρ₀.U ⟨x, 0⟩ ⊔ ρ₀.K ⟨x, 0⟩) (w020905 w142571.v665726).1.symm
  hB := congrArg (fun x => ρ₀.K ⟨x, 0⟩) (w020905 w142571.v665726).1.symm
  hA' := rfl
  hB' := rfl
  hN b a m := w.agree (Tag.map Subtype.val ∘ b) (Tag.map Subtype.val ∘ a) m (fun k => (b k).c.2) fun i => (a i).c.2

variable {ρ₀ : w256928 r₀} (m : w899978 ρ₀)

theorem w304667 {x : w142571 w656522} (hx : x.v887503) (γ : ℝ → w206550 I I') (h₀ : γ 0 = w206550.v665726 I I')
    (hγ : ∀ y, (γ y).1.1.add (γ y).1.2 = w745815 x y) (b : ℝ) :
    w694117 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) ⟨w206550.v665726 I I', 0⟩ m.W W Unit ((m.F x).step b)
      (W.read Unit (ρ.v036057 ⟨(w.A.pr w142571.v665726, w.B.pr w142571.v665726), 0⟩
        (fun y => (w.A.pc (γ y).1.1, w.B.pc (γ y).1.2)) 0 b)) := by
  have L := v796793 ρ₀ ρ
  rw [← h₀] at L
  have e : (w904845 I I' ρ₀).v036057 ⟨γ 0, 0⟩ γ 0 b = w289474 ρ₀ x 0 b := by
    rw [w289474, ← funext hγ, ← (w020905 w142571.v665726).1, h₀]
    rfl
  have h := w502244.v036057 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) (W := m.W) (W' := W) (γ := γ) L b
  rw [e, h₀] at h
  rw [m.step x hx]
  exact h

theorem w895305 (h : w333854 r₀) {S : m.W.N.Sub μ} (hS : v776857 (w127576 w142571.v887503 m.F I) μ S) :
    ∃ S' : W.N.Sub μ, w694117 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) ⟨w206550.v665726 I I', 0⟩ m.W W μ S S' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, w008376 (F := w.A) (fun u => (u, w.B.pc w142571.v665726)) (fun τ => (τ, w.B.pr w142571.v665726)) W (U k)) ∧
        ((∃ q, S' = w270753 q U) ∨ ∃ p, S' = w581994 p U) := by
  refine w502244.v487102 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) (v796793 ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hS
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : w338030 I x := ⟨hx, hI⟩
  exact ⟨_, w304667 W m hx (fun y => ⟨(w745815 x y, w142571.v665726), hx'.w745815 y, w356567 I'⟩)
    (Subtype.ext (Prod.ext (ite_eq_left le_rfl) rfl)) (fun y => (w020905 _).1) b, (w716247 w).w778545 W h hx' b⟩

theorem w050058 (h : w333854 r₀) {T : m.W.N.Sub μ} (hT : v776857 (w127576 w142571.v887503 m.F I') μ T) :
    ∃ T' : W.N.Sub μ, w694117 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) ⟨w206550.v665726 I I', 0⟩ m.W W μ T T' ∧
      ∃ (κ : Type) (_ : Fintype κ) (U : κ → W.N.Sub Unit),
        (∀ k, w008376 (F := w.B) (fun u => (w.A.pc w142571.v665726, u)) (fun τ => (w.A.pr w142571.v665726, τ)) W (U k)) ∧
        ((∃ q, T' = w270753 q U) ∨ ∃ p, T' = w581994 p U) := by
  refine w502244.v487102 (ρ := w904845 I I' ρ₀) (ρ' := w086067 ρ) (v796793 ρ₀ ρ) (Or.inr (Or.inl rfl)) (Or.inl rfl) ?_ hT
  rintro _ ⟨x, b, hx, hI, rfl⟩
  have hx' : w338030 I' x := ⟨hx, hI⟩
  exact ⟨_, w304667 W m hx (fun y => ⟨(w142571.v665726, w745815 x y), w356567 I, hx'.w745815 y⟩)
    (Subtype.ext (Prod.ext rfl (ite_eq_left le_rfl))) (fun y => (w020905 _).2) b, (w134450 w).w778545 W h hx' b⟩

end w357961.v174784.w807322
