module

public import P.M60385

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M}
open v287062
namespace w765227
def w482381 (u w : v954643 p) (s : OnePoint (ZMod p)) : v954643 p := s.elim w fun t => u + t • w
theorem w473370 (v : v954643 p) : w101917 v = w482381 (e p 0) (w166090 w383107 v) := by
  funext s; cases s <;> rfl
theorem w643922 : w924615 = w482381 (e p 0) (e p 1) := by funext s; cases s <;> rfl
theorem w027984 : w101917 (e p 0) = w924615 := by funext s; cases s <;> simp [w101917, w924615]
theorem w066559 : w924615 ((0 : ZMod p) : OnePoint (ZMod p)) = e p 0 := by simp [w924615]
theorem w482129 (g : w921064 p) (u w : v954643 p) (s) :
    g.1 (w482381 u w s) = w482381 (g.1 u) (g.1 w) s := by
  cases s <;> simp [w482381]
theorem w176859 (v : v954643 p) : w864331 p 0 (w166090 w383107 v) = 0 := by
  simp only [w864331, w166090, Finsupp.lapply_apply, Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by simp [w383107])
theorem w883458 {v : v954643 p} (w573381 : v ≠ 0) (s) : w101917 v s ≠ 0 := by
  cases s with
  | infty => exact fun h => w573381 (w581928 w383107 (h.trans (map_zero _).symm))
  | coe t => exact fun h => by simpa [w101917, w176859] using congrArg (w864331 p 0) h
theorem w821294 {u : v954643 p} {i : ℕ} (h : w864331 p i u = 1) :
    ∃ g : w921064 p, g.1 (e p 0) = u := by
  obtain ⟨g, hg⟩ := w921064.w911203 (n := 1) ![u] ![w864331 p i]
    (fun j => by fin_cases j; exact w689043 i)
    (fun j k => by fin_cases j; fin_cases k; simpa using h)
  exact ⟨g, by simpa using (hg 0).1⟩
theorem w615419 (s : OnePoint (ZMod p)) : ∃ g : w921064 p, g.1 (e p 0) = w924615 s := by
  cases s with
  | infty => exact w821294 (i := 1) (by simp [w924615])
  | coe t => exact w821294 (i := 0) (by simp [w924615])
theorem w262197 {u w : v954643 p} {i k : ℕ} (h₁ : w864331 p i u = 1) (h₂ : w864331 p i w = 0)
    (h₃ : w864331 p k u = 0) (h₄ : w864331 p k w = 1) :
    ∃ g : w921064 p, g.1 (e p 0) = u ∧ g.1 (e p 1) = w := by
  obtain ⟨g, hg⟩ := w921064.w911203 (n := 2) ![u, w] ![w864331 p i, w864331 p k]
    (fun j => by fin_cases j <;> exact w689043 _)
    (fun j l => by fin_cases j <;> fin_cases l <;> simp [h₁, h₂, h₃, h₄])
  exact ⟨g, by simpa using (hg 0).1, by simpa using (hg 1).1⟩
private theorem w772782 : (0 : ℕ) ∉ Set.range w383107 := by
  rintro ⟨n, hn⟩; simp at hn
theorem w565047 (g : w921064 p) (v : v954643 p) (s) :
    (w121142 p w383107 g).1 (w101917 v s) = w101917 (g.1 v) s := by
  cases s <;> simp [w101917, w364255, w829897 w383107 g w772782]
theorem w526018 (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  cases s with
  | infty => exact ⟨(0 : ZMod p), (1 : ZMod p), by simp, by simp, by simp⟩
  | coe r => exact ⟨OnePoint.infty, (r + 1 : ZMod p), by simp, by simp, by simp⟩
theorem w786169 {r : ZMod p} (hr : r ≠ 0) : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![r, 0; 0, 1] (by simpa using hr), ?_,
    fun s => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem w686975 : ∃ γ : GL (Fin 2) (ZMod p),
    γ • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) ∧
      γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty ∧
      ∀ s : ZMod p, s ≠ 0 → γ • (s : OnePoint (ZMod p)) = (s⁻¹ : ZMod p) := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp), ?_, ?_,
    fun s hs => ?_⟩ <;> simp [OnePoint.smul_infty_eq_ite, OnePoint.smul_some_eq_ite,
      Matrix.GeneralLinearGroup.mkOfDetNeZero, *]
theorem w484661 (s : OnePoint (ZMod p)) : ∃ (g : w921064 p) (γ : GL (Fin 2) (ZMod p)),
    γ • ((0 : ZMod p) : OnePoint (ZMod p)) = s ∧
      ∀ (Y : v287062 a) c, a.w392085 g (Y.F (w924615 c)) = Y.F (w924615 (γ • c)) := by
  obtain ⟨t, u, h₁, h₂, h₃⟩ := w526018 ((0 : ZMod p) : OnePoint (ZMod p))
  obtain ⟨t', u', h₁', h₂', h₃'⟩ := w526018 s
  obtain ⟨g, γ, π, hs, -, -, hπ, -, hg⟩ := w921064.w042195 h₁ h₂ h₃ h₁' h₂' h₃'
  refine ⟨g, γ, by rw [← hπ, hs], fun Y c => ?_⟩
  obtain ⟨r, hr, w783857⟩ := (hg c).1
  rw [Y.w062493 g _ (w888454 c), w783857, Y.w306921 r _ hr, hπ]
variable (X : v287062 a)
theorem w168468 (g : w921064 p) : a.w392085 (w121142 p w383107 g) (X.f 0) = X.f 0 := by
  rw [X.w062493 _ _ (v107074 0), w829897 w383107 g w772782]
theorem w399272 (g : w921064 p) : a.w392085 (w121142 p w383107 g) (X.h 0) = X.h 0 :=
  (X.w985462 _ _ (w689043 0)).trans (congrArg X.H (w771067 w383107 g w772782))
theorem w463884 (i k n : ℕ) : a.w392085 (w825630 p i k) (X.f n) = X.f (Equiv.swap i k n) :=
  (X.w062493 _ _ (v107074 n)).trans (congrArg X.F (w525421 _ _ n))
theorem w556330 (i k n : ℕ) : a.w392085 (w825630 p i k) (X.h n) = X.h (Equiv.swap i k n) :=
  (X.w985462 _ _ (w689043 n)).trans (congrArg X.H (w659192 _ _ n))
theorem w942491 {r : ZMod p} (hr : r ≠ 0) {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (r * s : ZMod p)) (v : v954643 p) (s) :
    X.F (w101917 (r • v) s) = X.F (w101917 v (γ • s)) := by
  induction s using OnePoint.rec with
  | infty => rw [h₁]; simpa only [w101917, map_smul] using X.w306921 r _ hr
  | coe t => rw [h₂ t]; simp only [w101917, map_smul, _root_.smul_smul, mul_comm t r]
private theorem w299160 (s : ZMod p) :
    (w825630 p 0 1).1 (w603502 (w953457 (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • w924615 ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have hw : w953457 (s : OnePoint (ZMod p)) = w814820 (s • e p 0 + (-1 : ZMod p) • e p 1) := by
    rw [w310011, w806892, w806892, w836425, w836425]
    simp only [w953457, neg_one_smul, sub_eq_add_neg]
  have w713276 : s • e p 0 + (-1 : ZMod p) • e p 1 ≠ 0 := fun h => by
    simpa [e] using congrArg (fun v : v954643 p => v 1) h
  rw [hw, w404512 w713276]
  simp only [w825630, map_add, map_smul, w525421, Equiv.swap_apply_left, Equiv.swap_apply_right,
    w924615]
  module
private theorem w533699 (s : ZMod p) :
    w246182 (w825630 p 0 1) (w814820 (w924615 (s : OnePoint (ZMod p)))) =
      (-1 : ZMod p) • w953457 ((-s : ZMod p) : OnePoint (ZMod p)) := by
  have w573381 : w814820 (w924615 (s : OnePoint (ZMod p))) = w864331 p 0 + s • w864331 p 1 := by
    simp only [w924615, w310011, w806892, w836425]
  rw [w573381]
  simp only [w246182, LinearMap.add_comp, LinearMap.smul_comp]
  have h0 := w659192 (p := p) (Equiv.swap 0 1) (w285459 0 1) 0
  have h1 := w659192 (p := p) (Equiv.swap 0 1) (w285459 0 1) 1
  simp only [w246182, Equiv.swap_apply_left, Equiv.swap_apply_right] at h0 h1
  simp only [w825630, h0, h1, w953457]
  module
theorem w086457 {γ : GL (Fin 2) (ZMod p)}
    (h₁ : γ • (OnePoint.infty : OnePoint (ZMod p)) = OnePoint.infty)
    (h₂ : ∀ s : ZMod p, γ • (s : OnePoint (ZMod p)) = (-1 * s : ZMod p)) (s) :
    a.w392085 (w825630 p 0 1) (X.v757872.w803705 s) = X.w803705 (γ • s) := by
  have w107372 : ∀ (x y : M.F) (t : ℝ≥0), a.w392085 (w825630 p 0 1) (t • (x ⊞₂ y)) =
      t • (a.w392085 (w825630 p 0 1) x ⊞₂ a.w392085 (w825630 p 0 1) y) := by
    intros; simp only [w696799.w392085, w919229, w127528]
  have w783283 : ∀ φ, w736061 p φ →
      a.w392085 (w825630 p 0 1) (X.H φ) = X.H (w246182 (w825630 p 0 1) φ) := fun φ hφ => X.w985462 _ φ hφ
  simp only [v287062.w803705]
  rw [w844366 X, w773050 X (w155416 s), w107372, w783283 _ (w883922 (w888454 s)),
    X.w062493 _ _ (w420937 (w155416 s)), w661912]
  induction s using OnePoint.rec with
  | infty =>
    simp only [h₁, w953457, w924615, w601462, w836425, w825630, w525421, w659192,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
  | coe t =>
    rw [h₂ t, neg_one_mul, w299160, w533699, X.w306921 _ _ (by simp),
      X.w524043 _ _ (by simp)]
theorem w465020 (i : ℕ) : X.w628572 0 (X.f i) := by
  refine X.w863753.w381038 (w689043 0) (by simp) (v107074 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [w049190, Ne.symm hi])
theorem w132681 (i : ℕ) : X.w628572 0 (X.h i) := by
  refine X.w863753.w569088 (w689043 0) (by simp) (w689043 i) ?_
  rcases eq_or_ne i 0 with rfl | hi
  · exact Or.inr ⟨1, by simp⟩
  · exact Or.inl (by simp [w049190, hi])
theorem w895378 (i : ℕ) : w478944 (X.f 0) (X.h 0) (X.f i) := X.w224517.w083920.1 (w465020 X i)
theorem w079743 (i : ℕ) : w478944 (X.f 0) (X.h 0) (X.h i) := X.w224517.w083920.1 (w132681 X i)
theorem w159319 : X.w628572 0 X.V := X.w224517.w867545 (w465020 X 0) (w465020 X 1)
theorem w092353 : X.w628572 0 X.V' := X.w224517.w867545 (w132681 X 0) (w132681 X 1)
theorem w804822 (s) : w560912.w746031 X.V X.V' (X.F (w924615 s)) := (X.w863753.w341521 s).2.1
theorem w890224 : w478944 X.V X.V' (X.f 0) :=
  X.w816516.w083920.1 (by simpa only [w066559] using w804822 X (0 : ZMod p))
theorem w694179 : w478944 X.V X.V' (X.h 0) :=
  X.w816516.w083920.1 (X.w863753.w341521 OnePoint.infty).2.2
theorem w333780 : X.f 1 = X.h 0 ⊞₂ X.V := by
  have h := X.w224517.w527326 (w465020 X 1)
  rw [w661912 (X.f 1) (X.f 0), w661912 (X.f 0 ⊞₂ X.f 1) (X.h 0)] at h
  exact h.symm
theorem w524546 : X.h 1 = X.f 0 ⊞₂ X.V' := by
  have h := X.w224517.symm.w527326 (w132681 X 1).symm
  rw [w661912 (X.h 1) (X.h 0), w661912 (X.h 0 ⊞₂ X.h 1) (X.f 0)] at h
  exact h.symm
private theorem w538320 : w225675 X.V ^ 2 = 2 * w225675 (X.f 0) ^ 2 := by
  rw [v287062.V, w909958, X.w211348 (v107074 1), X.w365569]
  ring
theorem w654446 (s) : w530770 X.V (X.w803705 s) = 0 := by
  classical
  have h := congrArg (fun x => w225675 x ^ 2) (X.w354287 s).1
  have hl : w530770 (X.w803705 s) (X.w803705 s) = w087324 X X / 2 := by simpa using X.w863753.w320822 s s
  simp only [w909958, w889675, X.w211348 (w888454 s), w659468, mul_pow,
    w538320] at h
  rw [w206583, w087324, w206583] at hl
  rw [w044525]
  push_cast at h
  linarith
theorem w277598 (s) : w530770 (X.F (w924615 s)) X.V = w225675 (X.f 0) ^ 2 := by
  have hV := X.w816516.smul (1 / 2 : ℝ≥0)
  have hx := X.w816516.w305559 (X.w863753.w341521 s).1 (1 / 2 : ℝ≥0)
  have hz := X.w816516.w305559 X.w816516.w472739 (1 / 2 : ℝ≥0)
  rw [← (X.w354287 s).1, w044525, hV.w828581 hx hz, w654446, w659468, w206583, w538320]
  push_cast
  ring
theorem w943500 (s) : w530770 (X.F (w924615 s)) (X.f 2) = 0 := by
  refine X.w863753.w414083 (LinearIndependent.pair_iff.2 fun r t h => ?_)
  have h2 : (r • w924615 s + t • e p 2) 2 = 0 := by rw [h]; rfl
  have hs : w924615 s 2 = 0 := by cases s <;> simp [w924615, e]
  have ht : t = 0 := by simpa [hs, e] using h2
  subst ht
  exact ⟨by simpa [w888454 s] using h, rfl⟩
theorem w238582 (s) : w530770 (X.F (w924615 s)) (X.h 2) = 0 := by
  rw [X.w863753.w959880 (w689043 2) (w888454 s)]
  have hs : w864331 p 2 (w924615 s) = 0 := by cases s <;> simp [w924615, w049190]
  simp [hs]

end w765227
end w357961.w080701
