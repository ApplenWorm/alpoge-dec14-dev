module

public import P.M64284

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace w357961.w080701.Top
open w903466
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem w726949 {I : Type} {𝒰 : Ultrafilter I} {P : I → w322504.{0} K} {N : w322504.{0} K}
    (U : w322504.v821677 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, w696799 (H i) (P i)) : ∃ (B : w322504.w696799 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S,
        (B.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i hi => by simp [π, hi]
  obtain ⟨b', hb'⟩ := U.w677320 fun i => (⟨(b i).tow696799, (b i).w553964⟩ : w322504.w696799 (H i) (P i))
  refine ⟨⟨⟨fun g => b'.hom (π g), fun ι _ A => ?_, fun g h ι _ A => ?_⟩, fun g => b'.w553964 (π g)⟩,
    π, hπ, fun g ι _ S => hb' (π g) ι S⟩ <;> obtain ⟨S, rfl⟩ := U.w576980 A <;>
    simp only [hb']
  · exact U.w987675 ((hπ 1).mono fun i hi => by
      rw [show π 1 i = 1 from Subtype.ext hi]
      exact (b i).one ι (S i))
  · exact U.w987675 (((hπ (g * h)).and ((hπ g).and (hπ h))).mono fun i hi => by
      rw [show π (g * h) i = π g i * π h i from
        Subtype.ext (by rw [Subgroup.coe_mul, hi.1, hi.2.1, hi.2.2])]
      exact (b i).mul _ _ ι (S i))

structure v298554 (O : v011500 K (w921064 p)) (Q : w960669 O.a) where
  N : ℕ → w322504.{0} K
  c : ∀ n, w322504.w976979 O.M (N n)
  V' : ∀ n, (N n).F
  w578634 : ∀ n, w322504.w344565 (c n) (v764731 Q (A p n)) (V' n)
  Ω : v011500 K (w921064 p)
  U : w322504.v821677 (hyperfilter ℕ) N Ω.M
  w163620 : ∀ g ι [Fintype ι] (S : O.M.Sub ι),
    (U.w954380 c).w779923 ι ((O.a.hom g).app ι S) = (Ω.a.hom g).app ι ((U.w954380 c).w779923 ι S)
  w385850 : ∀ g (x : ℕ → O.M.F), (w560912.w307669 (hyperfilter ℕ) fun n => (c n).w392085 (x n) ⊞₂ V' n) →
    Ω.a.w392085 g (U.v054060 fun n => (c n).w392085 (x n) ⊞₂ V' n) =
      U.v054060 fun n => (c n).w392085 (O.a.w392085 g (x n)) ⊞₂ V' n

variable {O : v011500 K (w921064 p)} {Q : w960669 O.a}
private theorem w278090 {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  hyperfilter_le_cofinite (by rwa [Nat.cofinite_eq_atTop])

theorem w003493 (hQ : Q.w518530) : Nonempty (v298554 O Q) := by
  let a : ∀ n, w696799 (w006465 (A p n)) O.M := fun n => O.a.comp (w006465 (A p n)).subtype
  have fix : ∀ n (g : w006465 (A p n)), (a n).w392085 g (v764731 Q (A p n)) = v764731 Q (A p n) := fun n g => by
    rw [w696799.w936682, w089555 hQ]
    exact congrArg (v764731 Q) (w613062 g.2)
  choose N c V' b hc using fun n =>
    w322504.w066405 O.M (v764731 Q (A p n)) ⟨(a n).tow696799, (a n).w553964⟩ (fix n)
  have mass : ∀ n, (N n).v296260 = 1 := fun n => (w794493 (c n)).trans O.one
  obtain ⟨w426398, ⟨U⟩⟩ := w322504.w544664 (hyperfilter ℕ) N 1 fun n => (mass n).le
  obtain ⟨B, π, hπ, hB⟩ := w726949 U (fun n => w006465 (A p n))
    (fun g => w278090 (w653857 g)) fun n => ⟨(b n).tow696799, (b n).w553964⟩
  have one : w426398.v296260 = 1 :=
    tendsto_nhds_unique U.w702817 (tendsto_const_nhds.congr fun n => (mass n).symm)
  let w128421 : ∀ n, w696799 (w006465 (A p n)) (N n) := fun n => ⟨(b n).tow696799, (b n).w553964⟩
  refine ⟨⟨N, c, V', fun n => (hc n).1, ⟨w426398, ⟨B.tow696799, B.w553964⟩, one⟩, U, fun g ι _ S => ?_,
    fun g x hx => ?_⟩⟩
  · show U.v500975 (fun n => (c n).w779923 ι ((O.a.hom g).app ι S)) =
      (B.hom g).app ι (U.v500975 fun n => (c n).w779923 ι S)
    rw [hB]
    exact U.w987675 ((hπ g).mono fun n hn =>
      (congrArg (fun g' => (c n).w779923 ι ((O.a.hom g').app ι S)) hn.symm).trans
        ((hc n).2.1 (π g n) ι S))
  · refine (U.w820520 (b := B) (φ := fun n => (b n).hom (π g n)) (fun n => (b n).w880008 _)
      (hB g Unit) hx).trans ((U.w521594 Unit).w369019 ((hπ g).mono fun n hn => ?_))
    have e2 := (congrArg (fun g' => (c n).w392085 (O.a.w392085 g' (x n))) hn.symm).trans
      (w202324.w861383 (a := a n) (b := w128421 n) ⟨c n, (hc n).2.1⟩ (π g n) (x n))
    show (b n).w392085 (π g n) ((c n).w392085 (x n) ⊞₂ V' n) = _
    rw [w322504.w696799.w939713, (hc n).2.2.1]
    exact congrArg (· ⊞₂ V' n) e2.symm

namespace v298554
variable (T : v298554 O Q)
def d : w202324 O.a T.Ω.a := ⟨T.U.w954380 T.c, T.w163620⟩
def low (φ : w042895 p) (n : ℕ) : (T.N n).F := (T.c n).w392085 (v764731 Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : w042895 p) : T.Ω.M.F := T.U.v054060 (T.low φ)
theorem w985327 (x : O.M.F) : T.d.w392085 x = T.U.v054060 fun n => (T.c n).w392085 x := T.U.w768032 T.c x
private theorem w090017 (x : O.M.F) : w560912.w307669 (hyperfilter ℕ) fun n => (T.c n).w392085 x :=
  w322504.v821677.w988071 T.c x
private theorem w861989 {x y : ∀ n, (T.N n).F} (hx : w560912.w307669 (hyperfilter ℕ) x)
    (hy : w560912.w307669 (hyperfilter ℕ) y) (h : ∀ᶠ n in atTop, w530770 (x n) (y n) = 0) :
    w530770 (T.U.v054060 x) (T.U.v054060 y) = 0 :=
  tendsto_nhds_unique ((T.U.w521594 Unit).w826453 hx hy)
    (tendsto_const_nhds.congr' ((w278090 h).mono fun _ e => e.symm))
variable (hQ : Q.w518530) {u v : v954643 p} {φ ψ : w042895 p}
include hQ
theorem w058215 (h : φ u ≠ 0) : ∀ᶠ n in atTop, w560912.w880964 ((T.c n).w392085 (Q.F u)) (T.low φ n) :=
  (w330260 u).mono fun n hn => Top.w058215 hQ (T.w578634 n) hn h
theorem w334690 (h : φ ≠ 0) : w560912.w307669 (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ : ∃ u, φ u ≠ 0 := by
    by_contra! e
    exact h (LinearMap.ext e)
  refine .w439627 (μ := (Q.F u).v008408.map Neg.neg) (w278090 ((T.w058215 hQ hu).mono fun n hn => ?_))
  rw [hn.v008408, (T.c n).w531824]
theorem w224517 (h : φ u ≠ 0) : w560912.w880964 (T.d.w392085 (Q.F u)) (T.H φ) := by
  have hφ : φ ≠ 0 := by rintro rfl; exact h rfl
  rw [w560912.w880964, T.w985327, H, ← ((T.U.w521594 Unit).w675445 (w090017 T _) (T.w334690 hQ hφ)).2,
    (T.U.w521594 Unit).w369019 (y := fun _ => w560912.const 0) (w278090 (T.w058215 hQ h)),
    ((T.U.w521594 Unit).v506958 0).2, w560912.v974325]
theorem w134410 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    w530770 (T.d.w392085 (Q.F u)) (T.d.w392085 (Q.F v)) = 0 ∧ w530770 (T.d.w392085 (Q.F u)) (T.H ψ) = 0 := by
  have hψ : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((w330260 u).and (w330260 v)).mono fun n hn =>
    Top.w134410 hQ (T.w578634 n) hn.1 hn.2 u0 h₀ h₁
  simp only [w985327]
  exact ⟨w861989 T (w090017 T _) (w090017 T _) (ev.mono fun _ h => h.1),
    w861989 T (w090017 T _) (T.w334690 hQ hψ) (ev.mono fun _ h => h.2)⟩
theorem w801469 (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    w530770 (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
      T.U.v054060 fun n =>
        (T.c n).w392085 (v764731 Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have w600989 : φ ≠ 0 := by rintro rfl; exact hφ rfl
  have w902983 : ψ ≠ 0 := by rintro rfl; exact h₁ rfl
  have ev := ((w330260 u).and (w330260 v)).mono fun n hn =>
    Top.w801469 hQ (T.w578634 n) hn.1 hn.2 hφ h₀ h₁
  refine ⟨w861989 T (T.w334690 hQ w600989) (T.w334690 hQ w902983) (ev.mono fun _ h => h.1), ?_⟩
  rw [H, H, ← ((T.U.w521594 Unit).w675445 (T.w334690 hQ w600989) (T.w334690 hQ w902983)).2]
  exact (T.U.w521594 Unit).w369019 (w278090 (ev.mono fun _ h => h.2))
theorem w417918 (g : w921064 p) (h : φ ≠ 0) : T.Ω.a.w392085 g (T.H φ) = T.H (w246182 g φ) := by
  refine (T.w385850 g (fun n => v764731 Q (A p n ⊓ LinearMap.ker φ)) (T.w334690 hQ h)).trans ?_
  refine (T.U.w521594 Unit).w369019 (w278090 ((w653857 g).mono fun n hn => ?_))
  have := finiteDimensional_of_le (inf_le_left : A p n ⊓ LinearMap.ker φ ≤ A p n)
  simp only [low]
  rw [w089555 hQ, w009663 hn]
theorem w466742 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.w392085 (Q.F u ⊞₂ Q.F v) = T.d.w392085 (Q.F u) ⊞₂ T.d.w392085 (Q.F v) := by
  have v0 : v ≠ 0 := by rintro rfl; exact h₁ (map_zero ψ)
  have out : u ∉ v532100 v := fun hu => by
    obtain ⟨r, rfl⟩ := mem_span_singleton.1 hu
    rw [map_smul, smul_eq_mul] at h₀
    rcases mul_eq_zero.1 h₀ with w575353 | e
    exacts [u0 (by rw [w575353, zero_smul]), h₁ e]
  have step : ∀ n, u ∈ A p n ∧ v ∈ A p n →
      (T.c n).w392085 (Q.F u ⊞₂ Q.F v) = (T.c n).w392085 (Q.F u) ⊞₂ (T.c n).w392085 (Q.F v) := fun n hn => by
    refine w560912.w615912 _ _ _ ((T.w578634 n).w609940 ?_)
    have w592866 : v532100 u ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.1
    have w743629 : v532100 v ≤ A p n := (span_singleton_le_iff_mem _ _).2 hn.2
    rw [← w556676 hQ v0, ← w868092 hQ out, ← w556676 hQ u0, w044525,
      w237552 hQ (sup_le w592866 w743629), w044525, w237552 hQ w592866, w044525, w237552 hQ w743629,
      w452498 out, finrank_span_singleton u0, finrank_span_singleton v0]
    push_cast
    ring
  simp only [w985327]
  rw [← ((T.U.w521594 Unit).w675445 (w090017 T _) (w090017 T _)).2]
  exact (T.U.w521594 Unit).w369019
    (w278090 (((w330260 u).and (w330260 v)).mono step))
theorem w521647 : w515450 T.Ω.a (fun v => T.d.w392085 (Q.F v)) T.H where
  w062493 g v w573381 := by simp only [← T.d.w861383, Q.w062493 g v w573381]
  w985462 g φ hφ := T.w417918 hQ g hφ.1
  w306921 c d hc := by simp only [Q.w306921 c d hc]
  w524043 c φ hc := by
    simp only [H]
    congr 1
    funext n
    simp only [low, LinearMap.ker_smul φ c hc]
  mean := (w321507 (d := T.d.tow976979) (Q.F (e p 0))).trans Q.mean
  w224517 := T.w224517 hQ (by simp)
  w365569 := (T.w134410 hQ (ψ := w864331 p 1) (v107074 0) (by simp) (by simp)).1
  w748445 := (T.w134410 hQ (v := e p 1) (v107074 0) (by simp) (by simp)).2
  w332361 := (T.w801469 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  w357752 := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (w864331 p 0) h
    beta_reduce
    rw [← T.w466742 hQ (ψ := w864331 p 1 - w864331 p 0) ne (by simp) (by simp),
      ← T.w466742 hQ (ψ := w864331 p 1) (v107074 0) (by simp) (by simp), Q.w357752]
  w958428 := by
    have k : LinearMap.ker (w864331 p 1) ⊓ LinearMap.ker (w864331 p 0 + w864331 p 1) =
        LinearMap.ker (w864331 p 1) ⊓ LinearMap.ker (w864331 p 0) := by
      ext w
      simp only [mem_inf, LinearMap.mem_ker, LinearMap.add_apply, w431021]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by simpa [h1] using h2⟩
    rw [(T.w801469 hQ (u := e p 0) (v := e p 1) (φ := w864331 p 0 + w864331 p 1) (by simp) (by simp)
      (by simp)).2, (T.w801469 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    simp only [inf_assoc, k]
theorem w990904 {n n' : O.M.F} (ho : w560912.w880964 n n') (hk : ∀ i, w560912.w746031 n n' (Q.F (e p i))) :
    w560912.w880964 (T.d.w392085 n) (T.d.w392085 n') ∧
      ∀ i, w560912.w746031 (T.d.w392085 n) (T.d.w392085 n') (T.H (w864331 p i)) := by
  have w895322 : ∀ i m, w560912.w880964 ((T.c m).w392085 n) ((T.c m).w392085 n') ∧
      w560912.w746031 ((T.c m).w392085 n) ((T.c m).w392085 n') (T.low (w864331 p i) m) := fun i m =>
    w451641 (T.w578634 m) ho (w748800 hQ ho hk _)
      (by rw [w748433]; exact w748800 hQ ho hk _)
  have o : w560912.w880964 (T.d.w392085 n) (T.d.w392085 n') := T.U.w049863 T.c (.of_forall fun m => (w895322 0 m).1)
  refine ⟨o, fun i => (w560912.w880964.w584887 o _).2 ?_⟩
  have hi : w864331 p i ≠ 0 := fun z => by simpa using congrArg (· (e p i)) z
  have lim := ((T.U.w521594 Unit).w826453 (T.w334690 hQ hi) (w090017 T n)).add
    ((T.U.w521594 Unit).w826453 (T.w334690 hQ hi) (w090017 T n'))
  rw [w985327, w985327]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((w895322 i m).1.w584887 _).1 (w895322 i m).2).symm)

end v298554

theorem w893617 (O : v011500 K (w921064 p)) (Q : w960669 O.a) (hQ : Q.w518530) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (P : v287062 O'.a),
      (∀ v ≠ 0, P.F v = d.w392085 (Q.F v)) ∧
      ∀ G : v287062 O.a, Q.w743117 G →
        ∃ G' : v287062 O'.a, d.w891620 G G' ∧ v287062.v874542 G' P := by
  obtain ⟨T⟩ := w003493 (O := O) hQ
  refine ⟨T.Ω, T.d, (T.w521647 hQ).w688782, fun v _ => rfl, fun G hG => ?_⟩
  obtain ⟨o, hk⟩ := T.w990904 hQ G.w224517 (w406434 hG)
  exact ⟨G.map T.d o, ⟨rfl, rfl⟩, v287062.v874542.symm
    ⟨(w033369 (d := T.d.tow976979) o (w406434 hG 0)).1, hk 0,
      (w033369 (d := T.d.tow976979) o (w406434 hG 1)).1, hk 1⟩⟩
