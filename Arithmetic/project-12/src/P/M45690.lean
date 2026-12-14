module

public import P.M64284

@[expose] public section

open Filter Topology Module Submodule
open scoped NNReal
noncomputable section
namespace w357961.w080701.Top
open w903466
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem w726949 {I : Type} {𝒰 : Ultrafilter I} {P : I → w322504.{0} K} {N : w322504.{0} K} (U : w322504.v821677 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, w696799 (H i) (P i)) : ∃ (B : w322504.w696799 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.v500975 S) = U.v500975 fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.w677320 fun i => ⟨(b i).tow696799, (b i).w553964⟩
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.w576980 S
    rw [hB, hB]
    exact U.w987675 (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.w553964 (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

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
    Ω.a.w392085 g (U.v054060 fun n => (c n).w392085 (x n) ⊞₂ V' n) = U.v054060 fun n => (c n).w392085 (O.a.w392085 g (x n)) ⊞₂ V' n

variable {O : v011500 K (w921064 p)} {Q : w960669 O.a}
private theorem w278090 {s : ℕ → Prop} (h : ∀ᶠ n in atTop, s n) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), s n :=
  Nat.hyperfilter_le_atTop h

theorem w003493 (hQ : Q.w518530) : Nonempty (v298554 O Q) := by
  choose O' c V' w578634 fix using fun n => w630060 (O.v163401 (w006465 (A p n)).subtype) (v764731 Q (A p n))
    fun g => (w089555 hQ g.1 _).trans (congrArg _ (w613062 g.2))
  obtain ⟨Ω, ⟨U⟩⟩ := w322504.w544664 (hyperfilter ℕ) (fun n => (O' n).M) 1 fun n => (O' n).one.le
  obtain ⟨B, π, hπ, hB⟩ := w726949 U _ (fun g => w278090 (w653857 g)) fun n => (O' n).a
  have w163620 : ∀ g, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : O.M.Sub ι),
      ((O' n).a.hom (π g n)).app ι ((c n).w779923 ι S) = (c n).w779923 ι ((O.a.hom g).app ι S) :=
    fun g => (hπ g).mono fun n hn ι _ S =>
      ((c n).w163620 (π g n) ι S).symm.trans (congrArg (fun γ => (c n).w779923 ι ((O.a.hom γ).app ι S)) hn)
  refine ⟨{
    N := fun n => (O' n).M
    c := fun n => (c n).tow976979
    V' := V'
    w578634 := w578634
    Ω := ⟨Ω, ⟨B.tow696799, B.w553964⟩, (U.w954380 fun n => (c n).tow976979).v296260.trans O.one⟩
    U := U
    w163620 := fun g ι _ S => ((hB g ι _).trans (U.w987675 ((w163620 g).mono fun n hn => hn ι S))).symm
    w385850 := fun g x hx => ?_ }⟩
  refine (U.w820520 (b := B) (fun n => (O' n).a.w553964 (π g n)) (hB g Unit) hx).trans ?_
  refine (U.w521594 Unit).w369019 ((w163620 g).mono fun n hn => ?_)
  rw [w322504.w127528]
  exact congrArg₂ _ (w560912.ext (funext fun t => hn Unit _)) (fix n (π g n))

namespace v298554
variable (T : v298554 O Q)
def d : w202324 O.a T.Ω.a := ⟨T.U.w954380 T.c, T.w163620⟩
def low (φ : w042895 p) (n : ℕ) : (T.N n).F := (T.c n).w392085 (v764731 Q (A p n ⊓ LinearMap.ker φ)) ⊞₂ T.V' n
def H (φ : w042895 p) : T.Ω.M.F := T.U.v054060 (T.low φ)

theorem w985327 (x : O.M.F) : T.d.w392085 x = T.U.v054060 fun n => (T.c n).w392085 x := T.U.w768032 T.c x
private theorem w861989 {x y : ∀ n, (T.N n).F} (hx : w560912.w307669 (hyperfilter ℕ) x) (hy : w560912.w307669 (hyperfilter ℕ) y)
    (h : ∀ᶠ n in atTop, w530770 (x n) (y n) = 0) : w530770 (T.U.v054060 x) (T.U.v054060 y) = 0 :=
  tendsto_nhds_unique ((T.U.w521594 Unit).w826453 hx hy) (tendsto_const_nhds.congr' (w278090 (h.mono fun _ => .symm)))

variable (hQ : Q.w518530) {u v : v954643 p} {φ ψ : w042895 p}
include hQ
theorem w058215 (h : φ u ≠ 0) : ∀ᶠ n in atTop, w560912.w880964 ((T.c n).w392085 (Q.F u)) (T.low φ n) :=
  (w330260 u).mono fun n hn => Top.w058215 hQ (T.w578634 n) hn h
theorem w334690 (h : φ ≠ 0) : w560912.w307669 (hyperfilter ℕ) (T.low φ) := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 h
  exact .w439627 (w278090 ((T.w058215 hQ hu).mono fun n hn => by rw [hn.v008408, w524952]))
theorem w224517 (h : φ u ≠ 0) : w560912.w880964 (T.d.w392085 (Q.F u)) (T.H φ) := by
  have w615437 := T.w334690 hQ (φ := φ) fun e => h (by rw [e, LinearMap.zero_apply])
  rw [w560912.w880964, w985327, H, ← ((T.U.w521594 Unit).w675445 (w322504.v821677.w988071 T.c _) w615437).2,
    (T.U.w521594 Unit).w369019 (y := fun _ => w560912.const 0) (w278090 (T.w058215 hQ h)),
    ((T.U.w521594 Unit).v506958 0).2, w560912.v974325]
theorem w134410 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    w530770 (T.d.w392085 (Q.F u)) (T.d.w392085 (Q.F v)) = 0 ∧ w530770 (T.d.w392085 (Q.F u)) (T.H ψ) = 0 := by
  have level := ((w330260 u).and (w330260 v)).mono fun n hn =>
    Top.w134410 hQ (T.w578634 n) hn.1 hn.2 u0 h₀ h₁
  rw [w985327, w985327]
  exact ⟨T.w861989 (w322504.v821677.w988071 T.c _) (w322504.v821677.w988071 T.c _) (level.mono fun _ => And.left),
    T.w861989 (w322504.v821677.w988071 T.c _) (T.w334690 hQ fun e => h₁ (by rw [e, LinearMap.zero_apply]))
      (level.mono fun _ => And.right)⟩
theorem w801469 (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) : w530770 (T.H φ) (T.H ψ) = 0 ∧ T.H φ ⊞₂ T.H ψ =
    T.U.v054060 fun n => (T.c n).w392085 (v764731 Q (A p n ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ T.V' n := by
  have level := ((w330260 u).and (w330260 v)).mono fun n hn =>
    Top.w801469 hQ (T.w578634 n) hn.1 hn.2 hφ h₀ h₁
  have w615437 := T.w334690 hQ (φ := φ) fun e => hφ (by rw [e, LinearMap.zero_apply])
  have w152509 := T.w334690 hQ (φ := ψ) fun e => h₁ (by rw [e, LinearMap.zero_apply])
  exact ⟨T.w861989 w615437 w152509 (level.mono fun _ => And.left), ((T.U.w521594 Unit).w675445 w615437 w152509).2.symm.trans
    ((T.U.w521594 Unit).w369019 (w278090 (level.mono fun _ => And.right)))⟩
theorem w417918 (g : w921064 p) (h : φ ≠ 0) : T.Ω.a.w392085 g (T.H φ) = T.H (w246182 g φ) := by
  refine (T.w385850 g _ (T.w334690 hQ h)).trans ((T.U.w521594 Unit).w369019 (w278090 ?_))
  filter_upwards [w653857 g] with n hn
  rw [w089555 hQ, w009663 hn, low]
theorem w466742 (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    T.d.w392085 (Q.F u ⊞₂ Q.F v) = T.d.w392085 (Q.F u) ⊞₂ T.d.w392085 (Q.F v) :=
  w739792 _ ((T.w134410 hQ u0 h₀ h₁).1.trans_le (w448288 Q u0 fun e => h₁ (by rw [e, map_zero])))

theorem w521647 : w515450 T.Ω.a (fun v => T.d.w392085 (Q.F v)) T.H where
  w062493 g v w573381 := by rw [← T.d.w861383, Q.w062493 g v w573381]
  w985462 g φ hφ := T.w417918 hQ g hφ.1
  w306921 c v hc := by rw [Q.w306921 c v hc]
  w524043 c φ hc := congrArg T.U.v054060 (funext fun n => by rw [low, low, LinearMap.ker_smul φ c hc])
  mean := (w321507 _ _).trans Q.mean
  w224517 := T.w224517 hQ (by simp)
  w365569 := (T.w134410 hQ (ψ := w864331 p 1) (v107074 0) (by simp) (by simp)).1
  w748445 := (T.w134410 hQ (v := e p 1) (v107074 0) (by simp) (by simp)).2
  w332361 := (T.w801469 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).1
  w357752 := by
    have ne : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (w864331 p 0) h
    rw [← T.w466742 hQ (ψ := w864331 p 1 - w864331 p 0) ne (by simp) (by simp),
      ← T.w466742 hQ (ψ := w864331 p 1) (v107074 0) (by simp) (by simp), Q.w357752]
  w958428 := by
    rw [(T.w801469 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2,
      (T.w801469 hQ (u := e p 0) (v := e p 1) (by simp) (by simp) (by simp)).2]
    refine congrArg T.U.v054060 (funext fun n => congrArg (fun B => (T.c n).w392085 (v764731 Q B) ⊞₂ T.V' n) ?_)
    ext v
    simp +contextual [mem_inf, and_assoc]

theorem w990904 {n n' : O.M.F} (ho : w560912.w880964 n n') (hk : ∀ i, w560912.w746031 n n' (Q.F (e p i))) :
    w560912.w880964 (T.d.w392085 n) (T.d.w392085 n') ∧ ∀ i, w560912.w746031 (T.d.w392085 n) (T.d.w392085 n') (T.H (w864331 p i)) := by
  have level := fun i m => w451641 (T.w578634 m) ho (w748800 hQ ho hk _)
    (w748433 (p := p) (Finset.range m) i ▸ w748800 hQ ho hk _)
  have w224517 : w560912.w880964 (T.d.w392085 n) (T.d.w392085 n') := T.U.w049863 T.c (.of_forall fun m => (level 0 m).1)
  refine ⟨w224517, fun i => (w224517.w584887 _).2 ?_⟩
  have w615437 := T.w334690 hQ (w689043 i).1
  have lim := ((T.U.w521594 Unit).w826453 w615437 (w322504.v821677.w988071 T.c n)).add
    ((T.U.w521594 Unit).w826453 w615437 (w322504.v821677.w988071 T.c n'))
  rw [w985327, w985327]
  exact tendsto_nhds_unique lim
    (tendsto_const_nhds.congr fun m => (((level i m).1.w584887 _).1 (level i m).2).symm)
end v298554

theorem w893617 (O : v011500 K (w921064 p)) (Q : w960669 O.a) (hQ : Q.w518530) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (P : v287062 O'.a), (∀ v ≠ 0, P.F v = d.w392085 (Q.F v)) ∧
      ∀ G : v287062 O.a, Q.w743117 G → ∃ G' : v287062 O'.a, d.w891620 G G' ∧ v287062.v874542 G' P := by
  obtain ⟨T⟩ := w003493 hQ
  refine ⟨T.Ω, T.d, (T.w521647 hQ).w688782, fun _ _ => rfl, fun G hG => ?_⟩
  obtain ⟨w224517, w403448⟩ := T.w990904 hQ G.w224517 (w406434 hG)
  have w180129 := fun i => (w033369 T.d.tow976979 w224517 (w406434 hG i)).1
  exact ⟨G.map T.d w224517, v287062.w753386 T.d w224517, v287062.v874542.symm ⟨w180129 0, w403448 0, w180129 1, w403448 1⟩⟩

end w357961.w080701.Top
