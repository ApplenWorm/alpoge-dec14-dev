module
public import P.M46995
public import P.M00577
public import P.M33499
public import P.M57454
public import P.M05742
public import P.M01645
public import P.M06871
public import P.M19925
public import P.M10656
public import P.M95453
public import P.M33825
public import P.M50030
public import P.M12329
public import P.M47207
public import P.M19375
public import P.M19347

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w082010
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → v617641}

private theorem w689059 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    w883580.Cone.w398937 1 (t • γ) = t • w883580.Cone.w398937 1 γ := by
  funext j μ
  simp only [w883580.Cone.w398937, Pi.smul_apply]
  split_ifs <;> simp

private theorem w815556 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam) :
    w883580.Cone.v896483 S 1 (fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U)) (w931268 ι r) =
      S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
  have hcg : w883580.v036057 p (w868153 U) = w868153 U := by
    simpa using w883580.Cone.w954366.w994027 (p := p) hUI (1 : ℝ≥0)
  rw [w816222.w707779, S.w561859 w112801.pf (j := fun _ : Fin (r + 1) => 0 + 1) (fun _ => le_rfl)]
  unfold w883580.Cone.v896483 w357961.w560388.w911996.w595411
  refine congrArg (w381257 Finset.univ) (funext fun l => ?_)
  rw [w151609.w981806]
  exact (w883580.Cone.w147298 S (w883580.w552995.w462104 hUo.measurableSet)
    ⟨p, w883580.Cone.w954366.w159508 hW hUI⟩ le_rfl
    (w816222.w575947 (p := p) (m := 0) (ι := ι) (l : ℕ))).trans
    (congrArg (fun γ => S.G γ 1 1 (w357546 ι (v663444 (l : ℕ) : w617383 p 0))) hcg)

private theorem w450384 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    {T : w228079 r} (a b : ℝ≥0)
    (hT : T = a • v993865 r 1 (w868153 U) + fun _ => w883580.Cone.w398937 1 (b • w868153 U)) (u : v617641) :
    w497057 S 1 T (w931268 ι r) u =
      a • w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) u ⊞₂ b • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
  have hst : w883580.w849085 1 (w883580.Cone.w398937 1 (w868153 U)) :=
    w883580.Cone.w954366.w145082 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have w512847 : w369767 (w931268 (p := p) ι r) := w204877.w885789
  have hUT : w192414 1 (v993865 r 1 (w868153 U)) := w204877.w100935 hW hUo hUI
  have hC : w192414 1 (fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U)) := fun _ => hst
  have w404379 : w192414 1 (a • v993865 r 1 (w868153 U)) := fun i => w883580.w264836.w703127 a (hUT i)
  have hb : (fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (b • w868153 U)) =
      b • fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U) := by
    funext i
    rw [w689059]
    rfl
  have w108647 : w192414 1 (b • fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U)) :=
    fun i => w883580.w264836.w703127 b (hC i)
  rw [hT, hb, w758648 S w404379 w108647 w512847, w802653 S hUT a w512847, w802653 S hC b w512847,
    w974247 S hC (fun _ => rfl) w512847, w815556 S hW hUo hUI w112801]

theorem w704271 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    (hℓ : ∀ v, (ℓ v).v500975 p = v) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0)
    {x : OnePoint (ZMod p) → W.M.F} (hx : ∀ v ∈ N, w105516 (w710052 S U lam ι r ℓ) (x v))
    (hxl : ∀ v ∈ N, w560912.w746031 (S.w379132 (w868153 U) lam ι 0 (r + 1)) (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (x v))
    (s : OnePoint (ZMod p)) :
    v812354 p N (fun v => w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (a v • w868153 U)) (w883580.Cone.w398937 1 (b v • w868153 U)))
        (w931268 ι r) (ℓ v) ⊞₂ x v) s =
      w497057 S 1 (w073573 r U (w322081 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (w931268 ι r) (ℓ (w827764 N a s)) ⊞₂
        v812354 p N x s := by
  have w339905 : w560912.w880964 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (S.w379132 (w868153 U) lam ι 0 (r + 1)) :=
    (S.w358224 w112801 0 (r + 1)).1
  have w799734 : S.w975828 (w868153 U) ι (low p 0 (r + 1)) ⊞₂ S.w379132 (w868153 U) lam ι 0 (r + 1) = 0 := w339905
  have w449987 : S.w379132 (w868153 U) lam ι 0 (r + 1) ⊞₂ S.w975828 (w868153 U) ι (low p 0 (r + 1)) = 0 := by
    rw [w539883.w661912]; exact w799734
  have hP : ∀ u : v617641, w903466.w478944 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (S.w379132 (w868153 U) lam ι 0 (r + 1))
      (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) u) := fun u =>
    (w352282.w047611 w339905.symm (w204877.w415094 S hW hUo hUI w112801 (r := r) (ι := ι) u)).symm
  have w167635 : ∀ u : v617641, w903466.w478944 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (S.w379132 (w868153 U) lam ι 0 (r + 1))
      (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)) :=
    fun u => w478944.box w799734 (hP u) ((w216329 w449987).symm.smul _)
  have hUT : ∀ u : v617641, w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) u =
      (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)) ⊞₂
        ((r : ℝ≥0) / 2) • S.w975828 (w868153 U) ι (low p 0 (r + 1)) :=
    fun u => (w478944.v193183 (w586972 w449987 _) ((hP u).symm.v391426 _)).symm
  have hxp : ∀ v ∈ N, w903466.w478944 (S.w975828 (w868153 U) ι (low p 0 (r + 1))) (S.w379132 (w868153 U) lam ι 0 (r + 1)) (x v) :=
    fun v w573381 => (w352282.w047611 w339905.symm (hxl v w573381)).symm
  have hmul : ∀ (t c : ℝ≥0) (u : v617641),
      t • w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) u ⊞₂ c • S.w975828 (w868153 U) ι (low p 0 (r + 1)) =
        t • (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) u ⊞₂ ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)) ⊞₂
          (t * ((r : ℝ≥0) / 2) + c) • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
    intro t c u
    conv_lhs => rw [hUT u]
    rw [w539883.w658576, smul_smul, w539883.w752517]
  have hA : ∀ v ∈ N,
      w497057 S 1 (w029659 r (w883580.Cone.w398937 1 (a v • w868153 U)) (w883580.Cone.w398937 1 (b v • w868153 U))) (w931268 ι r) (ℓ v) ⊞₂
          x v =
        (a v • (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ v) ⊞₂ ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)) ⊞₂
          x v) ⊞₂ (a v * ((r : ℝ≥0) / 2) + b v) • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
    intro v w573381
    rw [w450384 S hW hUo hUI w112801 (T := w029659 r (w883580.Cone.w398937 1 (a v • w868153 U)) (w883580.Cone.w398937 1 (b v • w868153 U)))
      (a v) (b v) ?_ (ℓ v), hmul]
    · exact w714229.w064070 w339905 ((w167635 _).smul _) (hxp v w573381) _
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [w029659, v993865, w883580.Cone.w398937, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
  have w631905 : v812354 p N (fun v => a v • (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ v) ⊞₂
        ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)) ⊞₂ x v) s =
      w322081 N a • (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ (w827764 N a s)) ⊞₂
        ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)) ⊞₂ v812354 p N x s := by
    have h := w332306 p W.mass (w986198 S hW hUo hUI w112801 hℓ) N
      (fun u => x (Function.invFun (v343061 (K := w702044 p) p) u)) (fun v w573381 => by simpa using hx v w573381) a
      (fun u => a (Function.invFun (v343061 (K := w702044 p) p) u)) (fun v _ => by simp) s
    unfold v812354
    simp only [w710052, w714229.w737623] at h
    exact h
  have hle : w322081 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
    calc w322081 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by
          gcongr
          exact w442408 N a
      _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by
          rw [Finset.sum_mul, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self
  have hT : w497057 S 1 (w073573 r U (w322081 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2))) (w931268 ι r)
      (ℓ (w827764 N a s)) =
        w322081 N a • (w497057 S 1 (v993865 r 1 (w868153 U)) (w931268 ι r) (ℓ (w827764 N a s)) ⊞₂
          ((r : ℝ≥0) / 2) • S.w379132 (w868153 U) lam ι 0 (r + 1)) ⊞₂
        (∑ v ∈ N, (a v * ((r : ℝ≥0) / 2) + b v)) • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
    rw [w450384 S hW hUo hUI w112801 (T := w073573 r U (w322081 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2)))
      (w322081 N a) (∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) - w322081 N a * (r : ℝ≥0) / 2) ?_ _, hmul]
    · congr 2
      have e : w322081 N a * ((r : ℝ≥0) / 2) = w322081 N a * (r : ℝ≥0) / 2 := by ring
      rw [e, add_tsub_cancel_of_le hle]
      exact Finset.sum_congr rfl fun v _ => by ring
    · funext i j μ
      by_cases hj : j < 1 <;>
        simp [w073573, v993865, w883580.Cone.w398937, hj, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      ring
  rw [w714229.w996528 N s hA,
    w883580.Cone.w551565.w076782 w339905 (fun v w573381 => w478944.box w799734 ((w167635 _).smul _) (hxp v w573381))
      (fun v => a v * ((r : ℝ≥0) / 2) + b v) s, w631905, hT,
    w714229.w064070 w339905 ((w167635 _).smul _) (w714229.w941638 N s w339905 hxp) _]

end w920300.w047857.w082010
