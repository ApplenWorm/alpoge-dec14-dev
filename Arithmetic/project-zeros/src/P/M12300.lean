module
public import P.M67832
import P.M05663

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492 w194274
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K}
theorem w009761 {k : ℕ} (D : v999155 M k) (N : Finset (OnePoint K)) (z : OnePoint K → w559729 M) (R : ℕ)
    (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd) (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0)
    (hz : ∀ v, D.z v = z (nd v)) (hR : ∀ v, D.R v ≤ R) (s : OnePoint K) : w674138 N z R s = D.v565840.v892529 (v749107 s) := by
  exact (w692119.w009761 (nd := ⟨nd, w535660 D hg⟩) hN z s R).trans
    (w728175 _ (fun v => z (nd v)) R s D hg fun v => by rw [← hz v, ((D.int v).mono (hR v)).w381057]).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → w559729 M) (s : OnePoint K)
private theorem v997628 : w926984 p N z s = w156399 p (v842903 N) (fun v => z (v842903 N v)) s := (w495002 N).w133974 z s p
omit [Infinite K] in
theorem w314239 [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    v485831 p e (v343061 (K := K) p v) = v343061 p v ∧ (w143928.v254319 K p).up e (v343061 (K := K) p v) = v343061 p v := by
  have up : (w143928.v254319 K p).up e (v343061 (K := K) p v) = v343061 p v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe a =>
      exact congrArg some <| Function.iterate_fixed (f := ⇑(frobeniusEquiv K p))
        (by rw [frobeniusEquiv_apply, frobenius_def, ← map_pow, ZMod.pow_card]) e
  exact ⟨(congrArg (v485831 p e) up).symm.trans (w143928.w447324 ..), up⟩
theorem w272921 : Tendsto (w397415 (w143928.v254319 K p) N z s) atTop (𝓝 (w926984 p N z s)) := by
  rw [(w495002 N).w329987, v997628]; exact w642089 p ..
theorem w248261 {R : ℕ} (hz : ∀ v ∈ N, w327685 (z v) R) : w926984 p N z s = w674138 N z R s := by
  rw [v997628, (w495002 N).w009761]
  exact w065515 p _ _ s fun i => hz _ ((w495002 N).v509008 i)
theorem w986345 {k : ℕ} (D : v999155 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : w926984 p N z s = D.v565840.v892529 (v749107 s) := by
  have hR : ∀ v, D.R v ≤ D.w492462 := fun v => Finset.single_le_sum (by simp) (by simp)
  refine (w248261 p N z s fun v w573381 => ?_).trans (w009761 D N z _ nd hN hg hz hR s)
  obtain ⟨i, rfl⟩ := (hN v).1 w573381
  exact hz i ▸ (D.int i).mono (hR i)
theorem w771558 (h : ∀ v ∈ N, z v = z' v) : w926984 p N z s = w926984 p N z' s := by
  simp only [v997628, h _ ((w495002 N).v509008 _)]
theorem w144377 {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    w926984 p N' z s = w926984 p N z s := by
  obtain ⟨e, hn, out⟩ := (w495002 N).w513030 (w495002 N') h
  rw [(w495002 N').w133974 z s p, v997628]
  exact w998721 p _ _ s e hn (by simp [hn]) fun w hw => h0 _ ((w495002 N').v509008 w) (out w hw)
theorem w228926 : dist (w926984 p N z s) (w926984 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [v997628, v997628, (w495002 N).v017624]; exact w996780 p ..
theorem w686456 : w926984 p N (fun _ => (0 : w559729 M)) s = 0 := by
  rw [w144377 p _ s (Finset.empty_subset N) fun _ _ _ => rfl, v997628]
  exact w913324 p ..
theorem w575052 : w225675 (w926984 p N z s) ≤ ∑ v ∈ N, w225675 (z v) := by
  simpa only [w225675, w686456] using w228926 p N z (fun _ => 0) s
theorem w269580 (u : w559729 M) : ∑ v ∈ N, w530770 (z v) u ≤ w530770 (w926984 p N z s) u := by
  rw [v997628, (w495002 N).v017624]; exact w863084 p _ _ s u
theorem w931324 : (w926984 p N z s).v463997 = ∑ v ∈ N, (z v).v463997 := by
  rw [v997628, (w495002 N).v017624]; exact w749305 p ..
theorem w172465 (s' : OnePoint K) : (w926984 p N z s).v008408 = (w926984 p N z s').v008408 := by
  rw [v997628, v997628]; exact w634039 p _ _ s s'
theorem w862496 (s' : OnePoint K) : w225675 (w926984 p N z s) = w225675 (w926984 p N z s') := by
  have h := congrArg (fun μ : Measure ℝ => ∫ a, a ^ 2 ∂μ) (w172465 p N z s s')
  simp only [← w560912.w748461] at h
  exact (sq_eq_sq₀ (w603083 _) (w603083 _)).1 h
theorem w246262 (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (w926984 p N z s).step a ≤ (w926984 p N z' s).step a := by
  rw [v997628, v997628]
  exact w842468 p _ _ _ s (fun i => h _ ((w495002 N).v509008 i)) a
theorem w318305 (c : OnePoint K → ℝ) :
    w926984 p N (fun v => (z v).v933416 (c v)) s = (w926984 p N z s).v933416 (∑ v ∈ N, c v) := by
  rw [v997628, v997628, (w495002 N).v017624]; exact w411012 p _ _ s _
theorem w357515 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : w926984 p {a, b} z s = z a ⊞₂ z b := by
  let nd : Fin 2 ↪ OnePoint K := ⟨![a, b], fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all⟩
  have hr : w692119 nd {a, b} := fun v => by simp [nd, Fin.exists_fin_two, @eq_comm _ v]; rfl
  rw [hr.w133974]; exact w756913 p ..
theorem w077843 (a : OnePoint K) : w926984 p {a} z s = z a := by
  have hr : w692119 (⟨fun _ => a, fun _ _ _ => Subsingleton.elim ..⟩ : Fin 1 ↪ OnePoint K) {a} := fun v => by
    simp [@eq_comm _ v]; rfl
  rw [hr.w133974]; exact w719874 p ..
theorem w385714 [DecidableEq (OnePoint K)] (e : ℕ) :
    w926984 p (N.image (v485831 p e)) (fun v => (p : ℝ≥0) ^ e • z ((w143928.v254319 K p).up e v)) (v485831 p e s) =
      (p : ℝ≥0) ^ e • w926984 p N z s := by
  have hr : w692119 ((v842903 N).trans (w444921 (w143928.v254319 K p) e)) (N.image (v485831 p e)) := (w495002 N).v513559 _
  rw [hr.w133974, v997628]
  simpa only [Function.Embedding.trans_apply, w444921, Function.Embedding.coeFn_mk, w143928.w463702, w273043] using
    w978476 p (v842903 N) (fun i => z (v842903 N i)) s e
theorem w878228 [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    w926984 p (C.map (v343061 p)) (fun v => (p : ℝ≥0) ^ e • z v) (v485831 p e s) =
      (p : ℝ≥0) ^ e • w926984 p (C.map (v343061 p)) z s := by
  classical
  have hC : (C.map (v343061 p)).image (v485831 p e) = C.map (v343061 (K := K) p) := by ext w; simp [w314239]
  rw [← w385714, hC]
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 w573381
  rw [(w314239 p e u).2]
theorem w678198 [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    w926984 p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = w926984 p N z s := by
  have hr : w692119 ((v842903 N).trans ⟨_, MulAction.injective γ⟩) (N.image (γ • ·)) := (w495002 N).v513559 _
  rw [hr.w133974, v997628]
  simp only [Function.Embedding.trans_apply, Function.Embedding.coeFn_mk, inv_smul_smul]
  exact w884399 p _ _ s γ fun _ => rfl
theorem w761758 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) :
    w926984 p N (fun v => w322504.w842033 φ hφ (z v)) s = w322504.w842033 φ hφ (w926984 p N z s) := by
  rw [v997628, v997628]; exact w556488 p _ _ s φ hφ
end w357961.w080701
