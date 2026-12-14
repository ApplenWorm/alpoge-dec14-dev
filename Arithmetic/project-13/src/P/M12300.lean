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
  rw [w692119.w009761 (nd := ⟨nd, w535660 D hg⟩) hN]
  exact (w728175 _ _ _ _ D hg fun v =>
    ((D.int v).mono (hR v)).w381057.symm.trans (congrArg (w381057 R) (hz v))).symm
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → w559729 M) (s : OnePoint K)
omit [Infinite K] in
theorem w314239 [Algebra (ZMod p) K] (e : ℕ) (v : OnePoint (ZMod p)) :
    v485831 p e (v343061 (K := K) p v) = v343061 p v ∧ (w143928.v254319 K p).up e (v343061 (K := K) p v) = v343061 p v := by
  have up : (w143928.v254319 K p).up e (v343061 (K := K) p v) = v343061 p v := by
    cases v with
    | infty => rfl
    | coe a => exact (w149437 p e _).trans (congrArg _ (by rw [← map_pow, ZMod.pow_card_pow]))
  exact ⟨by rw [← up, v485831, w143928.w447324, up], up⟩
theorem w272921 : Tendsto (w397415 (w143928.v254319 K p) N z s) atTop (𝓝 (w926984 p N z s)) := by
  rw [(w495002 N).w329987, (w495002 N).w133974]
  exact w642089 ..
theorem w248261 {R : ℕ} (hz : ∀ v ∈ N, w327685 (z v) R) : w926984 p N z s = w674138 N z R s := by
  rw [(w495002 N).w133974, (w495002 N).w009761]
  exact w065515 _ _ _ _ fun v => hz _ ((w495002 N).v509008 v)
theorem w986345 {k : ℕ} (D : v999155 M k) (nd : Fin k → OnePoint K) (hN : ∀ v, v ∈ N ↔ v ∈ Set.range nd)
    (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) (hz : ∀ v, D.z v = z (nd v)) : w926984 p N z s = D.v565840.v892529 (v749107 s) := by
  have hR : ∀ v, D.R v ≤ D.w492462 := fun v =>
    Finset.single_le_sum (f := D.R) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  rw [w248261 p N z s (R := D.w492462) fun v w573381 => ?_, w009761 D N z _ nd hN hg hz hR]
  obtain ⟨i, rfl⟩ := (hN v).1 w573381
  exact hz i ▸ (D.int i).mono (hR i)
theorem w771558 (h : ∀ v ∈ N, z v = z' v) : w926984 p N z s = w926984 p N z' s := by
  rw [(w495002 N).w133974, (w495002 N).w133974]
  exact congrArg (w156399 p _ · s) (funext fun v => h _ ((w495002 N).v509008 v))
theorem w144377 {N N' : Finset (OnePoint K)} (h : N ⊆ N') (h0 : ∀ v ∈ N', v ∉ N → z v = 0) :
    w926984 p N' z s = w926984 p N z s := by
  obtain ⟨e, he, off⟩ := (w495002 N).w513030 (w495002 N') h
  rw [(w495002 N).w133974, (w495002 N').w133974]
  exact w998721 _ _ _ _ e he (fun v => by rw [he]) fun w hw => h0 _ ((w495002 N').v509008 w) (off w hw)
theorem w228926 : dist (w926984 p N z s) (w926984 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  rw [(w495002 N).w133974, (w495002 N).w133974, (w495002 N).v017624]
  exact w996780 ..
theorem w686456 : w926984 p N (fun _ => (0 : w559729 M)) s = 0 := by
  rw [(w495002 N).w133974, w998721 p .ofIsEmpty Fin.elim0 s .ofIsEmpty (fun v => v.elim0) (fun v => v.elim0)
    fun _ _ => rfl, w913324]
theorem w575052 : w225675 (w926984 p N z s) ≤ ∑ v ∈ N, w225675 (z v) := by
  simpa only [w686456, w225675] using w228926 p N z (fun _ => 0) s
theorem w269580 (u : w559729 M) : ∑ v ∈ N, w530770 (z v) u ≤ w530770 (w926984 p N z s) u := by
  rw [(w495002 N).w133974, (w495002 N).v017624]
  exact w863084 ..
theorem w931324 : (w926984 p N z s).v463997 = ∑ v ∈ N, (z v).v463997 := by
  rw [(w495002 N).w133974, (w495002 N).v017624, w749305]
theorem w172465 (s' : OnePoint K) : (w926984 p N z s).v008408 = (w926984 p N z s').v008408 := by
  rw [(w495002 N).w133974, (w495002 N).w133974]
  exact w634039 ..
theorem w862496 (s' : OnePoint K) : w225675 (w926984 p N z s) = w225675 (w926984 p N z s') :=
  (sq_eq_sq₀ (w603083 _) (w603083 _)).1 (by rw [w560912.w748461, w560912.w748461, w172465 p N z s s'])
theorem w246262 (h : ∀ v ∈ N, ∀ a, (z v).step a ≤ (z' v).step a) (a : ℝ) :
    (w926984 p N z s).step a ≤ (w926984 p N z' s).step a := by
  rw [(w495002 N).w133974, (w495002 N).w133974]
  exact w842468 _ _ _ _ _ (fun v => h _ ((w495002 N).v509008 v)) a
theorem w318305 (c : OnePoint K → ℝ) :
    w926984 p N (fun v => (z v).v933416 (c v)) s = (w926984 p N z s).v933416 (∑ v ∈ N, c v) := by
  rw [(w495002 N).w133974, (w495002 N).w133974, (w495002 N).v017624, w411012]
theorem w357515 [DecidableEq (OnePoint K)] {a b : OnePoint K} (h : a ≠ b) : w926984 p {a, b} z s = z a ⊞₂ z b := by
  have inj : Function.Injective ![a, b] := fun i j e => by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [w692119.w133974 (nd := ⟨_, inj⟩) fun v => by simp [eq_comm, or_comm], w756913]
  rfl
theorem w077843 (a : OnePoint K) : w926984 p {a} z s = z a := by
  rw [w692119.w133974 (nd := ⟨fun _ : Fin 1 => a, Function.injective_of_subsingleton _⟩) fun v => by simp [eq_comm],
    w719874]
  rfl
theorem w385714 [DecidableEq (OnePoint K)] (e : ℕ) :
    w926984 p (N.image (v485831 p e)) (fun v => (p : ℝ≥0) ^ e • z ((w143928.v254319 K p).up e v)) (v485831 p e s) =
      (p : ℝ≥0) ^ e • w926984 p N z s := by
  rw [(w495002 N).w133974, w692119.w133974 (N := N.image (v485831 p e)) ((w495002 N).v513559 (w444921 _ e)),
    ← w273043 (K := K), ← w978476]
  simp only [Function.Embedding.trans_apply, w444921, Function.Embedding.coeFn_mk, w143928.w463702]
theorem w878228 [Algebra (ZMod p) K] (C : Finset (OnePoint (ZMod p))) (e : ℕ) :
    w926984 p (C.map (v343061 p)) (fun v => (p : ℝ≥0) ^ e • z v) (v485831 p e s) =
      (p : ℝ≥0) ^ e • w926984 p (C.map (v343061 p)) z s := by
  classical
  have fixed : (C.map (v343061 p)).image (v485831 p e) = C.map (v343061 (K := K) p) := by
    rw [Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (w314239 p e v).1
  rw [← w385714, fixed]
  refine w771558 _ _ _ _ _ fun v w573381 => ?_
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 w573381
  rw [(w314239 p e c).2]
theorem w678198 [DecidableEq K] [DecidableEq (OnePoint K)] (γ : GL (Fin 2) K) :
    w926984 p (N.image (γ • ·)) (fun v => z (γ⁻¹ • v)) (γ • s) = w926984 p N z s := by
  rw [(w495002 N).w133974,
    w692119.w133974 (N := N.image (γ • ·)) ((w495002 N).v513559 (MulAction.toPerm γ).toEmbedding),
    w884399 p (v842903 N) _ s γ fun _ => rfl]
  simp
theorem w761758 {M' : w322504.{0} K} (φ : M.tov747052.Hom M'.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := M') (φ.app Unit A) = w322504.w553964 A) :
    w926984 p N (fun v => w322504.w842033 φ hφ (z v)) s = w322504.w842033 φ hφ (w926984 p N z s) := by
  rw [(w495002 N).w133974, (w495002 N).w133974, w556488]
end w357961.w080701
