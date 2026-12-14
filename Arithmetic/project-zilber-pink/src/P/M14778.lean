module

public import P.M17294
public import P.M18360

@[expose] public section

noncomputable section
namespace w357961.v174784.w347029
open v747052 v747052.Sub w322504
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : v747052.{u} R}

theorem w851346 {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.w668941 T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  classical
  have h : v089970 M.W (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then (1 : R) else 0) x =
      fun p => x p.swap :=
    w216599 Prod.swap _ (fun _ => by simp) (fun p q h => by
      rw [ite_eq_right_iff]; rintro rfl; simp at h) x
  exact and_congr v089462 (v205885.trans (h ▸ v089462))

theorem w988530 (S : M.Sub ι) (T : M.Sub κ) :
    T.w668941 S = (S.w668941 T).v663963 (w996693 R (Equiv.prodComm ι κ)) :=
  w998530 fun x => by rw [w336600, w851346, w851346]; exact and_comm

theorem w243068 (T : M.Sub κ) : (⊥ : M.Sub ι).w668941 T = ⊥ :=
  w998530 fun x => by
    simp only [w851346, v860310]
    refine ⟨fun h => funext fun p => congrFun (h.1 p.2) p.1, ?_⟩
    rintro rfl
    exact ⟨fun _ => rfl, fun _ => T.1.zero_mem⟩

open Classical in
def w785987 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem w219932 (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    v089970 M.W (w785987 κ t) x p = v089970 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  rw [w830422, w830422, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [w785987, ite_smul, zero_smul]
  exact (Finset.sum_eq_single p.2 (fun b _ hb => ite_eq_right_iff.2 fun h => (hb h.symm).elim)
    (by simp)).trans (ite_eq_left_iff.2 fun h => (h rfl).elim)

theorem w526978 (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (w785987 κ t)).map (w785987 κ s) = X.map (w785987 κ (s * t)) := by
  have h (y : ι × κ → M.W) :
      v089970 M.W (w785987 κ s * w785987 κ t) y = v089970 M.W (w785987 κ (s * t)) y := by
    funext p; simp only [w963817, w219932]
  rw [v708928]
  exact w998530 fun y => by simp only [v501117, h]

theorem w028139 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.w668941 T).map (w785987 κ t) ≤ (S.map t).w668941 T := by
  rw [v186788]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := v501117.1 hy
  rw [w851346] at hx ⊢
  refine ⟨fun k => v501117.2 ⟨_, hx.1 k, funext fun j => (w219932 t x (j, k)).symm⟩,
    fun j => ?_⟩
  have e : (fun k => v089970 M.W (w785987 κ t) x (j, k)) = ∑ i, t j i • fun k => x (i, k) := by
    funext k; rw [w219932, w830422]; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx.2 i)

theorem w188870 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.w668941 T ⊓ v663963 (w785987 κ t) ⊥ = (S ⊓ v663963 t ⊥).w668941 T :=
  w998530 fun x => by
    have h : v089970 M.W (w785987 κ t) x = 0 ↔ ∀ k, v089970 M.W t (fun i => x (i, k)) = 0 := by
      simp only [funext_iff, Prod.forall, w219932, Pi.zero_apply]
      exact forall_comm
    simp only [v695908, w851346, v205885, v860310, h, forall_and]
    tauto

theorem w229832 [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R)
    (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ v663963 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ v663963 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← w394889, v915491, Matrix.fromCols_mul_fromRows, v708928, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine w998530 fun y => ?_
  simp only [v501117]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [w668979, w668979, v860310.1 (v205885.1 (v695908.1 hx).2), w237600]

theorem w402395 (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ v663963 k ⊥ ⊓ v663963 p ⊥ = n ⊓ v663963 (Matrix.fromRows k p) ⊥ :=
  w998530 fun x => by
    simp [w668979, funext_iff, Sum.forall, and_assoc]

theorem w401383 [DecidableEq ι'] :
    v663963 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  w998530 fun x => by
    simp [w668979, funext_iff, Sum.forall]

end Elements

section w674033
variable {M : w322504.{u} R}

theorem w797497 (S : M.Sub ι) (T : M.Sub κ) :
    w553964 (M := M) (T.w668941 S) = w553964 (M := M) (S.w668941 T) := by
  rw [w988530]; exact w423731 _ _

def v844389 (T : M.Sub κ) (S : M.Sub ι) : Prop := w553964 (M := M) (S.w668941 T) = w553964 S * w553964 T

theorem w098760 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    w553964 (M := M) (S.w668941 T) =
      w553964 (M := M) ((S.w668941 T).map (w785987 κ t)) + w553964 (M := M) ((S ⊓ v663963 t ⊥).w668941 T) := by
  rw [← w188870]; exact w361357 _ _

variable {T : M.Sub κ}

theorem w000987 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : v844389 T S)
    (hK : v844389 T (S ⊓ v663963 t ⊥)) :
    w553964 (M := M) ((S.w668941 T).map (w785987 κ t)) = w553964 (M := M) (S.map t) * w553964 T := by
  have h := congrArg (· * w553964 T) (w361357 (M := M) t S)
  simp only [w347029.v844389] at hS hK h
  linarith [w098760 t S T]

theorem w453890 (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : v844389 T n)
    (hK : v844389 T (n ⊓ v663963 (π * q) ⊥)) (hq : v844389 T (n.map q)) :
    w553964 (M := M) ((n.map q ⊓ v663963 π ⊥).w668941 T) ≤ w553964 (M := M) (n.map q ⊓ v663963 π ⊥) * w553964 T := by
  have h1 := w000987 (π * q) hn hK
  rw [← w526978] at h1
  have h2 := w367611.monotone (v146988 (w785987 κ π) (w028139 q n T))
  have h3 := congrArg (· * w553964 T) (w361357 (M := M) π (n.map q))
  simp only [w347029.v844389, v708928] at hq h3
  linarith [w098760 π (n.map q) T]

theorem w692983 {n : M.Sub ι}
    (w324889 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), v844389 T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), v844389 T (n ⊓ v663963 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : v844389 T ((n ⊓ v663963 k ⊥).map p) := by
  classical
  set X := (n ⊓ v663963 k ⊥).map p
  have hn : v844389 T n := by simpa [Sub.v117787] using w324889 (1 : Matrix ι ι R)
  have hK := kernels (Matrix.fromRows k p)
  rw [← w402395] at hK
  have ge := w367611.monotone (w028139 p (n ⊓ v663963 k ⊥) T)
  rw [w000987 p (kernels k) hK] at ge
  have le := w453890 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R))
    (Matrix.fromRows k p) hn (by simpa [Matrix.fromCols_mul_fromRows] using kernels k)
    (w324889 _)
  rw [w229832, w669972 w401383] at le
  have e := w098760 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T
  rw [w401383, inf_bot_eq, w243068, w629957, add_zero] at e
  have m := w367611.monotone
    (w028139 (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T)
  exact le_antisymm (by linarith) ge

end w674033

end w357961.v174784.w347029
