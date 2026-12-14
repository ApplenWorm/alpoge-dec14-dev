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
  refine and_congr v089462 (v205885.trans ?_)
  rw [w216599 Prod.swap _ (fun k => by simp) fun k i h => ite_eq_right fun e => h (by simp [e])]
  exact v089462

theorem w988530 (S : M.Sub ι) (T : M.Sub κ) : T.w668941 S = (S.w668941 T).v663963 (w996693 R (Equiv.prodComm ι κ)) :=
  w998530 fun _ => w851346.trans <| and_comm.trans <| Iff.symm <| w336600.trans w851346

theorem w243068 (T : M.Sub κ) : (⊥ : M.Sub ι).w668941 T = ⊥ :=
  bot_unique fun _ hx => v860310.2 <| funext fun p => congrFun (v860310.1 ((w851346.1 hx).1 p.2)) p.1

open Classical in
def w785987 (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem w219932 (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    v089970 M.W (w785987 κ t) x p = v089970 M.W t (fun i => x (i, p.2)) p.1 := by
  rw [w830422, w830422, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p.2 (fun k _ hk => by simp [w785987, hk.symm]) (by simp)]
  simp [w785987]

theorem w526978 (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (w785987 κ t)).map (w785987 κ s) = X.map (w785987 κ (s * t)) := by
  have mul : ∀ x : ι × κ → M.W,
      v089970 M.W (w785987 κ s) (v089970 M.W (w785987 κ t) x) = v089970 M.W (w785987 κ (s * t)) x := fun x => by
    funext p
    simp only [w219932, w963817]
  refine w998530 fun y => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (mul x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, mul x⟩

theorem w028139 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.w668941 T).map (w785987 κ t) ≤ (S.map t).w668941 T := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨col, row⟩ := w851346.1 hx
  simp only [w851346, w219932]
  refine ⟨fun k => ⟨_, col k, rfl⟩, fun j => ?_⟩
  rw [show (fun k => v089970 M.W t (fun i => x (i, k)) j) = ∑ i, t j i • fun k => x (i, k) from
    funext fun k => by simp [w830422]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (row i)

theorem w188870 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.w668941 T ⊓ v663963 (w785987 κ t) ⊥ = (S ⊓ v663963 t ⊥).w668941 T :=
  w998530 fun x => by
    simp only [v695908, w851346, v205885, v860310, funext_iff, w219932, forall_and, Prod.forall,
      Pi.zero_apply]
    rw [forall_comm (α := ι')]
    tauto

theorem w229832 [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ v663963 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ v663963 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← w394889, v915491, v708928]
  simp only [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.fromRows_mul]
  have w118672 : ∀ x ∈ (n ⊓ v663963 k ⊥).1,
      v089970 M.W (Matrix.fromRows k p) x = v089970 M.W (Matrix.fromRows (0 : Matrix μ ι R) p) x := fun x hx => by
    rw [w668979, w668979, w237600, v860310.1 (v205885.1 hx.2)]
  exact w998530 fun y => exists_congr fun x => and_congr_right fun hx => by rw [w118672 x hx]

theorem w402395 (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ v663963 k ⊥ ⊓ v663963 p ⊥ = n ⊓ v663963 (Matrix.fromRows k p) ⊥ :=
  w998530 fun x => by
    simp only [v695908, v205885, v860310, w668979, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, and_assoc]

theorem w401383 [DecidableEq ι'] :
    v663963 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  bot_unique fun x hx => v860310.2 <| funext fun i => by
    simpa [w668979] using congrFun (v860310.1 (v205885.1 hx)) (.inr i)

end Elements

section w674033
variable {M : w322504.{u} R}

theorem w797497 (S : M.Sub ι) (T : M.Sub κ) : w553964 (M := M) (T.w668941 S) = w553964 (M := M) (S.w668941 T) := by
  rw [w988530, w423731]

def v844389 (T : M.Sub κ) (S : M.Sub ι) : Prop := w553964 (M := M) (S.w668941 T) = w553964 S * w553964 T

theorem w098760 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    w553964 (M := M) (S.w668941 T) =
      w553964 (M := M) ((S.w668941 T).map (w785987 κ t)) + w553964 (M := M) ((S ⊓ v663963 t ⊥).w668941 T) := by
  rw [← w188870, ← w361357]

theorem w166075 (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    w553964 (M := M) (S.w668941 T) ≤ w553964 (M := M) ((S.map t).w668941 T) + w553964 (M := M) ((S ⊓ v663963 t ⊥).w668941 T) := by
  rw [w098760 t]
  exact add_le_add_left (w367611.monotone (w028139 t S T)) _

variable {T : M.Sub κ}

theorem w000987 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : v844389 T S) (hK : v844389 T (S ⊓ v663963 t ⊥)) :
    w553964 (M := M) ((S.w668941 T).map (w785987 κ t)) = w553964 (M := M) (S.map t) * w553964 T := by
  have e := w098760 t S T
  rw [hS, hK, w361357 t S] at e
  linarith

theorem w250861 (t : Matrix ι' ι R) {S : M.Sub ι} (hS : v844389 T S) (hK : v844389 T (S ⊓ v663963 t ⊥)) :
    w553964 (M := M) (S.map t) * w553964 T ≤ w553964 (M := M) ((S.map t).w668941 T) :=
  (w000987 t hS hK).ge.trans (w367611.monotone (w028139 t S T))

theorem w453890 (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : v844389 T n)
    (hK : v844389 T (n ⊓ v663963 (π * q) ⊥)) (hq : v844389 T (n.map q)) :
    w553964 (M := M) ((n.map q ⊓ v663963 π ⊥).w668941 T) ≤ w553964 (M := M) (n.map q ⊓ v663963 π ⊥) * w553964 T := by
  have image : w553964 (M := M) (n.map (π * q)) * w553964 T ≤ w553964 (M := M) (((n.map q).w668941 T).map (w785987 κ π)) := by
    rw [← w000987 _ hn hK, ← w526978]
    exact w367611.monotone (v747052.Sub.v146988 _ (w028139 q n T))
  have e := w098760 π (n.map q) T
  rw [hq, w361357 π (n.map q), v747052.Sub.v708928] at e
  linarith

theorem w692983 {n : M.Sub ι}
    (w324889 : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), v844389 T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), v844389 T (n ⊓ v663963 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : v844389 T ((n ⊓ v663963 k ⊥).map p) := by
  classical
  refine le_antisymm ?_ (w250861 p (kernels k) (by rw [w402395]; exact kernels _))
  have hn : v844389 T n := by simpa using w324889 (1 : Matrix ι ι R)
  have upper := w453890 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) (Matrix.fromRows k p) hn
    (kernels _) (w324889 _)
  rw [w229832, w669972 w401383] at upper
  have lower := w166075 (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ((n ⊓ v663963 k ⊥).map p) T
  rw [w401383, inf_bot_eq, w243068, w629957, add_zero] at lower
  exact lower.trans upper

end w674033

end w357961.v174784.w347029
